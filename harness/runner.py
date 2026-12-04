#!/usr/bin/env python3
"""Wasmtime runner with fuel metering, timing, memory stats, canary checks & mutation fuzzer."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import random
import struct
import time
from typing import Any, Dict, List, Optional, Tuple
import wasmtime

try:
  from . import build as _build
except ImportError:
  import build as _build

INPUT_BUFFER_BASE = 0x4200_0000
INPUT_BUFFER_MAX = 32 * 1024 * 1024  # 32 MiB
INPUT_BUF_BASE = INPUT_BUFFER_BASE
INPUT_BUF_MAX = INPUT_BUFFER_MAX
DEFAULT_FUEL = 10_000_000_000

ERR_NAMES = {
    0: "ERR_OK",
    1: "ERR_OOM",
    2: "ERR_UNKNOWN_CONST",
    3: "ERR_TYPE_MISMATCH",
    4: "ERR_NOT_A_FUNCTION",
    5: "ERR_NOT_A_SORT",
    6: "ERR_LEVEL_MISMATCH",
    7: "ERR_LOOSE_BVAR",
    8: "ERR_DUPLICATE_DECL",
    9: "ERR_INVALID_IND",
    10: "ERR_INVALID_PROJ",
    11: "ERR_INVALID_QUOT",
    12: "ERR_MALFORMED_INPUT",
    13: "ERR_STACK_OVERFLOW",
}


@dataclass
class KernelStats:
  hash_hits: int = 0
  hash_misses: int = 0
  whnf_steps: int = 0
  defeq_calls: int = 0
  defeq_hits: int = 0
  infer_calls: int = 0
  infer_hits: int = 0

  @property
  def hash_hit_rate(self) -> float:
    total = self.hash_hits + self.hash_misses
    return (self.hash_hits / total) if total > 0 else 0.0


@dataclass
class RunResult:
  ok: bool
  ret: int
  err_code: int
  err_a: int
  err_b: int
  canaries_ok: bool
  fuel_used: int
  wall_ms: float
  peak_pages: int
  stats: KernelStats = field(default_factory=KernelStats)

  @property
  def err_name(self) -> str:
    return ERR_NAMES.get(self.err_code, f"ERR_{self.err_code}")


class KernelRunner:
  """Manages a Wasmtime instance of the lean-asm kernel with full instrumentation."""

  @staticmethod
  def _load_wasm_bytes(
      wasm_bytes: Optional[bytes] = None,
      wasm_path: Optional[Path | str] = None,
  ) -> bytes:
    if wasm_bytes is not None:
      return wasm_bytes
    if wasm_path is not None:
      return Path(wasm_path).read_bytes()
    default_wasm = _build.BUILD_DIR / "lean_kernel.wasm"
    if default_wasm.exists():
      return default_wasm.read_bytes()
    assembled, _ = _build.assemble()
    return assembled

  @staticmethod
  def _make_config(consume_fuel: bool = True, opt_level: str = "speed") -> wasmtime.Config:
    cfg = wasmtime.Config()
    if consume_fuel:
      cfg.consume_fuel = True
    if opt_level:
      cfg.cranelift_opt_level = opt_level
    return cfg

  @classmethod
  def precompile_aot(
      cls,
      wasm_bytes: Optional[bytes] = None,
      wasm_path: Optional[Path | str] = None,
      consume_fuel: bool = False,
      opt_level: str = "speed",
      out_path: Optional[Path | str] = None,
  ) -> bytes:
    """Precompile Wasm module to native AOT artifact bytes via Wasmtime Module.serialize."""
    raw_wasm = cls._load_wasm_bytes(wasm_bytes=wasm_bytes, wasm_path=wasm_path)
    cfg = cls._make_config(consume_fuel=consume_fuel, opt_level=opt_level)
    engine = wasmtime.Engine(cfg)
    module = wasmtime.Module(engine, raw_wasm)
    aot_bytes = bytes(module.serialize())
    if out_path is not None:
      Path(out_path).write_bytes(aot_bytes)
    return aot_bytes

  @classmethod
  def from_aot(
      cls,
      aot_bytes: Optional[bytes] = None,
      aot_path: Optional[Path | str] = None,
      wasm_bytes: Optional[bytes] = None,
      wasm_path: Optional[Path | str] = None,
      consume_fuel: bool = False,
      default_fuel: int = DEFAULT_FUEL,
      opt_level: str = "speed",
  ) -> "KernelRunner":
    """Instantiate KernelRunner from precompiled Wasmtime AOT bytes or file."""
    if aot_bytes is None:
      if aot_path is not None and Path(aot_path).exists():
        aot_bytes = Path(aot_path).read_bytes()
      else:
        aot_bytes = cls.precompile_aot(
            wasm_bytes=wasm_bytes,
            wasm_path=wasm_path,
            consume_fuel=consume_fuel,
            opt_level=opt_level,
            out_path=aot_path,
        )
    return cls(
        wasm_bytes=wasm_bytes,
        wasm_path=wasm_path,
        consume_fuel=consume_fuel,
        default_fuel=default_fuel,
        opt_level=opt_level,
        aot_bytes=aot_bytes,
    )

  def __init__(
      self,
      wasm_bytes: Optional[bytes] = None,
      wasm_path: Optional[Path | str] = None,
      consume_fuel: bool = True,
      default_fuel: int = DEFAULT_FUEL,
      opt_level: str = "speed",
      aot_bytes: Optional[bytes] = None,
  ):
    self.consume_fuel = consume_fuel
    self.default_fuel = default_fuel
    self.opt_level = opt_level
    self.is_aot = aot_bytes is not None

    cfg = self._make_config(consume_fuel=consume_fuel, opt_level=opt_level)
    self.engine = wasmtime.Engine(cfg)

    t0 = time.perf_counter()
    if aot_bytes is not None:
      self.aot_bytes = aot_bytes
      self.aot_size = len(aot_bytes)
      self.wasm_bytes = wasm_bytes or b""
      self.wasm_size = len(self.wasm_bytes)
      self.module = wasmtime.Module.deserialize(self.engine, aot_bytes)
    else:
      raw_wasm = self._load_wasm_bytes(wasm_bytes=wasm_bytes, wasm_path=wasm_path)
      self.wasm_bytes = raw_wasm
      self.wasm_size = len(raw_wasm)
      self.aot_bytes = b""
      self.aot_size = 0
      self.module = wasmtime.Module(self.engine, raw_wasm)
    self.load_ms = (time.perf_counter() - t0) * 1000.0

    self.peak_pages = 0
    self._is_fresh = False
    self._instantiate()
    self.init()

  def _instantiate(self) -> None:
    """Create a fresh Store + Instance with zeroed demand-paged 1 GiB linear memory."""
    self.store = wasmtime.Store(self.engine)
    if self.consume_fuel:
      self.store.set_fuel(self.default_fuel)
    self.instance = wasmtime.Instance(self.store, self.module, [])
    self.exports = self.instance.exports(self.store)
    self.memory: wasmtime.Memory = self.exports["memory"]
    self._update_peak_pages()
    self._is_fresh = True

  def _refuel(self, fuel: Optional[int] = None) -> int:
    f = self.default_fuel if fuel is None else fuel
    if self.consume_fuel:
      self.store.set_fuel(f)
    return f

  def _fuel_used(self, initial: int) -> int:
    if not self.consume_fuel:
      return 0
    return initial - self.store.get_fuel()

  def _update_peak_pages(self) -> int:
    pages = self.memory.size(self.store)
    if pages > self.peak_pages:
      self.peak_pages = pages
    return pages

  def init(self) -> None:
    if not self._is_fresh:
      self._instantiate()
    self._refuel()
    self.exports["kernel_init"](self.store)
    self._is_fresh = False
    self._update_peak_pages()

  def call(self, fn_name: str, *args: int, fuel: Optional[int] = None) -> Tuple[Any, int, float]:
    """Call an exported Wasm function and return (result, fuel_used, wall_ms)."""
    fn = self.exports[fn_name]
    f0 = self._refuel(fuel)
    t0 = time.perf_counter()
    res = fn(self.store, *args)
    t1 = time.perf_counter()
    used = self._fuel_used(f0)
    self._update_peak_pages()
    return res, used, (t1 - t0) * 1000.0

  def read_u32(self, addr: int) -> int:
    raw = self.memory.read(self.store, addr, addr + 4)
    return struct.unpack("<I", raw)[0]

  def read_error(self) -> Tuple[int, int, int]:
    raw = self.memory.read(self.store, 0x0000, 0x000C)
    return struct.unpack("<III", raw)

  def read_stats(self) -> KernelStats:
    raw = self.memory.read(self.store, 0x0010, 0x002C)
    vals = struct.unpack("<7I", raw)
    return KernelStats(*vals)

  def check_canaries(self) -> bool:
    if self.consume_fuel:
      self.store.set_fuel(1_000_000)
    return self.exports["check_canaries"](self.store) == 1

  def write_input(self, payload: bytes) -> int:
    if len(payload) > INPUT_BUFFER_MAX:
      raise ValueError(f"Payload too large ({len(payload)} > {INPUT_BUFFER_MAX})")
    self.memory.write(self.store, payload, INPUT_BUFFER_BASE)
    return len(payload)

  def intern_str(self, s: str) -> int:
    raw = s.encode("utf-8")
    self.memory.write(self.store, raw, INPUT_BUFFER_BASE)
    res, _, _ = self.call("str_intern", INPUT_BUFFER_BASE, len(raw))
    return res

  def check_binary(
      self,
      payload: bytes,
      reinit: bool = True,
      fuel: Optional[int] = None,
  ) -> RunResult:
    """Write binary payload to Input Buffer, call check_binary, and return RunResult."""
    if reinit:
      self.init()
    n = self.write_input(payload)
    ret, fuel_used, wall_ms = self.call("check_binary", n, fuel=fuel)
    err_code, err_a, err_b = self.read_error()
    stats = self.read_stats()
    canaries_ok = self.check_canaries()
    return RunResult(
        ok=(ret == 1 and err_code == 0 and canaries_ok),
        ret=ret,
        err_code=err_code,
        err_a=err_a,
        err_b=err_b,
        canaries_ok=canaries_ok,
        fuel_used=fuel_used,
        wall_ms=wall_ms,
        peak_pages=self.peak_pages,
        stats=stats,
    )


def mutate_payload(data: bytes, rng: random.Random) -> bytes:
  """Apply a random mutation (truncation, bit flip, word corruption, or garbage) to a payload."""
  buf = bytearray(data)
  kind = rng.randint(0, 4)
  if kind == 0 and len(buf) > 0:
    # Truncate
    cut = rng.randint(0, len(buf) - 1)
    return bytes(buf[:cut])
  elif kind == 1 and len(buf) > 0:
    # Flip 1..4 random bytes
    for _ in range(rng.randint(1, 4)):
      pos = rng.randrange(len(buf))
      buf[pos] ^= rng.randint(1, 255)
    return bytes(buf)
  elif kind == 2 and len(buf) >= 4:
    # Corrupt an aligned u32 word with an extreme value
    pos = rng.randrange(0, len(buf) - 3, 4)
    val = rng.choice([0, 1, 99, 0xFFFF, 0x10000, 0x7FFFFFFF, 0xFFFFFFFF])
    struct.pack_into("<I", buf, pos, val)
    return bytes(buf)
  elif kind == 3 and len(buf) >= 12:
    # Corrupt num_cmds
    struct.pack_into("<I", buf, 8, rng.choice([0, 1, 500, 0xFFFFFFFF]))
    return bytes(buf)
  else:
    # Random short garbage buffer
    n = rng.randint(0, 64)
    return bytes(rng.getrandbits(8) for _ in range(n))


def fuzz_binary(
    runner: KernelRunner,
    seeds: List[bytes],
    iterations: int = 200,
    rng_seed: int = 42,
    fuel_per_iter: int = 50_000_000,
) -> Dict[str, Any]:
  """Run mutation fuzzing on check_binary; asserts zero traps and intact canaries."""
  rng = random.Random(rng_seed)
  traps = 0
  canary_failures = 0
  accepted = 0
  rejected = 0

  for i in range(iterations):
    seed = rng.choice(seeds)
    mutated = mutate_payload(seed, rng)
    try:
      res = runner.check_binary(mutated, reinit=True, fuel=fuel_per_iter)
      if not res.canaries_ok:
        canary_failures += 1
      if res.ret == 1:
        accepted += 1
      else:
        rejected += 1
    except wasmtime.Trap as e:
      if "fuel" in str(e).lower():
        rejected += 1
      else:
        traps += 1

  return {
      "iterations": iterations,
      "accepted": accepted,
      "rejected": rejected,
      "traps": traps,
      "canary_failures": canary_failures,
  }
