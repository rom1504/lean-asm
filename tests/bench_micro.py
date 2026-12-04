#!/usr/bin/env python3
"""Targeted microbenchmark suite for the lean-asm WAT Lean 4 kernel."""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import sys
from typing import List

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "harness"))

import build
from packer import ExportBuilder
from runner import KernelRunner


@dataclass
class BenchResult:
  name: str
  ok: bool
  wall_ms: float
  fuel_used: int
  nodes_per_sec: float
  decls_per_sec: float
  hash_hit_rate: float
  whnf_steps: int
  defeq_calls: int
  infer_calls: int
  peak_pages: int
  wasm_bytes: int


def _add_eq(b: ExportBuilder):
  n_eq = b.name("Eq")
  n_refl = b.name("Eq.refl")
  n_u = b.name("u")
  lu = b.lvl_param(n_u)
  su = b.sort(lu)
  b0, b1 = b.bvar(0), b.bvar(1)
  eq_ty = b.forall(b.name("A"), su, b.forall(b.name("a"), b0, b.forall(b.name("b"), b1, b.prop())))
  refl_ty = b.forall(b.name("A"), su, b.forall(b.name("a"), b0, b.apps(b.const(n_eq, [lu]), b1, b0, b0)))
  b.add_inductive(n_eq, eq_ty, num_params=2, ctors=[(n_refl, refl_ty)], is_rec=0, lparams=[n_u])
  return n_eq, n_refl


def _add_nat(b: ExportBuilder):
  n_nat = b.name("Nat")
  n_zero = b.name("Nat.zero")
  n_succ = b.name("Nat.succ")
  c_nat = b.const(n_nat)
  b.add_inductive(
      n_nat, b.type_(0), num_params=0,
      ctors=[(n_zero, c_nat), (n_succ, b.arrow(c_nat, c_nat))], is_rec=1,
  )
  return n_nat, n_zero, n_succ


def bench_arena_hash_consing(kr: KernelRunner, total_exprs: int = 50_000) -> BenchResult:
  """Intern 50k exprs at 50% hit rate (25k unique + 25k duplicates) via check_binary."""
  unique = total_exprs // 2
  b = ExportBuilder(dedup=False)
  # First half: unique BVar(0..unique-1)
  for i in range(unique):
    b.bvar(i)
  # Second half: exact duplicates BVar(0..unique-1) -> 50% hit rate
  for i in range(unique):
    b.bvar(i)
  payload = b.build()
  res = kr.check_binary(payload, reinit=True)
  sec = max(res.wall_ms / 1000.0, 1e-9)
  return BenchResult(
      name="arena_hash_50k_50pct",
      ok=res.ok,
      wall_ms=res.wall_ms,
      fuel_used=res.fuel_used,
      nodes_per_sec=total_exprs / sec,
      decls_per_sec=0.0,
      hash_hit_rate=res.stats.hash_hit_rate,
      whnf_steps=res.stats.whnf_steps,
      defeq_calls=res.stats.defeq_calls,
      infer_calls=res.stats.infer_calls,
      peak_pages=res.peak_pages,
      wasm_bytes=kr.wasm_size,
  )


def bench_dag_depth_30(kr: KernelRunner, depth: int = 30) -> BenchResult:
  """Depth-30 shared binary DAG (2^30 tree size, 30 DAG nodes) through instantiate & infer_type."""
  b = ExportBuilder()
  n_A, n_f, n_a = b.name("A"), b.name("f"), b.name("a")
  b.add_axiom(n_A, b.type_(0))
  c_A = b.const(n_A)
  b.add_axiom(n_f, b.arrow(c_A, b.arrow(c_A, c_A)))
  b.add_axiom(n_a, c_A)
  c_f, c_a = b.const(n_f), b.const(n_a)

  # Build DAG of depth 30 under binder x : A (bvar 0)
  node = b.bvar(0)
  for _ in range(depth):
    node = b.apps(c_f, node, node)

  # (fun x : A => dag_30) a  -> forces instantiate1 + infer_type over the 2^30 DAG!
  lam_dag = b.lam(b.name("x"), c_A, node)
  app_dag = b.app(lam_dag, c_a)
  b.add_def(b.name("dag30_def"), c_A, app_dag)

  payload = b.build()
  res = kr.check_binary(payload, reinit=True)
  sec = max(res.wall_ms / 1000.0, 1e-9)
  return BenchResult(
      name=f"dag_depth_{depth}_2e{depth}",
      ok=res.ok,
      wall_ms=res.wall_ms,
      fuel_used=res.fuel_used,
      nodes_per_sec=b.num_cmds / sec,
      decls_per_sec=b.decl_count / sec,
      hash_hit_rate=res.stats.hash_hit_rate,
      whnf_steps=res.stats.whnf_steps,
      defeq_calls=res.stats.defeq_calls,
      infer_calls=res.stats.infer_calls,
      peak_pages=res.peak_pages,
      wasm_bytes=kr.wasm_size,
  )


def bench_deep_spine(kr: KernelRunner, depth: int = 10_000) -> BenchResult:
  """Deep spine of 10k nested App: f (f (... (f a)))."""
  b = ExportBuilder()
  n_A, n_f, n_a = b.name("A"), b.name("f"), b.name("a")
  b.add_axiom(n_A, b.type_(0))
  c_A = b.const(n_A)
  b.add_axiom(n_f, b.arrow(c_A, c_A))
  b.add_axiom(n_a, c_A)
  c_f = b.const(n_f)

  cur = b.const(n_a)
  for _ in range(depth):
    cur = b.app(c_f, cur)
  b.add_def(b.name("spine_10k"), c_A, cur)

  payload = b.build()
  res = kr.check_binary(payload, reinit=True)
  sec = max(res.wall_ms / 1000.0, 1e-9)
  return BenchResult(
      name=f"deep_spine_{depth}",
      ok=res.ok,
      wall_ms=res.wall_ms,
      fuel_used=res.fuel_used,
      nodes_per_sec=depth / sec,
      decls_per_sec=b.decl_count / sec,
      hash_hit_rate=res.stats.hash_hit_rate,
      whnf_steps=res.stats.whnf_steps,
      defeq_calls=res.stats.defeq_calls,
      infer_calls=res.stats.infer_calls,
      peak_pages=res.peak_pages,
      wasm_bytes=kr.wasm_size,
  )


def bench_whnf_nat_beta(kr: KernelRunner, n_val: int = 50, n_beta: int = 500) -> BenchResult:
  """WHNF Nat recursive addition (50 + 50 = 100) + 500 nested beta-reductions."""
  b = ExportBuilder()
  n_eq, n_refl = _add_eq(b)
  n_nat, n_zero, n_succ = _add_nat(b)
  l1 = b.lvl_nat(1)
  c_nat = b.const(n_nat)
  c_zero = b.const(n_zero)
  c_succ = b.const(n_succ)
  c_eq1 = b.const(n_eq, [l1])
  c_refl1 = b.const(n_refl, [l1])

  # add : Nat -> Nat -> Nat := fun a b => Nat.rec.{1} (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
  c_nrec = b.const(b.name("Nat.rec"), [l1])
  motive = b.lam(b.name("_"), c_nat, c_nat)
  step = b.lam(b.name("_"), c_nat, b.lam(b.name("ih"), c_nat, b.app(c_succ, b.bvar(0))))
  add_val = b.lam(
      b.name("a"), c_nat,
      b.lam(b.name("b"), c_nat, b.apps(c_nrec, motive, b.bvar(1), step, b.bvar(0))),
  )
  n_add = b.name("add")
  b.add_def(n_add, b.arrow(c_nat, b.arrow(c_nat, c_nat)), add_val)

  def nat_num(k: int) -> int:
    e = c_zero
    for _ in range(k):
      e = b.app(c_succ, e)
    return e

  # add n_val n_val == 2 * n_val
  lhs = b.apps(b.const(n_add), nat_num(n_val), nat_num(n_val))
  rhs = nat_num(2 * n_val)
  b.add_thm(b.name("add_check"), b.apps(c_eq1, c_nat, lhs, rhs), b.apps(c_refl1, c_nat, rhs))

  # 500 nested beta redexes: (fun x => x) ((fun x => x) ... zero) == zero
  id_nat = b.lam(b.name("x"), c_nat, b.bvar(0))
  beta_chain = c_zero
  for _ in range(n_beta):
    beta_chain = b.app(id_nat, beta_chain)
  b.add_thm(
      b.name("beta_stress"),
      b.apps(c_eq1, c_nat, beta_chain, c_zero),
      b.apps(c_refl1, c_nat, c_zero),
  )

  payload = b.build()
  res = kr.check_binary(payload, reinit=True)
  sec = max(res.wall_ms / 1000.0, 1e-9)
  return BenchResult(
      name=f"whnf_nat_{n_val}_beta_{n_beta}",
      ok=res.ok,
      wall_ms=res.wall_ms,
      fuel_used=res.fuel_used,
      nodes_per_sec=b.num_cmds / sec,
      decls_per_sec=b.decl_count / sec,
      hash_hit_rate=res.stats.hash_hit_rate,
      whnf_steps=res.stats.whnf_steps,
      defeq_calls=res.stats.defeq_calls,
      infer_calls=res.stats.infer_calls,
      peak_pages=res.peak_pages,
      wasm_bytes=kr.wasm_size,
  )


def bench_proof_irrel_o1(kr: KernelRunner, depth: int = 25) -> BenchResult:
  """Proof irrelevance O(1) short-circuit between two distinct 2^25 proof DAGs."""
  b = ExportBuilder()
  n_eq, n_refl = _add_eq(b)
  l0 = b.lvl_zero()
  c_eq0 = b.const(n_eq, [l0])
  c_refl0 = b.const(n_refl, [l0])

  n_P, n_comb, n_p1, n_p2 = b.name("P"), b.name("comb"), b.name("p1"), b.name("p2")
  b.add_axiom(n_P, b.prop())
  c_P = b.const(n_P)
  b.add_axiom(n_comb, b.arrow(c_P, b.arrow(c_P, c_P)))
  b.add_axiom(n_p1, c_P)
  b.add_axiom(n_p2, c_P)
  c_comb = b.const(n_comb)

  dag1 = b.const(n_p1)
  dag2 = b.const(n_p2)
  for _ in range(depth):
    dag1 = b.apps(c_comb, dag1, dag1)
    dag2 = b.apps(c_comb, dag2, dag2)

  b.add_thm(
      b.name("proof_irrel_o1"),
      b.apps(c_eq0, c_P, dag1, dag2),
      b.apps(c_refl0, c_P, dag1),
  )

  payload = b.build()
  res = kr.check_binary(payload, reinit=True)
  sec = max(res.wall_ms / 1000.0, 1e-9)
  return BenchResult(
      name=f"proof_irrel_o1_dag{depth}",
      ok=res.ok,
      wall_ms=res.wall_ms,
      fuel_used=res.fuel_used,
      nodes_per_sec=b.num_cmds / sec,
      decls_per_sec=b.decl_count / sec,
      hash_hit_rate=res.stats.hash_hit_rate,
      whnf_steps=res.stats.whnf_steps,
      defeq_calls=res.stats.defeq_calls,
      infer_calls=res.stats.infer_calls,
      peak_pages=res.peak_pages,
      wasm_bytes=kr.wasm_size,
  )


def run_all() -> List[BenchResult]:
  wasm_bytes, _ = build.assemble()
  kr = KernelRunner(wasm_bytes=wasm_bytes)
  return [
      bench_arena_hash_consing(kr),
      bench_dag_depth_30(kr),
      bench_deep_spine(kr),
      bench_whnf_nat_beta(kr),
      bench_proof_irrel_o1(kr),
  ]


def print_table(results: List[BenchResult]) -> None:
  if not results:
    return
  print(f"Wasm binary size: {results[0].wasm_bytes:,} bytes | Peak memory: {max(r.peak_pages for r in results)} pages ({max(r.peak_pages for r in results)*64} KiB)")
  print("-" * 116)
  print(
      f"{'Benchmark':<26} {'OK':<4} {'Wall(ms)':>10} {'Fuel':>14} "
      f"{'Nodes/s':>12} {'Decls/s':>10} {'HitRate':>8} {'WHNF':>8} {'DefEq':>8}"
  )
  print("-" * 116)
  for r in results:
    print(
        f"{r.name:<26} {'PASS' if r.ok else 'FAIL':<4} {r.wall_ms:>10.2f} {r.fuel_used:>14,} "
        f"{r.nodes_per_sec:>12,.0f} {r.decls_per_sec:>10,.1f} {r.hash_hit_rate*100:>7.1f}% "
        f"{r.whnf_steps:>8,} {r.defeq_calls:>8,}"
    )
  print("-" * 116)


def main():
  parser = argparse.ArgumentParser(description="lean-asm microbenchmark suite")
  parser.add_argument("--json", action="store_true", help="Emit JSON output")
  args = parser.parse_args()
  results = run_all()
  if args.json:
    print(json.dumps([asdict(r) for r in results], indent=2))
  else:
    print_table(results)
  if not all(r.ok for r in results):
    sys.exit(1)


if __name__ == "__main__":
  main()
