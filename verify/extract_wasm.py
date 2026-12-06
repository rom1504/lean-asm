#!/usr/bin/env python3
"""
Extract exact raw Wasm32 function bytecode, function/global indices, and SHA-256
from build/lean_kernel_wasi.wasm into verify/Generated/KernelBytes.lean.

Usage:
  python3 verify/extract_wasm.py          # regenerate verify/Generated/KernelBytes.lean
  python3 verify/extract_wasm.py --check  # fail if build/lean_kernel_wasi.wasm drifted
  python3 verify/extract_wasm.py --stats  # print bytecode & function coverage stats
"""

import argparse
import hashlib
import os
import sys

WASM_PATH = "build/lean_kernel_wasi.wasm"
OUT_PATH = "verify/Generated/KernelBytes.lean"

TARGET_FUNCS = [
    ("set_error",         3, 0),
    ("get_error",         0, 1),
    ("clear_error",       0, 0),
    ("write_canaries",    0, 0),
    ("check_canaries",    0, 1),
    ("bump_cache_epoch",  0, 0),
    ("cache_epoch_for",   2, 1),
    ("cache_epoch_valid", 1, 1),
    ("aux_alloc",         1, 1),
    ("aux_mark",          0, 1),
    ("aux_reclaim",       1, 0),
    ("str_intern",        2, 1),
    ("lctx_push",         4, 1),
    ("lctx_pop",          0, 0),
    ("lctx_get_type",     1, 1),
    ("lctx_get_val",      1, 1),
    ("expr_get_has_lp",   1, 1),
    ("expr_set_has_lp",   2, 0),
    ("level_is_zero",     1, 1),
    ("level_is_nonzero",  1, 1),
    ("level_mk_max",      2, 1),
    ("level_mk_imax",     2, 1),
    ("level_get_base",    1, 1),
    ("level_get_offset",  1, 1),
    ("lvl_list_eq",       3, 1),
    ("hash_mix",          2, 1),
    ("u32_max",           2, 1),
]

TARGET_GLOBALS = [
    "g_str_ptr",
    "g_aux_ptr",
    "g_lctx_sp",
    "g_lctx_gen",
    "g_cache_epoch",
    "g_trans_epoch",
    "g_decl_mark",
]


def read_uleb(buf: bytes, pos: int):
    res, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if not (b & 0x80):
            return res, pos
        shift += 7


def parse_wasm(wasm_path: str):
    with open(wasm_path, "rb") as f:
        data = f.read()

    if data[:4] != b"\x00asm":
        raise ValueError(f"{wasm_path} is not a valid Wasm binary")

    sha256 = hashlib.sha256(data).hexdigest()
    pos = 8
    sections = {}
    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_len, pos = read_uleb(data, pos)
        sections.setdefault(sec_id, []).append((pos, pos + sec_len))
        pos += sec_len

    # Count imported functions (section 2)
    imp_funcs = 0
    if 2 in sections:
        s, _ = sections[2][0]
        cnt, p = read_uleb(data, s)
        for _ in range(cnt):
            mlen, p = read_uleb(data, p)
            p += mlen
            nlen, p = read_uleb(data, p)
            p += nlen
            kind = data[p]
            p += 1
            if kind == 0:  # func
                _, p = read_uleb(data, p)
                imp_funcs += 1
            elif kind == 1:  # table
                p += 1
                flags = data[p]; p += 1
                _, p = read_uleb(data, p)
                if flags & 1:
                    _, p = read_uleb(data, p)
            elif kind == 2:  # mem
                flags = data[p]; p += 1
                _, p = read_uleb(data, p)
                if flags & 1:
                    _, p = read_uleb(data, p)
            elif kind == 3:  # global
                p += 2

    # Parse custom "name" section (section 0)
    func_names = {}
    global_names = {}
    for s, e in sections.get(0, []):
        nlen, p = read_uleb(data, s)
        sec_name = data[p : p + nlen].decode("utf-8", errors="replace")
        p += nlen
        if sec_name == "name":
            while p < e:
                sub_id = data[p]
                p += 1
                sub_len, p = read_uleb(data, p)
                sub_end = p + sub_len
                if sub_id == 1:  # function names
                    cnt, p2 = read_uleb(data, p)
                    for _ in range(cnt):
                        idx, p2 = read_uleb(data, p2)
                        nl, p2 = read_uleb(data, p2)
                        nm = data[p2 : p2 + nl].decode("utf-8")
                        p2 += nl
                        func_names[nm] = idx
                elif sub_id == 7:  # global names
                    cnt, p2 = read_uleb(data, p)
                    for _ in range(cnt):
                        idx, p2 = read_uleb(data, p2)
                        nl, p2 = read_uleb(data, p2)
                        nm = data[p2 : p2 + nl].decode("utf-8")
                        p2 += nl
                        global_names[nm] = idx
                p = sub_end

    # Parse code section (section 10)
    s, e = sections[10][0]
    code_sec_len = e - s
    cnt, p = read_uleb(data, s)
    bodies = []
    for _ in range(cnt):
        blen, p = read_uleb(data, p)
        bodies.append(data[p : p + blen])
        p += blen

    return {
        "sha256": sha256,
        "size": len(data),
        "imp_funcs": imp_funcs,
        "total_defined_funcs": cnt,
        "code_sec_bytes": code_sec_len,
        "total_body_bytes": sum(len(b) for b in bodies),
        "func_names": func_names,
        "global_names": global_names,
        "bodies": bodies,
    }


def format_bytes_lean(b: bytes) -> str:
    items = [f"0x{x:02x}" for x in b]
    lines = []
    for i in range(0, len(items), 12):
        chunk = ", ".join(items[i : i + 12])
        lines.append(f"  {chunk}")
    return "[\n" + ",\n".join(lines) + "\n]"


def generate_lean(info: dict) -> str:
    func_names = info["func_names"]
    global_names = info["global_names"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]

    out = []
    out.append("/-!")
    out.append("  AUTO-GENERATED by `verify/extract_wasm.py` — DO NOT EDIT BY HAND.")
    out.append(f"  Source binary: `{WASM_PATH}`")
    out.append(f"  SHA-256: `{info['sha256']}`")
    out.append("-/")
    out.append("")
    out.append("namespace Generated")
    out.append("")
    out.append(f'def wasmSha256 : String := "{info["sha256"]}"')
    out.append(f"def wasmSizeBytes : Nat := {info['size']}")
    out.append(f"def importedFuncCount : Nat := {imp}")
    out.append(f"def totalDefinedFuncs : Nat := {info['total_defined_funcs']}")
    out.append(f"def totalCodeSectionBytes : Nat := {info['code_sec_bytes']}")
    out.append(f"def totalFuncBodyBytes : Nat := {info['total_body_bytes']}")
    out.append("")
    out.append("namespace GlobalId")
    for g in TARGET_GLOBALS:
        if g not in global_names:
            raise KeyError(f"Global ${g} not found in Wasm name section")
        out.append(f"  def {g} : Nat := {global_names[g]}")
    out.append("end GlobalId")
    out.append("")
    out.append("namespace FuncId")
    for name, _, _ in TARGET_FUNCS:
        if name not in func_names:
            raise KeyError(f"Function ${name} not found in Wasm name section")
        out.append(f"  def {name} : Nat := {func_names[name]}")
    out.append("end FuncId")
    out.append("")

    verified_bytes = 0
    for name, num_params, num_results in TARGET_FUNCS:
        idx = func_names[name]
        body = bodies[idx - imp]
        verified_bytes += len(body)
        out.append(f"/-- Exact raw Wasm32 bytecode of `${name}` (func idx {idx}, {len(body)} bytes). -/")
        out.append(f"def rawBody_{name} : List UInt8 := {format_bytes_lean(body)}")
        out.append("")

    out.append(f"def verifiedFuncCount : Nat := {len(TARGET_FUNCS)}")
    out.append(f"def verifiedBodyBytes : Nat := {verified_bytes}")
    out.append("")
    out.append("end Generated")
    out.append("")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Check that KernelBytes.lean matches the binary")
    parser.add_argument("--stats", action="store_true", help="Print verification coverage statistics")
    parser.add_argument("--wasm", default=WASM_PATH)
    parser.add_argument("--out", default=OUT_PATH)
    args = parser.parse_args()

    info = parse_wasm(args.wasm)
    content = generate_lean(info)

    if args.stats:
        imp = info["imp_funcs"]
        v_bytes = sum(len(info["bodies"][info["func_names"][n] - imp]) for n, _, _ in TARGET_FUNCS)
        n_funcs = len(TARGET_FUNCS)
        tot_funcs = info["total_defined_funcs"]
        tot_code = info["code_sec_bytes"]
        print(f"Wasm binary : {args.wasm} ({info['size']} bytes, SHA-256: {info['sha256'][:16]}...)")
        print(f"Functions   : {n_funcs} / {tot_funcs} defined functions ({100.0 * n_funcs / tot_funcs:.2f}%)")
        print(f"Bytecode    : {v_bytes} / {tot_code} code-section bytes ({100.0 * v_bytes / tot_code:.2f}%)")
        for n, _, _ in TARGET_FUNCS:
            idx = info["func_names"][n]
            blen = len(info["bodies"][idx - imp])
            print(f"  - ${n:<18s} func_idx={idx:<3d}  {blen:>3d} bytes")
        return

    if args.check:
        if not os.path.exists(args.out):
            print(f"ERROR: {args.out} does not exist. Run `python3 verify/extract_wasm.py`.", file=sys.stderr)
            sys.exit(1)
        with open(args.out, "r") as f:
            existing = f.read()
        if existing != content:
            print(
                f"ERROR: {args.out} is out of date with {args.wasm} (SHA-256 {info['sha256']})!\n"
                "Re-run `python3 verify/extract_wasm.py` and re-verify all Lean proofs.",
                file=sys.stderr,
            )
            sys.exit(1)
        print(f"OK: {args.out} matches {args.wasm} (SHA-256: {info['sha256']})")
        return

    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as f:
        f.write(content)
    print(f"Generated {args.out} from {args.wasm} (SHA-256: {info['sha256']})")


if __name__ == "__main__":
    main()
