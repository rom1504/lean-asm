#!/usr/bin/env python3
"""
Extract all Wasm.Decode-decodable functions (raw bytecode, arities, names, indices,
and SHA-256) from build/lean_kernel_wasi.wasm into verify/Generated/AllKernelBytes.lean.

Usage:
  python3 verify/extract_all.py          # regenerate verify/Generated/AllKernelBytes.lean
  python3 verify/extract_all.py --check  # fail if build/lean_kernel_wasi.wasm drifted
  python3 verify/extract_all.py --stats  # print decodable & call-graph stats
"""

import argparse
import hashlib
import os
import sys

WASM_PATH = "build/lean_kernel_wasi.wasm"
OUT_PATH = "verify/Generated/AllKernelBytes.lean"


def read_uleb(buf: bytes, pos: int):
    res, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if not (b & 0x80):
            return res, pos
        shift += 7


# ---------------------------------------------------------------------------
# Exact mirror of Wasm.Decode.decodeBody (verify/Wasm/Decode.lean)
# ---------------------------------------------------------------------------

def _decode_uleb(bs: bytes, pos: int):
    acc, shift = 0, 0
    for _ in range(10):
        if pos >= len(bs):
            return None
        b = bs[pos]
        pos += 1
        acc += (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return acc, pos
        shift += 7
    return None


def _decode_sleb32(bs: bytes, pos: int):
    acc, shift = 0, 0
    for _ in range(10):
        if pos >= len(bs):
            return None
        b = bs[pos]
        pos += 1
        acc |= (b & 0x7F) << shift
        next_shift = shift + 7
        if (b & 0x80) == 0:
            if next_shift < 32 and (b & 0x40) != 0:
                acc |= (0xFFFFFFFF << next_shift) & 0xFFFFFFFF
            return acc & 0xFFFFFFFF, pos
        shift = next_shift
    return None


def _decode_locals(bs: bytes):
    r = _decode_uleb(bs, 0)
    if r is None:
        return None
    ng, pos = r
    tot = 0
    for _ in range(ng):
        r = _decode_uleb(bs, pos)
        if r is None:
            return None
        cnt, pos = r
        if pos >= len(bs) or bs[pos] != 0x7F:
            return None
        pos += 1
        tot += cnt
    return tot, pos


def _decode_memarg(bs: bytes, pos: int):
    r1 = _decode_uleb(bs, pos)
    if r1 is None:
        return None
    al, pos = r1
    r2 = _decode_uleb(bs, pos)
    if r2 is None:
        return None
    off, pos = r2
    return al, off & 0xFFFFFFFF, pos


_SIMPLE_OPS = {
    0x00, 0x01, 0x0F, 0x1A, 0x1B,
    0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F,
    0x6A, 0x6B, 0x6C, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76,
}
_ULEB_OPS = {0x0C, 0x0D, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24}
_MEM_OPS = {0x28, 0x2D, 0x36, 0x3A}


def _decode_instrs(bs: bytes, pos: int):
    while True:
        if pos >= len(bs):
            return None
        op = bs[pos]
        pos += 1
        if op in (0x0B, 0x05):
            return op, pos
        if op in _SIMPLE_OPS:
            continue
        if op in (0x02, 0x03):
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F):
                return None
            pos += 1
            r = _decode_instrs(bs, pos)
            if r is None or r[0] != 0x0B:
                return None
            pos = r[1]
        elif op == 0x04:
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F):
                return None
            pos += 1
            r = _decode_instrs(bs, pos)
            if r is None:
                return None
            if r[0] == 0x0B:
                pos = r[1]
            elif r[0] == 0x05:
                r2 = _decode_instrs(bs, r[1])
                if r2 is None or r2[0] != 0x0B:
                    return None
                pos = r2[1]
            else:
                return None
        elif op in _ULEB_OPS:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            pos = r[1]
        elif op in _MEM_OPS:
            r = _decode_memarg(bs, pos)
            if r is None:
                return None
            pos = r[2]
        elif op == 0x41:
            r = _decode_sleb32(bs, pos)
            if r is None:
                return None
            pos = r[1]
        elif op == 0xFC:
            if pos + 3 <= len(bs) and bs[pos : pos + 3] == b"\x0a\x00\x00":
                pos += 3
            else:
                return None
        else:
            return None


def is_decodable(bs: bytes) -> bool:
    loc = _decode_locals(bs)
    if loc is None:
        return False
    r = _decode_instrs(bs, loc[1])
    if r is None:
        return False
    term, endpos = r
    return term == 0x0B and endpos == len(bs)


# ---------------------------------------------------------------------------
# Wasm module parser
# ---------------------------------------------------------------------------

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

    # Section 1: Types -> list of (num_params, num_results)
    types = []
    if 1 in sections:
        s, _ = sections[1][0]
        cnt, p = read_uleb(data, s)
        for _ in range(cnt):
            assert data[p] == 0x60
            p += 1
            np, p = read_uleb(data, p)
            p += np
            nr, p = read_uleb(data, p)
            p += nr
            types.append((np, nr))

    # Section 2: Imports -> count imported functions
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
            if kind == 0:
                _, p = read_uleb(data, p)
                imp_funcs += 1
            elif kind == 1:
                p += 1
                flags = data[p]; p += 1
                _, p = read_uleb(data, p)
                if flags & 1:
                    _, p = read_uleb(data, p)
            elif kind == 2:
                flags = data[p]; p += 1
                _, p = read_uleb(data, p)
                if flags & 1:
                    _, p = read_uleb(data, p)
            elif kind == 3:
                p += 2

    # Section 3: Function type indices
    func_type_idxs = []
    if 3 in sections:
        s, _ = sections[3][0]
        cnt, p = read_uleb(data, s)
        for _ in range(cnt):
            tidx, p = read_uleb(data, p)
            func_type_idxs.append(tidx)

    # Section 0: Custom "name" section
    idx_to_name = {}
    for s, e in sections.get(0, []):
        nlen, p = read_uleb(data, s)
        sec_name = data[p : p + nlen].decode("utf-8", errors="replace")
        p += nlen
        if sec_name == "name":
            while p < e:
                sub_id = data[p]; p += 1
                sub_len, p = read_uleb(data, p)
                sub_end = p + sub_len
                if sub_id == 1:
                    cnt, p2 = read_uleb(data, p)
                    for _ in range(cnt):
                        idx, p2 = read_uleb(data, p2)
                        nl, p2 = read_uleb(data, p2)
                        nm = data[p2 : p2 + nl].decode("utf-8")
                        p2 += nl
                        idx_to_name[idx] = nm
                p = sub_end

    # Section 10: Code section
    s, e = sections[10][0]
    code_sec_len = e - s
    cnt, p = read_uleb(data, s)
    bodies = []
    for _ in range(cnt):
        blen, p = read_uleb(data, p)
        bodies.append(data[p : p + blen])
        p += blen

    funcs = []
    for i, body in enumerate(bodies):
        fidx = imp_funcs + i
        np, nr = types[func_type_idxs[i]]
        name = idx_to_name.get(fidx, f"func_{fidx}")
        funcs.append({
            "idx": fidx,
            "name": name,
            "num_params": np,
            "num_results": nr,
            "body": body,
            "decodable": is_decodable(body),
        })

    return {
        "sha256": sha256,
        "size": len(data),
        "imp_funcs": imp_funcs,
        "total_defined_funcs": cnt,
        "code_sec_bytes": code_sec_len,
        "total_body_bytes": sum(len(b) for b in bodies),
        "funcs": funcs,
    }


def format_bytes_lean(b: bytes) -> str:
    items = [f"0x{x:02x}" for x in b]
    lines = []
    for i in range(0, len(items), 16):
        lines.append("  " + ", ".join(items[i : i + 16]))
    return "[\n" + ",\n".join(lines) + "\n]"


def generate_lean(info: dict) -> str:
    funcs = info["funcs"]
    dec_funcs = [f for f in funcs if f["decodable"]]
    dec_by_idx = {f["idx"]: f for f in dec_funcs}
    max_idx = max(f["idx"] for f in funcs)

    out = []
    out.append("import Wasm.Eval")
    out.append("")
    out.append("/-!")
    out.append("  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.")
    out.append(f"  Source binary: `{WASM_PATH}`")
    out.append(f"  SHA-256: `{info['sha256']}`")
    out.append(f"  Decodable functions: {len(dec_funcs)} / {info['total_defined_funcs']}"
               f" ({sum(len(f['body']) for f in dec_funcs)} / {info['code_sec_bytes']} code-section bytes)")
    out.append("-/")
    out.append("")
    out.append("namespace Generated.All")
    out.append("")
    out.append(f'def wasmSha256 : String := "{info["sha256"]}"')
    out.append(f"def totalDefinedFuncs : Nat := {info['total_defined_funcs']}")
    out.append(f"def totalCodeSectionBytes : Nat := {info['code_sec_bytes']}")
    out.append(f"def decodableFuncCount : Nat := {len(dec_funcs)}")
    out.append(f"def decodableBodyBytes : Nat := {sum(len(f['body']) for f in dec_funcs)}")
    out.append("")

    for f in dec_funcs:
        idx = f["idx"]
        nm = f["name"]
        blen = len(f["body"])
        out.append(f"/-- `${nm}` (func idx {idx}, {blen} bytes, {f['num_params']} params -> {f['num_results']} results). -/")
        out.append(f"def spec_{idx} : Wasm.FuncSpec :=")
        out.append(f"  {{ numParams := {f['num_params']}, numResults := {f['num_results']},")
        out.append(f"    rawBytes := {format_bytes_lean(f['body'])} }}")
        out.append("")

    out.append("/-- O(1) lookup table indexed by Wasm function index for all decodable functions. -/")
    out.append("def allKernelTable : Array (Option Wasm.FuncSpec) := #[")
    row = []
    for idx in range(max_idx + 1):
        entry = f"some spec_{idx}" if idx in dec_by_idx else "none"
        row.append(entry)
        if len(row) == 8 or idx == max_idx:
            comma = "," if idx < max_idx else ""
            out.append("  " + ", ".join(row) + comma)
            row = []
    out.append("]")
    out.append("")

    out.append("/-- Complete `Wasm.ModuleEnv` containing all decodable functions of `build/lean_kernel_wasi.wasm`. -/")
    out.append("def allKernelEnv : Wasm.ModuleEnv := fun fidx => allKernelTable.getD fidx none")
    out.append("")

    out.append("/-- List of all decodable function indices in `build/lean_kernel_wasi.wasm`. -/")
    ids_str = ", ".join(str(f["idx"]) for f in dec_funcs)
    out.append(f"def decodableFuncIds : List Nat := [{ids_str}]")
    out.append("")

    out.append("/-- Byte length of each decodable function body (for verified coverage accounting). -/")
    out.append("def funcByteLen (fidx : Nat) : Nat :=")
    out.append("  match allKernelEnv fidx with")
    out.append("  | some s => s.rawBytes.length")
    out.append("  | none => 0")
    out.append("")
    out.append("end Generated.All")
    out.append("")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Check AllKernelBytes.lean matches the binary")
    parser.add_argument("--stats", action="store_true", help="Print extraction statistics")
    parser.add_argument("--wasm", default=WASM_PATH)
    parser.add_argument("--out", default=OUT_PATH)
    args = parser.parse_args()

    info = parse_wasm(args.wasm)
    content = generate_lean(info)

    if args.stats:
        dec = [f for f in info["funcs"] if f["decodable"]]
        dec_bytes = sum(len(f["body"]) for f in dec)
        print(f"Wasm binary : {args.wasm} ({info['size']} bytes, SHA-256: {info['sha256'][:16]}...)")
        print(f"Decodable   : {len(dec)} / {info['total_defined_funcs']} functions ({100.0 * len(dec) / info['total_defined_funcs']:.2f}%)")
        print(f"Bytecode    : {dec_bytes} / {info['code_sec_bytes']} code-section bytes ({100.0 * dec_bytes / info['code_sec_bytes']:.2f}%)")
        return

    if args.check:
        if not os.path.exists(args.out):
            print(f"ERROR: {args.out} does not exist.", file=sys.stderr)
            sys.exit(1)
        with open(args.out, "r") as f:
            existing = f.read()
        if existing != content:
            print(f"ERROR: {args.out} is out of date with {args.wasm}!", file=sys.stderr)
            sys.exit(1)
        print(f"OK: {args.out} matches {args.wasm} (SHA-256: {info['sha256']})")
        return

    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as f:
        f.write(content)
    dec = [f for f in info["funcs"] if f["decodable"]]
    print(f"Generated {args.out}: {len(dec)} / {info['total_defined_funcs']} functions ({sum(len(f['body']) for f in dec)} bytes)")


if __name__ == "__main__":
    main()
