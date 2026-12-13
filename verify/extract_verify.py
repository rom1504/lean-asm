#!/usr/bin/env python3
"""
100% Auto-Decode Wasm32 bytecode extractor for `VERIFY_PROFILE=1` (`build/lean_kernel_verify.wasm`).

Reads `build/lean_kernel_verify.wasm`, computes its exact SHA-256 (`VERIFY_WASM_SHA256`),
asserts:
  - 100% of defined functions are decodable by `Wasm.TypedDecode.decodeTypedBody` (0 skipped)
  - 0 indirect-call table entries (Section 9 empty)
  - 0 `call_indirect` (0x11) instructions in any function body
  - 0 `v128` SIMD (0xFD) instructions in any function body

and generates:
  - verify/GeneratedVerify/Bytes/Chunk00.lean, Chunk01.lean, ...
  - verify/GeneratedVerify/VerifyKernelBytes.lean

Usage:
  python3 verify/extract_verify.py          # regenerate verify/GeneratedVerify/*
  python3 verify/extract_verify.py --check  # fail if any generated file drifted or is stale
  python3 verify/extract_verify.py --stats  # print extraction & coverage statistics
"""

import argparse
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import extract_all as ea

WASM_PATH = "build/lean_kernel_verify.wasm"
GEN_DIR = "verify/GeneratedVerify"


def scan_body_opcodes(bs: bytes):
    """Walk a decodable Wasm function body and count (call_indirect_cnt, simd_cnt)."""
    loc = ea._decode_typed_locals(bs)
    if loc is None:
        return None
    pos = loc[1]
    counts = [0, 0]  # [call_indirect, simd]

    def walk(p: int):
        while True:
            if p >= len(bs):
                return None
            op = bs[p]
            p += 1
            if op in (0x0B, 0x05):
                return op, p
            if op == 0xFD:
                counts[1] += 1
                return None
            if op in ea._SIMPLE_OPS:
                continue
            if op in (0x02, 0x03):
                if p >= len(bs) or bs[p] not in (0x40, 0x7F, 0x7E):
                    return None
                p += 1
                r = walk(p)
                if r is None or r[0] != 0x0B:
                    return None
                p = r[1]
            elif op == 0x04:
                if p >= len(bs) or bs[p] not in (0x40, 0x7F, 0x7E):
                    return None
                p += 1
                r = walk(p)
                if r is None:
                    return None
                if r[0] == 0x0B:
                    p = r[1]
                elif r[0] == 0x05:
                    r2 = walk(r[1])
                    if r2 is None or r2[0] != 0x0B:
                        return None
                    p = r2[1]
                else:
                    return None
            elif op == 0x0E:
                r = ea._decode_uleb(bs, p)
                if r is None:
                    return None
                cnt, p = r
                for _ in range(cnt + 1):
                    r = ea._decode_uleb(bs, p)
                    if r is None:
                        return None
                    p = r[1]
            elif op in ea._ULEB_OPS:
                r = ea._decode_uleb(bs, p)
                if r is None:
                    return None
                p = r[1]
            elif op == 0x11:
                counts[0] += 1
                r1 = ea._decode_uleb(bs, p)
                if r1 is None:
                    return None
                r2 = ea._decode_uleb(bs, r1[1])
                if r2 is None:
                    return None
                p = r2[1]
            elif op in ea._MEM_OPS:
                r = ea._decode_memarg(bs, p)
                if r is None:
                    return None
                p = r[2]
            elif op == 0x41:
                r = ea._decode_sleb32(bs, p)
                if r is None:
                    return None
                p = r[1]
            elif op == 0x42:
                r = ea._decode_sleb64(bs, p)
                if r is None:
                    return None
                p = r[1]
            elif op == 0xFC:
                if p + 3 <= len(bs) and bs[p : p + 3] == b"\x0a\x00\x00":
                    p += 3
                elif p + 2 <= len(bs) and bs[p : p + 2] == b"\x0b\x00":
                    p += 2
                else:
                    return None
            else:
                return None

    res = walk(pos)
    if res is None or res[0] != 0x0B or res[1] != len(bs):
        return None
    return counts[0], counts[1]


def verify_profile_invariants(info: dict) -> None:
    """Assert 100% decoded, 0 skipped, 0 indirect table entries, 0 call_indirect, 0 v128."""
    funcs = info["funcs"]
    non_dec = [f for f in funcs if not f["decodable"]]
    if non_dec:
        names = ", ".join(f"${f['name']} (idx {f['idx']})" for f in non_dec)
        raise AssertionError(f"VERIFY_PROFILE=1 requires 100% decodable functions, but {len(non_dec)} failed: {names}")

    table_entries = info.get("table_entries", {})
    if table_entries:
        raise AssertionError(f"VERIFY_PROFILE=1 requires 0 indirect table entries, found {len(table_entries)}")

    total_ci = 0
    total_simd = 0
    for f in funcs:
        res = scan_body_opcodes(f["body"])
        if res is None:
            raise AssertionError(f"Opcode scan failed on ${f['name']} (idx {f['idx']})")
        ci, simd = res
        if ci > 0:
            raise AssertionError(f"Forbidden call_indirect ({ci}) in ${f['name']} (idx {f['idx']})")
        if simd > 0:
            raise AssertionError(f"Forbidden v128 SIMD ({simd}) in ${f['name']} (idx {f['idx']})")
        total_ci += ci
        total_simd += simd

    assert total_ci == 0 and total_simd == 0


def generate_verify_kernel_bytes_split(info: dict, wasm_path: str, target_lines: int = 750) -> dict:
    """Split `GeneratedVerify` function specs into ~750-LOC chunk modules under `Bytes/`
    plus a thin re-export + lookup table `VerifyKernelBytes.lean`."""
    funcs = info["funcs"]
    by_idx = {f["idx"]: f for f in funcs}
    max_idx = max(f["idx"] for f in funcs)

    chunks = []
    cur_chunk = []
    cur_lines = 16
    for f in funcs:
        est_lines = 5 + (len(f["body"]) + 15) // 16
        if cur_chunk and cur_lines + est_lines > target_lines:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_lines = 16
        cur_chunk.append(f)
        cur_lines += est_lines
    if cur_chunk:
        chunks.append(cur_chunk)

    files = {}
    chunk_imports = []
    chunk_id_defs = []
    for ci, chunk in enumerate(chunks):
        mod_name = f"Chunk{ci:02d}"
        rel_path = f"Bytes/{mod_name}.lean"
        chunk_imports.append(f"import GeneratedVerify.Bytes.{mod_name}")
        cout = [
            "import Wasm.Eval",
            "",
            "/-!",
            "  AUTO-GENERATED by `verify/extract_verify.py` — DO NOT EDIT BY HAND.",
            f"  Chunk {ci:02d} of `GeneratedVerify` (`VERIFY_PROFILE=1`) Wasm32 function specs ({len(chunk)} functions).",
            f"  Source binary: `{wasm_path}`",
            f"  SHA-256: `{info['sha256']}`",
            "-/",
            "",
            "namespace GeneratedVerify",
            "",
            f'private def VERIFY_WASM_SHA256_CHUNK : String := "{info["sha256"]}"',
            "",
        ]
        for f in chunk:
            idx = f["idx"]
            nm = f["name"]
            blen = len(f["body"])
            cout.append(f"/-- `${nm}` (func idx {idx}, {blen} bytes, {f['num_params']} params -> {f['num_results']} results). -/")
            cout.append(f"def spec_{idx} : Wasm.FuncSpec :=")
            cout.append(f"  {{ numParams := {f['num_params']}, numResults := {f['num_results']},")
            cout.append(f"    rawBytes := {ea.format_bytes_lean(f['body'], 16)} }}")
            cout.append("")
        cids = ", ".join(str(f["idx"]) for f in chunk)
        cspecs = ", ".join(f"spec_{f['idx']}" for f in chunk)
        cout.append(f"/-- Function indices in chunk {ci:02d}. -/")
        cout.append(f"def chunk{ci:02d}Ids : List Nat := [{cids}]")
        cout.append("")
        cout.append(f"/-- Function specs in chunk {ci:02d}. -/")
        cout.append(f"def chunk{ci:02d}Specs : List Wasm.FuncSpec := [{cspecs}]")
        cout.append("")
        cout.append("end GeneratedVerify")
        cout.append("")
        files[rel_path] = "\n".join(cout)
        chunk_id_defs.append(f"chunk{ci:02d}Ids")

    out = [
        "import Wasm.Eval",
        *chunk_imports,
        "",
        "/-!",
        "  AUTO-GENERATED by `verify/extract_verify.py` — DO NOT EDIT BY HAND.",
        "  100% auto-decoded `VERIFY_PROFILE=1` Wasm32 function table (`GeneratedVerify`).",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        f"  Decodable functions: {len(funcs)} / {info['total_defined_funcs']} (100.00%, 0 skipped, 0 call_indirect, 0 v128)",
        f"  Bytecode: {info['total_body_bytes']} / {info['code_sec_bytes']} code-section bytes",
        f"  Split across {len(chunks)} chunk modules under `GeneratedVerify.Bytes.*`.",
        "-/",
        "",
        "namespace GeneratedVerify",
        "",
        f'def VERIFY_WASM_SHA256 : String := "{info["sha256"]}"',
        "def wasmSha256 : String := VERIFY_WASM_SHA256",
        f"def wasmSizeBytes : Nat := {info['size']}",
        f"def importedFuncCount : Nat := {info['imp_funcs']}",
        f"def totalDefinedFuncs : Nat := {info['total_defined_funcs']}",
        f"def totalCodeSectionBytes : Nat := {info['code_sec_bytes']}",
        f"def decodableFuncCount : Nat := {len(funcs)}",
        f"def decodableBodyBytes : Nat := {info['total_body_bytes']}",
        f"def chunkCount : Nat := {len(chunks)}",
        "",
    ]

    out.append("/-- O(1) lookup table indexed by Wasm function index for all 100%-decoded VERIFY_PROFILE=1 functions. -/")
    out.append("def verifyKernelTable : Array (Option Wasm.FuncSpec) := #[")
    row = []
    for idx in range(max_idx + 1):
        entry = f"some spec_{idx}" if idx in by_idx else "none"
        row.append(entry)
        if len(row) == 8 or idx == max_idx:
            comma = "," if idx < max_idx else ""
            out.append("  " + ", ".join(row) + comma)
            row = []
    out.append("]")
    out.append("")

    out.append(f"/-- Complete `Wasm.ModuleEnv` containing 100% of defined functions of `{wasm_path}` (0 indirect table entries). -/")
    out.append("def verifyKernelEnv : Wasm.ModuleEnv := fun fidx =>")
    out.append("  verifyKernelTable.getD fidx none")
    out.append("")

    ids_str = ", ".join(str(f["idx"]) for f in funcs)
    out.append(f"/-- List of all {len(funcs)} defined function indices in `{wasm_path}`. -/")
    out.append(f"def verifyFuncIds : List Nat := [{ids_str}]")
    out.append("")

    out.append("/-- Byte length of each function body in `verifyKernelEnv`. -/")
    out.append("def funcByteLen (fidx : Nat) : Nat :=")
    out.append("  match verifyKernelEnv fidx with")
    out.append("  | some s => s.rawBytes.length")
    out.append("  | none => 0")
    out.append("")
    out.append("end GeneratedVerify")
    out.append("")

    files["VerifyKernelBytes.lean"] = "\n".join(out)
    return files


def main() -> int:
    parser = argparse.ArgumentParser(description="Extract VERIFY_PROFILE=1 Wasm32 bytecode into verify/GeneratedVerify/")
    parser.add_argument("--wasm", default=WASM_PATH, help="Path to lean_kernel_verify.wasm")
    parser.add_argument("--out", default=GEN_DIR, help="Output directory (default: verify/GeneratedVerify)")
    parser.add_argument("--check", action="store_true", help="Check generated files match the Wasm binary without modifying them")
    parser.add_argument("--stats", action="store_true", help="Print extraction statistics and exit")
    args = parser.parse_args()

    if not os.path.isfile(args.wasm):
        print(f"ERROR: Wasm binary not found: {args.wasm} (run `make verify-wasi` first)", file=sys.stderr)
        return 1

    info = ea.parse_wasm(args.wasm)
    verify_profile_invariants(info)

    if args.stats:
        tot = info["total_defined_funcs"]
        dec = sum(1 for f in info["funcs"] if f["decodable"])
        print(f"Wasm binary : {args.wasm} ({info['size']} bytes, SHA-256: {info['sha256']})")
        print(f"Decodable   : {dec} / {tot} functions ({100.0 * dec / tot:.2f}%)")
        print(f"Bytecode    : {info['total_body_bytes']} / {info['code_sec_bytes']} code-section bytes")
        print(f"Table slots : {len(info['table_entries'])} (0 call_indirect, 0 v128)")
        return 0

    files = generate_verify_kernel_bytes_split(info, args.wasm)
    expected_rel_paths = set(files.keys())

    if args.check:
        drifted = []
        for rel, content in sorted(files.items()):
            full = os.path.join(args.out, rel)
            if not os.path.isfile(full):
                drifted.append(f"MISSING: {full}")
                continue
            with open(full, "r", encoding="utf-8") as f:
                if f.read() != content:
                    drifted.append(f"DRIFTED: {full}")
        # Check for stale .lean files
        for root, _dirs, fnames in os.walk(args.out):
            for fn in fnames:
                if fn.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(root, fn), args.out)
                    if rel not in expected_rel_paths:
                        drifted.append(f"STALE: {os.path.join(args.out, rel)}")
        if drifted:
            for d in drifted:
                print(d, file=sys.stderr)
            return 1
        print(f"VERIFY_SYNC OK: {len(files)} files match {args.wasm} ({info['sha256'][:16]}..., {info['total_defined_funcs']}/{info['total_defined_funcs']} 100% decoded)")
        return 0

    # Write files and clean stale chunks
    os.makedirs(os.path.join(args.out, "Bytes"), exist_ok=True)
    for rel, content in sorted(files.items()):
        full = os.path.join(args.out, rel)
        with open(full, "w", encoding="utf-8") as f:
            f.write(content)
    for root, _dirs, fnames in os.walk(args.out):
        for fn in fnames:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, fn), args.out)
                if rel not in expected_rel_paths:
                    os.remove(os.path.join(root, fn))

    print(f"Generated {len(files)} files in {args.out}/ ({info['total_defined_funcs']}/{info['total_defined_funcs']} functions 100% decoded, SHA-256: {info['sha256']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
