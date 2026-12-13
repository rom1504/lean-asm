#!/usr/bin/env python3
"""
Canonical unified Wasm32 bytecode extractor for lean-asm formal verification.

Reads `build/lean_kernel_wasi.wasm` once, computes its exact SHA-256 (`WASM_SHA256`),
and generates ALL `verify/Generated/*.lean` modules bound to that single SHA-256:
  - verify/Generated/KernelBytes.lean
  - verify/Generated/AllKernelBytes.lean
  - verify/Generated/DeepKernelBytes.lean
  - verify/Generated/ExprSubstBytes.lean

Also removes any stale `.lean` files in `verify/Generated/` outside the canonical set.

Usage:
  python3 verify/extract_all.py          # regenerate all verify/Generated/*.lean
  python3 verify/extract_all.py --check  # fail if any generated file drifted or is stale
  python3 verify/extract_all.py --stats  # print extraction & coverage statistics
"""

import argparse
import hashlib
import os
import sys

WASM_PATH = "build/lean_kernel_wasi.wasm"
GEN_DIR = "verify/Generated"

CANONICAL_FILES = {
    "KernelBytes.lean",
    "AllKernelBytes.lean",
    "DeepKernelBytes.lean",
    "ExprSubstBytes.lean",
    "VerticalBytes.lean",
}

# ---------------------------------------------------------------------------
# Target lists for each generated Lean module
# ---------------------------------------------------------------------------

KERNEL_TARGET_FUNCS = [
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

KERNEL_TARGET_GLOBALS = [
    "g_str_ptr",
    "g_aux_ptr",
    "g_lctx_sp",
    "g_lctx_gen",
    "g_cache_epoch",
    "g_trans_epoch",
    "g_decl_mark",
]

DEEP_TARGET_GLOBALS = [
    "g_sp_b",
    "g_par_decl_epoch",
]

DEEP_FUNC_IDS = [
    "level_mk_succ_n",
    "level_normalize",
    "level_is_geq_core",
    "level_is_geq",
    "level_is_equiv",
    "chk_expr_tag",
    "chk_expr_a",
    "chk_expr_b",
    "chk_expr_c",
    "chk_expr_d",
    "chk_spb_push",
    "par_expr_decls_lt",
    "level_mk_succ",
    "chk_mk_name_u32x2",
    "env_find",
]

DEEP_BODY_FUNCS = [
    "level_mk_succ_n",
    "level_normalize",
    "level_is_geq_core",
    "level_is_geq",
    "level_is_equiv",
    "chk_expr_tag",
    "chk_expr_a",
    "chk_expr_b",
    "chk_expr_c",
    "chk_expr_d",
    "chk_spb_push",
    "par_expr_decls_lt",
]

EXPR_SUBST_FUNC_IDS = [
    "chk_expr_tag",
    "chk_expr_a",
    "chk_expr_b",
    "chk_expr_c",
    "chk_expr_d",
    "chk_expr_loose_bvar",
    "chk_expr_flags",
    "chk_is_closed",
    "r2_expr_tag",
    "r2_expr_a",
    "r2_expr_b",
    "r2_expr_c",
    "r2_expr_d",
    "r2_expr_flags",
    "r2_expr_lbr",
    "expr_lift_bvars",
    "expr_instantiate1",
    "expr_instantiate_rev",
    "expr_abstract1",
    "r2_subst_bvar_leaf",
    "r2_inst_rev_closed",
    "r2_inst_rev_closed_rec",
    "r2_abstract_range",
    "expr_mk_bvar",
    "expr_mk_app",
    "expr_mk_lam",
    "expr_mk_forall",
    "expr_mk_let",
    "expr_mk_proj",
    "expr_mk_mdata",
    "subst_next_epoch",
    "expr_traverse",
    "r2_abstract_range_rec",
]

EXPR_SUBST_BODY_FUNCS = [
    "chk_expr_tag",
    "chk_expr_a",
    "chk_expr_b",
    "chk_expr_c",
    "chk_expr_d",
    "chk_expr_loose_bvar",
    "chk_expr_flags",
    "chk_is_closed",
    "r2_expr_tag",
    "r2_expr_a",
    "r2_expr_b",
    "r2_expr_c",
    "r2_expr_d",
    "r2_expr_flags",
    "r2_expr_lbr",
    "expr_lift_bvars",
    "expr_instantiate1",
    "expr_instantiate_rev",
    "expr_abstract1",
    "r2_subst_bvar_leaf",
    "r2_inst_rev_closed",
    "r2_inst_rev_closed_rec",
    "r2_abstract_range",
]


# ---------------------------------------------------------------------------
# LEB128 and Wasm.Decode mirror
# ---------------------------------------------------------------------------

def read_uleb(buf: bytes, pos: int):
    res, shift = 0, 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if not (b & 0x80):
            return res, pos
        shift += 7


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
    0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5A,
    0x67, 0x68,
    0x6A, 0x6B, 0x6C, 0x6D, 0x6E, 0x6F, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78,
    0x7C, 0x7D, 0x7E, 0x7F, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88,
    0xA7, 0xAC, 0xAD,
}
_ULEB_OPS = {0x0C, 0x0D, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24}
_MEM_OPS = {0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F, 0x36, 0x37, 0x3A, 0x3B}


def _decode_typed_locals(bs: bytes):
    r = _decode_uleb(bs, 0)
    if r is None:
        return None
    ng, pos = r
    ltypes = []
    for _ in range(ng):
        r = _decode_uleb(bs, pos)
        if r is None:
            return None
        cnt, pos = r
        if pos >= len(bs) or bs[pos] not in (0x7F, 0x7E):
            return None
        vt = ".i32" if bs[pos] == 0x7F else ".i64"
        pos += 1
        ltypes.extend([vt] * cnt)
    return ltypes, pos


def _decode_sleb64(bs: bytes, pos: int):
    acc, shift = 0, 0
    for _ in range(12):
        if pos >= len(bs):
            return None
        b = bs[pos]
        pos += 1
        acc |= (b & 0x7F) << shift
        next_shift = shift + 7
        if (b & 0x80) == 0:
            if next_shift < 64 and (b & 0x40) != 0:
                acc |= (0xFFFFFFFFFFFFFFFF << next_shift) & 0xFFFFFFFFFFFFFFFF
            return acc & 0xFFFFFFFFFFFFFFFF, pos
        shift = next_shift
    return None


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
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F, 0x7E):
                return None
            pos += 1
            r = _decode_instrs(bs, pos)
            if r is None or r[0] != 0x0B:
                return None
            pos = r[1]
        elif op == 0x04:
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F, 0x7E):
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
        elif op == 0x0E:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            cnt, pos = r
            for _ in range(cnt + 1):
                r = _decode_uleb(bs, pos)
                if r is None:
                    return None
                pos = r[1]
        elif op in _ULEB_OPS:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            pos = r[1]
        elif op == 0x11:
            r1 = _decode_uleb(bs, pos)
            if r1 is None:
                return None
            r2 = _decode_uleb(bs, r1[1])
            if r2 is None:
                return None
            pos = r2[1]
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
        elif op == 0x42:
            r = _decode_sleb64(bs, pos)
            if r is None:
                return None
            pos = r[1]
        elif op == 0xFC:
            if pos + 3 <= len(bs) and bs[pos : pos + 3] == b"\x0a\x00\x00":
                pos += 3
            elif pos + 2 <= len(bs) and bs[pos : pos + 2] == b"\x0b\x00":
                pos += 2
            else:
                return None
        else:
            return None


def is_decodable(bs: bytes) -> bool:
    loc = _decode_typed_locals(bs)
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

def parse_wasm(wasm_path: str) -> dict:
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
    func_names = {}
    idx_to_name = {}
    global_names = {}
    for s, e in sections.get(0, []):
        nlen, p = read_uleb(data, s)
        sec_name = data[p : p + nlen].decode("utf-8", errors="replace")
        p += nlen
        if sec_name == "name":
            while p < e:
                sub_id = data[p]; p += 1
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
                        idx_to_name[idx] = nm
                elif sub_id == 7:  # global names
                    cnt, p2 = read_uleb(data, p)
                    for _ in range(cnt):
                        idx, p2 = read_uleb(data, p2)
                        nl, p2 = read_uleb(data, p2)
                        nm = data[p2 : p2 + nl].decode("utf-8")
                        p2 += nl
                        global_names[nm] = idx
                p = sub_end

    # Section 9: Element section (active indirect-call table initialization)
    table_entries = {}
    if 9 in sections:
        s, _ = sections[9][0]
        ecnt, p = read_uleb(data, s)
        for _ in range(ecnt):
            flags, p = read_uleb(data, p)
            if flags == 0:
                tidx = 0
            elif flags == 2:
                tidx, p = read_uleb(data, p)
            else:
                raise ValueError(f"Unsupported element segment flags: {flags}")
            if data[p] != 0x41:
                raise ValueError(f"Expected i32.const (0x41) in element offset expr, got 0x{data[p]:02x}")
            p += 1
            off, p = read_uleb(data, p)
            if data[p] != 0x0B:
                raise ValueError(f"Expected end (0x0b) in element offset expr, got 0x{data[p]:02x}")
            p += 1
            if flags == 2:
                elemkind = data[p]
                p += 1
                if elemkind != 0x00:
                    raise ValueError(f"Unsupported elemkind: 0x{elemkind:02x}")
            nfuncs, p = read_uleb(data, p)
            for slot_off in range(nfuncs):
                fi, p = read_uleb(data, p)
                table_entries[(tidx, off + slot_off)] = fi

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
        "func_names": func_names,
        "idx_to_name": idx_to_name,
        "global_names": global_names,
        "table_entries": table_entries,
        "bodies": bodies,
        "funcs": funcs,
    }


def format_bytes_lean(b: bytes, cols: int = 12) -> str:
    items = [f"0x{x:02x}" for x in b]
    lines = []
    for i in range(0, len(items), cols):
        lines.append("  " + ", ".join(items[i : i + cols]))
    return "[\n" + ",\n".join(lines) + "\n]"


# ---------------------------------------------------------------------------
# Generators for all 4 canonical Lean modules
# ---------------------------------------------------------------------------

def generate_kernel_bytes(info: dict, wasm_path: str) -> str:
    func_names = info["func_names"]
    global_names = info["global_names"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]

    out = [
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        "-/",
        "",
        "namespace Generated",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        f'def wasmSha256 : String := WASM_SHA256',
        f"def wasmSizeBytes : Nat := {info['size']}",
        f"def importedFuncCount : Nat := {imp}",
        f"def totalDefinedFuncs : Nat := {info['total_defined_funcs']}",
        f"def totalCodeSectionBytes : Nat := {info['code_sec_bytes']}",
        f"def totalFuncBodyBytes : Nat := {info['total_body_bytes']}",
        "",
        "namespace GlobalId",
    ]
    for g in KERNEL_TARGET_GLOBALS:
        if g not in global_names:
            raise KeyError(f"Global ${g} not found in Wasm name section")
        out.append(f"  def {g} : Nat := {global_names[g]}")
    out.append("end GlobalId")
    out.append("")
    out.append("namespace FuncId")
    for name, _, _ in KERNEL_TARGET_FUNCS:
        if name not in func_names:
            raise KeyError(f"Function ${name} not found in Wasm name section")
        out.append(f"  def {name} : Nat := {func_names[name]}")
    out.append("end FuncId")
    out.append("")

    verified_bytes = 0
    for name, _, _ in KERNEL_TARGET_FUNCS:
        idx = func_names[name]
        body = bodies[idx - imp]
        verified_bytes += len(body)
        out.append(f"/-- Exact raw Wasm32 bytecode of `${name}` (func idx {idx}, {len(body)} bytes). -/")
        out.append(f"def rawBody_{name} : List UInt8 := {format_bytes_lean(body, 12)}")
        out.append("")

    out.append(f"def verifiedFuncCount : Nat := {len(KERNEL_TARGET_FUNCS)}")
    out.append(f"def verifiedBodyBytes : Nat := {verified_bytes}")
    out.append("")
    out.append("end Generated")
    out.append("")
    return "\n".join(out)


def generate_all_kernel_bytes_split(info: dict, wasm_path: str, target_lines: int = 750) -> dict:
    """Split `Generated.All` function specs into ~750-LOC chunk modules under `Bytes/`
    plus a thin re-export + lookup table `AllKernelBytes.lean` preserving all `Generated.All.*` names."""
    funcs = info["funcs"]
    dec_funcs = [f for f in funcs if f["decodable"]]
    dec_by_idx = {f["idx"]: f for f in dec_funcs}
    max_idx = max(f["idx"] for f in funcs)

    # Partition decodable functions into chunks of roughly `target_lines` lines each.
    chunks = []
    cur_chunk = []
    cur_lines = 16  # module header + footer overhead
    for f in dec_funcs:
        # 5 lines of def boilerplate + ceil(len(body) / 16) byte lines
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
    for ci, chunk in enumerate(chunks):
        mod_name = f"Chunk{ci:02d}"
        rel_path = f"Bytes/{mod_name}.lean"
        chunk_imports.append(f"import Generated.Bytes.{mod_name}")
        cout = [
            "import Wasm.Eval",
            "",
            "/-!",
            "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
            f"  Chunk {ci:02d} of `Generated.All` Wasm32 function specs ({len(chunk)} functions).",
            f"  Source binary: `{wasm_path}`",
            f"  SHA-256: `{info['sha256']}`",
            "-/",
            "",
            "namespace Generated.All",
            "",
            f'private def WASM_SHA256 : String := "{info["sha256"]}"',
            "",
        ]
        for f in chunk:
            idx = f["idx"]
            nm = f["name"]
            blen = len(f["body"])
            cout.append(f"/-- `${nm}` (func idx {idx}, {blen} bytes, {f['num_params']} params -> {f['num_results']} results). -/")
            cout.append(f"def spec_{idx} : Wasm.FuncSpec :=")
            cout.append(f"  {{ numParams := {f['num_params']}, numResults := {f['num_results']},")
            cout.append(f"    rawBytes := {format_bytes_lean(f['body'], 16)} }}")
            cout.append("")
        cout.append("end Generated.All")
        cout.append("")
        files[rel_path] = "\n".join(cout)

    out = [
        "import Wasm.Eval",
        *chunk_imports,
        "",
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        "  Thin re-export & lookup table for all decodable Wasm32 functions (`Generated.All`).",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        f"  Decodable functions: {len(dec_funcs)} / {info['total_defined_funcs']}"
        f" ({sum(len(f['body']) for f in dec_funcs)} / {info['code_sec_bytes']} code-section bytes)",
        f"  Split across {len(chunks)} chunk modules under `Generated.Bytes.*`.",
        "-/",
        "",
        "namespace Generated.All",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        f'def wasmSha256 : String := WASM_SHA256',
        f"def totalDefinedFuncs : Nat := {info['total_defined_funcs']}",
        f"def totalCodeSectionBytes : Nat := {info['code_sec_bytes']}",
        f"def decodableFuncCount : Nat := {len(dec_funcs)}",
        f"def decodableBodyBytes : Nat := {sum(len(f['body']) for f in dec_funcs)}",
        "",
    ]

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

    table_entries = info.get("table_entries", {})
    idx_to_name = info.get("idx_to_name", {})
    for (tidx, slot), fidx in sorted(table_entries.items()):
        if fidx in dec_by_idx:
            nm = idx_to_name.get(fidx, f"func_{fidx}")
            out.append(f"/-- Named alias for indirect-call table entry (table {tidx}, slot {slot}): `${nm}` (`spec_{fidx}`). -/")
            out.append(f"abbrev spec_{nm} : Wasm.FuncSpec := spec_{fidx}")
    if table_entries:
        out.append("")

    out.append("/-- Indirect-call table entries from the Wasm binary's element section (`Wasm.tableSlotKey tableIdx slot`). -/")
    out.append("def allKernelIndirectTable (key : Nat) : Option Wasm.FuncSpec :=")
    out.append("  match key with")
    for (tidx, slot), fidx in sorted(table_entries.items()):
        if fidx in dec_by_idx:
            key = 0x1000000 + tidx * 0x10000 + slot
            nm = idx_to_name.get(fidx, f"func_{fidx}")
            out.append(f"  | 0x{key:x} => some spec_{fidx} -- table {tidx}, slot {slot}: `${nm}`")
    out.append("  | _ => none")
    out.append("")

    out.append(f"/-- Complete `Wasm.ModuleEnv` containing all decodable functions and indirect-call table slots of `{wasm_path}`. -/")
    out.append("def allKernelEnv : Wasm.ModuleEnv := fun fidx =>")
    out.append("  if fidx < 0x1000000 then allKernelTable.getD fidx none")
    out.append("  else allKernelIndirectTable fidx")
    out.append("")

    out.append(f"/-- List of all decodable function indices in `{wasm_path}`. -/")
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

    files["AllKernelBytes.lean"] = "\n".join(out)
    return files


def generate_deep_kernel_bytes(info: dict, wasm_path: str) -> str:
    func_names = info["func_names"]
    global_names = info["global_names"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]

    out = [
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        "  Extracted raw Wasm32 bytecode for deep soundness proofs (`LevelOrder`, `ParAcyclicity`).",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        "-/",
        "",
        "namespace Generated.Deep",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        f'def wasmSha256 : String := WASM_SHA256',
        "",
        "namespace GlobalId",
    ]
    for g in DEEP_TARGET_GLOBALS:
        if g not in global_names:
            raise KeyError(f"Global ${g} not found in Wasm name section")
        out.append(f"  def {g} : Nat := {global_names[g]}")
    out.append("end GlobalId")
    out.append("")
    out.append("namespace FuncId")
    for name in DEEP_FUNC_IDS:
        if name not in func_names:
            raise KeyError(f"Function ${name} not found in Wasm name section")
        out.append(f"  def {name} : Nat := {func_names[name]}")
    out.append("end FuncId")
    out.append("")

    total_bytes = 0
    for name in DEEP_BODY_FUNCS:
        idx = func_names[name]
        body = bodies[idx - imp]
        total_bytes += len(body)
        out.append(f"/-- Exact raw Wasm32 bytecode of `${name}` (func idx {idx}, {len(body)} bytes). -/")
        out.append(f"def rawBody_{name} : List UInt8 := {format_bytes_lean(body, 12)}")
        out.append("")

    out.append(f"def deepVerifiedFuncCount : Nat := {len(DEEP_BODY_FUNCS)}")
    out.append(f"def deepVerifiedBodyBytes : Nat := {total_bytes}")
    out.append("")
    out.append("end Generated.Deep")
    out.append("")
    return "\n".join(out)


def generate_expr_subst_bytes(info: dict, wasm_path: str) -> str:
    func_names = info["func_names"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]

    out = [
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        "  Extracted raw Wasm32 bytecode for `Expr` arena accessors & substitution proofs",
        "  (`Proofs.ExprCore`, `Proofs.SubstSound`).",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        "-/",
        "",
        "namespace Generated.ExprSubst",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        f'def wasmSha256 : String := WASM_SHA256',
        "",
        "namespace FuncId",
    ]
    for name in EXPR_SUBST_FUNC_IDS:
        if name not in func_names:
            raise KeyError(f"Function ${name} not found in Wasm name section")
        out.append(f"  def {name} : Nat := {func_names[name]}")
    out.append("end FuncId")
    out.append("")

    for name in EXPR_SUBST_BODY_FUNCS:
        idx = func_names[name]
        body = bodies[idx - imp]
        out.append(f"/-- Exact raw Wasm32 bytecode of `${name}` (func idx {idx}, {len(body)} bytes). -/")
        out.append(f"def rawBody_{name} : List UInt8 := {format_bytes_lean(body, 12)}")
        out.append("")

    out.append("end Generated.ExprSubst")
    out.append("")
    return "\n".join(out)


VERTICAL_FUNC_IDS = [
    "set_error",
    "stat_inc",
    "bump_cache_epoch",
    "cache_epoch_for",
    "cache_epoch_valid",
    "lctx_push",
    "lctx_pop",
    "lctx_get_type",
    "lctx_get_val",
    "hash_mix",
    "rehash_level_ht",
    "level_intern",
    "level_mk_succ",
    "level_is_zero",
    "level_is_nonzero",
    "level_mk_max",
    "level_mk_imax",
    "level_is_geq",
    "level_is_equiv",
    "level_subst",
    "expr_get_has_lp",
    "expr_alloc_node",
    "expr_intern",
    "expr_mk_unary_cached",
    "expr_mk_bvar",
    "expr_mk_fvar",
    "expr_mk_sort",
    "expr_mk_lam",
    "expr_mk_forall",
    "expr_mk_mdata",
    "subst_next_epoch",
    "expr_instantiate1",
    "expr_abstract1",
    "expr_subst_levels",
    "r2_ctx_get",
    "r2_lctx_save",
    "r2_lctx_push",
    "r2_lctx_restore",
    "r2_ctx_for",
    "r2_expr_tag",
    "r2_expr_a",
    "r2_expr_b",
    "r2_expr_c",
    "r2_expr_d",
    "r2_expr_lbr",
    "r2_expr_flags",
    "r2_subst_bvar_leaf",
    "r2_inst_rev_closed_rec",
    "r2_inst_rev_closed",
    "r2_inst_eq_closed",
    "r2_abstract_range_rec",
    "r2_abstract_range",
    "r2_subst_levels",
    "whnf_eval",
    "whnf_core",
    "whnf",
    "r2_whnf_cache_store",
    "r2_def_eq_leaf",
    "r2_is_def_eq_binding",
    "r2_is_def_eq_core",
    "is_def_eq",
    "is_def_eq_types",
    "r2_is_def_eq_cached",
    "chk_expr_tag",
    "chk_expr_a",
    "chk_expr_b",
    "chk_expr_c",
    "chk_expr_d",
    "chk_expr_loose_bvar",
    "chk_expr_flags",
    "chk_decl_addr",
    "chk_name_hash",
    "chk_spb_push",
    "chk_decl_alloc",
    "chk_is_closed",
    "chk_lparams_unique",
    "chk_level_lparams_ok",
    "chk_expr_lparams_ok",
    "env_find",
    "env_insert",
    "ensure_sort",
    "chk_infer_cache_get",
    "chk_infer_cache_put",
    "chk_infer_cache_lookup",
    "chk_app_check_dom",
    "chk_infer_app",
    "chk_infer_sort",
    "chk_inst_if_loose",
    "chk_require_def_eq_types",
    "chk_count_lam_forall",
    "chk_lctx_cleanup",
    "chk_infer_binder",
    "chk_infer_lam",
    "chk_infer_forall",
    "chk_infer_let",
    "infer_type",
    "infer_type_only",
    "chk_check_type",
    "chk_verify_decl_pair",
    "chk_add_decl",
    "add_axiom",
    "add_def",
    "add_thm",
    "chk_name_in_list",
]


def generate_vertical_bytes(info: dict, wasm_path: str) -> str:
    func_names = info["func_names"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]

    out = [
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        "  Extracted raw Wasm32 bytecode for Vertical End-to-End Soundness Slice F1.",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        "-/",
        "",
        "namespace Generated.Vertical",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        "def wasmSha256 : String := WASM_SHA256",
        "",
        "namespace FuncId",
    ]
    for name in VERTICAL_FUNC_IDS:
        if name not in func_names:
            raise KeyError(f"Function ${name} not found in Wasm name section")
    # Export FuncId.<name> for EVERY named function in the Wasm binary (sorted by index)
    for name, idx in sorted(func_names.items(), key=lambda kv: (kv[1], kv[0])):
        out.append(f"  def {name} : Nat := {idx}")
    out.append("end FuncId")
    out.append("")

    for name in VERTICAL_FUNC_IDS:
        idx = func_names[name]
        body = bodies[idx - imp]
        out.append(f"/-- Exact raw Wasm32 bytecode of `${name}` (func idx {idx}, {len(body)} bytes). -/")
        out.append(f"def rawBody_{name} : List UInt8 := {format_bytes_lean(body, 16)}")
        out.append("")

    out.append("end Generated.Vertical")
    out.append("")
    return "\n".join(out)


def discover_generated_files(gen_dir: str) -> set:
    """Recursively find all `.lean` files under `gen_dir` as POSIX-relative paths."""
    found = set()
    if not os.path.isdir(gen_dir):
        return found
    for root, _, fnames in os.walk(gen_dir):
        for fn in fnames:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, fn), gen_dir).replace(os.sep, "/")
                found.add(rel)
    return found


# ---------------------------------------------------------------------------
# Auto-Decoded Wasm32 AST Generator (`verify/Generated/Decoded/*.lean`)
# ---------------------------------------------------------------------------

_SIMPLE_AST_MAP = {
    0x00: ".unreachable",
    0x01: ".nop",
    0x0F: ".ret",
    0x1A: ".drop",
    0x1B: ".select",
    0x45: ".i32Eqz",
    0x46: ".i32Eq",
    0x47: ".i32Ne",
    0x48: ".i32LtS",
    0x49: ".i32LtU",
    0x4A: ".i32GtS",
    0x4B: ".i32GtU",
    0x4C: ".i32LeS",
    0x4D: ".i32LeU",
    0x4E: ".i32GeS",
    0x4F: ".i32GeU",
    0x50: ".i64Eqz",
    0x51: ".i64Eq",
    0x52: ".i64Ne",
    0x53: ".i64LtS",
    0x54: ".i64LtU",
    0x55: ".i64GtS",
    0x56: ".i64GtU",
    0x57: ".i64LeS",
    0x58: ".i64LeU",
    0x59: ".i64GeS",
    0x5A: ".i64GeU",
    0x67: ".i32Clz",
    0x68: ".i32Ctz",
    0x6A: ".i32Add",
    0x6B: ".i32Sub",
    0x6C: ".i32Mul",
    0x6D: ".i32DivS",
    0x6E: ".i32DivU",
    0x6F: ".i32RemS",
    0x70: ".i32RemU",
    0x71: ".i32And",
    0x72: ".i32Or",
    0x73: ".i32Xor",
    0x74: ".i32Shl",
    0x75: ".i32ShrS",
    0x76: ".i32ShrU",
    0x77: ".i32Rotl",
    0x78: ".i32Rotr",
    0x7C: ".i64Add",
    0x7D: ".i64Sub",
    0x7E: ".i64Mul",
    0x7F: ".i64DivS",
    0x80: ".i64DivU",
    0x81: ".i64RemS",
    0x82: ".i64RemU",
    0x83: ".i64And",
    0x84: ".i64Or",
    0x85: ".i64Xor",
    0x86: ".i64Shl",
    0x87: ".i64ShrS",
    0x88: ".i64ShrU",
    0xA7: ".i32WrapI64",
    0xAC: ".i64ExtendI32S",
    0xAD: ".i64ExtendI32U",
}

_ULEB_AST_MAP = {
    0x0C: ".br",
    0x0D: ".brIf",
    0x20: ".localGet",
    0x21: ".localSet",
    0x22: ".localTee",
    0x23: ".globalGet",
    0x24: ".globalSet",
}

_MEM_AST_MAP = {
    0x28: ".i32Load",
    0x29: ".i64Load",
    0x2C: ".i32Load8S",
    0x2D: ".i32Load8U",
    0x2E: ".i32Load16S",
    0x2F: ".i32Load16U",
    0x36: ".i32Store",
    0x37: ".i64Store",
    0x3A: ".i32Store8",
    0x3B: ".i32Store16",
}

DECODED_GROUPS = {
    "InferLet": [
        "chk_infer_let",
        "chk_lctx_cleanup",
        "chk_inst_if_loose",
        "chk_require_def_eq_types",
        "chk_infer_sort",
        "ensure_sort",
        "r2_lctx_save",
        "r2_lctx_restore",
        "chk_infer_lam",
        "chk_infer_forall",
    ],
    "DefEqCache": [
        "r2_whnf_cache_store",
        "r2_is_def_eq_cached",
        "r2_is_def_eq_core",
        "is_def_eq",
        "is_def_eq_types",
    ],
}

TYPED_DECODED_GROUPS = {
    "TypedCore": [
        "nat_mk_u64",
        "nat_is_zero",
        "nat_ble",
        "nbe_vnat_from_u64",
        "nbe_vnat_succ",
        "nbe_vnat_pred",
        "chk_mk_rec_n_name",
        "wasi_fmt_u32",
    ],
}


def _decode_instrs_ast(bs: bytes, pos: int, idx_to_name: dict):
    instrs = []
    while True:
        if pos >= len(bs):
            return None
        op = bs[pos]
        pos += 1
        if op in (0x0B, 0x05):
            return instrs, op, pos
        if op in _SIMPLE_AST_MAP:
            instrs.append(("atom", _SIMPLE_AST_MAP[op]))
        elif op in (0x02, 0x03):
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F, 0x7E):
                return None
            bt = ".empty" if bs[pos] == 0x40 else (".i32" if bs[pos] == 0x7F else ".i64")
            pos += 1
            r = _decode_instrs_ast(bs, pos, idx_to_name)
            if r is None or r[1] != 0x0B:
                return None
            body, _, pos = r
            tag = ".block" if op == 0x02 else ".loop"
            instrs.append(("block", tag, bt, body))
        elif op == 0x04:
            if pos >= len(bs) or bs[pos] not in (0x40, 0x7F, 0x7E):
                return None
            bt = ".empty" if bs[pos] == 0x40 else (".i32" if bs[pos] == 0x7F else ".i64")
            pos += 1
            r = _decode_instrs_ast(bs, pos, idx_to_name)
            if r is None:
                return None
            tb, term, pos = r
            if term == 0x0B:
                eb = []
            elif term == 0x05:
                r2 = _decode_instrs_ast(bs, pos, idx_to_name)
                if r2 is None or r2[1] != 0x0B:
                    return None
                eb, _, pos = r2
            else:
                return None
            instrs.append(("ifElse", bt, tb, eb))
        elif op == 0x0E:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            cnt, pos = r
            lbls = []
            for _ in range(cnt):
                r = _decode_uleb(bs, pos)
                if r is None:
                    return None
                lbls.append(str(r[0]))
                pos = r[1]
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            dflt, pos = r
            instrs.append(("atom", f".brTable [{', '.join(lbls)}] {dflt}"))
        elif op == 0x10:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            fidx, pos = r
            cname = idx_to_name.get(fidx)
            if cname is None:
                raise KeyError(f"Unnamed callee func idx {fidx} in auto-decoded AST")
            instrs.append(("atom", f".call FuncId.{cname}"))
        elif op == 0x11:
            r1 = _decode_uleb(bs, pos)
            if r1 is None:
                return None
            r2 = _decode_uleb(bs, r1[1])
            if r2 is None:
                return None
            instrs.append(("atom", f".callIndirect {r1[0]} {r2[0]}"))
            pos = r2[1]
        elif op in _ULEB_AST_MAP:
            r = _decode_uleb(bs, pos)
            if r is None:
                return None
            instrs.append(("atom", f"{_ULEB_AST_MAP[op]} {r[0]}"))
            pos = r[1]
        elif op in _MEM_AST_MAP:
            r = _decode_memarg(bs, pos)
            if r is None:
                return None
            al, off, pos = r
            instrs.append(("atom", f"{_MEM_AST_MAP[op]} {al} {off}"))
        elif op == 0x41:
            r = _decode_sleb32(bs, pos)
            if r is None:
                return None
            v, pos = r
            v_str = f"0x{v:X}" if v >= 0x10000 else str(v)
            instrs.append(("atom", f".i32Const {v_str}"))
        elif op == 0x42:
            r = _decode_sleb64(bs, pos)
            if r is None:
                return None
            v, pos = r
            v_str = f"0x{v:X}" if v >= 0x10000 else str(v)
            instrs.append(("atom", f".i64Const {v_str}"))
        elif op == 0xFC:
            if pos + 3 <= len(bs) and bs[pos : pos + 3] == b"\x0a\x00\x00":
                instrs.append(("atom", ".memoryCopy"))
                pos += 3
            elif pos + 2 <= len(bs) and bs[pos : pos + 2] == b"\x0b\x00":
                instrs.append(("atom", ".memoryFill"))
                pos += 2
            else:
                return None
        else:
            return None


def decode_body_ast(bs: bytes, idx_to_name: dict):
    loc = _decode_locals(bs)
    if loc is None:
        return None
    num_locals, pos = loc
    r = _decode_instrs_ast(bs, pos, idx_to_name)
    if r is None or r[1] != 0x0B or r[2] != len(bs):
        return None
    return num_locals, r[0]


def decode_typed_body_ast(bs: bytes, idx_to_name: dict):
    loc = _decode_typed_locals(bs)
    if loc is None:
        return None
    local_types, pos = loc
    r = _decode_instrs_ast(bs, pos, idx_to_name)
    if r is None or r[1] != 0x0B or r[2] != len(bs):
        return None
    return local_types, r[0]


def _format_instr_inline(node) -> str:
    kind = node[0]
    if kind == "atom":
        return node[1]
    if kind == "block":
        _, tag, bt, body = node
        inner = ", ".join(_format_instr_inline(x) for x in body)
        return f"{tag} {bt} [{inner}]"
    if kind == "ifElse":
        _, bt, tb, eb = node
        ts = ", ".join(_format_instr_inline(x) for x in tb)
        es = ", ".join(_format_instr_inline(x) for x in eb)
        return f".ifElse {bt} [{ts}] [{es}]"
    raise ValueError(kind)


def _format_instr_list(nodes: list, indent: int = 2, max_w: int = 100) -> str:
    if not nodes:
        return "[]"
    inline = "[" + ", ".join(_format_instr_inline(n) for n in nodes) + "]"
    if indent + len(inline) <= max_w:
        return inline
    pad = " " * indent
    lines = []
    cur_atoms = []

    def flush_atoms(is_last: bool):
        nonlocal cur_atoms
        if not cur_atoms:
            return
        buf = pad
        for idx, a in enumerate(cur_atoms):
            sep = "" if (is_last and idx == len(cur_atoms) - 1) else ","
            piece = a + sep
            if buf == pad:
                buf += piece
            elif len(buf) + 1 + len(piece) <= max_w:
                buf += " " + piece
            else:
                lines.append(buf)
                buf = pad + piece
        if buf != pad:
            lines.append(buf)
        cur_atoms = []

    for idx, node in enumerate(nodes):
        is_last = idx == len(nodes) - 1
        inline_n = _format_instr_inline(node)
        if node[0] == "atom" or indent + len(inline_n) <= max_w:
            cur_atoms.append(inline_n)
        else:
            flush_atoms(False)
            comma = "" if is_last else ","
            if node[0] == "block":
                _, tag, bt, body = node
                sub = _format_instr_list(body, indent + 2, max_w)
                lines.append(f"{pad}{tag} {bt} {sub}{comma}")
            elif node[0] == "ifElse":
                _, bt, tb, eb = node
                ts = _format_instr_list(tb, indent + 2, max_w)
                es = _format_instr_list(eb, indent + 2, max_w)
                lines.append(f"{pad}.ifElse {bt} {ts} {es}{comma}")
    flush_atoms(True)
    close_pad = " " * max(0, indent - 2)
    return "[\n" + "\n".join(lines) + f"\n{close_pad}]"


def generate_decoded_modules(info: dict, wasm_path: str) -> dict:
    func_names = info["func_names"]
    idx_to_name = info["idx_to_name"]
    bodies = info["bodies"]
    imp = info["imp_funcs"]
    files = {}
    group_imports = []

    for grp, fnames in DECODED_GROUPS.items():
        rel_path = f"Decoded/{grp}.lean"
        group_imports.append(f"import Generated.Decoded.{grp}")
        out = [
            "import Wasm.Decode",
            "import Generated.VerticalBytes",
            "",
            "/-!",
            "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
            f"  Auto-decoded Wasm32 ASTs (`Generated.Decoded.{grp}`), using symbolic `FuncId.*` callees.",
            f"  Source binary: `{wasm_path}`",
            f"  SHA-256: `{info['sha256']}`",
            "-/",
            "",
            "namespace Generated.Decoded",
            "",
            "open Wasm Generated.Vertical",
            "",
            f'private def WASM_SHA256 : String := "{info["sha256"]}"',
            "",
        ]
        for name in fnames:
            if name not in func_names:
                raise KeyError(f"Function ${name} not found in Wasm name section")
            idx = func_names[name]
            body_bytes = bodies[idx - imp]
            ast = decode_body_ast(body_bytes, idx_to_name)
            if ast is None:
                raise ValueError(f"Function ${name} (idx {idx}) failed auto-decode")
            num_locals, instrs = ast
            out.append(f"/-- Auto-decoded Wasm32 AST of `${name}` (func idx {idx}, {len(body_bytes)} bytes). -/")
            out.append(f"def body_{name} : Wasm.FuncBody :=")
            out.append(f"  {{ numLocals := {num_locals},")
            out.append(f"    instrs := {_format_instr_list(instrs, 6, 100)} }}")
            out.append("")
            if len(body_bytes) <= 500:
                if len(body_bytes) > 80:
                    out.append("set_option maxRecDepth 16384 in")
                out.append(f"/-- Exact kernel-verified decode theorem for `${name}` (func idx {idx}). -/")
                out.append(f"theorem decode_{name} :")
                out.append(f"    Wasm.Decode.decodeBody rawBody_{name} = some body_{name} := rfl")
                out.append("")
        out.append("end Generated.Decoded")
        out.append("")
        files[rel_path] = "\n".join(out)

    for grp, fnames in TYPED_DECODED_GROUPS.items():
        rel_path = f"Decoded/{grp}.lean"
        group_imports.append(f"import Generated.Decoded.{grp}")
        out = [
            "import Wasm.TypedDecode",
            "import Generated.AllKernelBytes",
            "import Generated.VerticalBytes",
            "",
            "/-!",
            "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
            f"  Auto-decoded typed Wasm32 ASTs (`Generated.Decoded.{grp}`), verified by `Wasm.TypedDecode.decodeTypedBody`.",
            f"  Source binary: `{wasm_path}`",
            f"  SHA-256: `{info['sha256']}`",
            "-/",
            "",
            "namespace Generated.Decoded",
            "",
            "open Wasm Generated.All Generated.Vertical",
            "",
            f'private def WASM_SHA256 : String := "{info["sha256"]}"',
            "",
        ]
        for name in fnames:
            if name not in func_names:
                raise KeyError(f"Function ${name} not found in Wasm name section")
            idx = func_names[name]
            body_bytes = bodies[idx - imp]
            ast = decode_typed_body_ast(body_bytes, idx_to_name)
            if ast is None:
                raise ValueError(f"Function ${name} (idx {idx}) failed typed auto-decode")
            local_types, instrs = ast
            lt_str = "[" + ", ".join(local_types) + "]"
            out.append(f"/-- Auto-decoded typed Wasm32 AST of `${name}` (func idx {idx}, {len(body_bytes)} bytes). -/")
            out.append(f"def tbody_{name} : Wasm.TFuncBody :=")
            out.append(f"  {{ localTypes := {lt_str},")
            out.append(f"    instrs := {_format_instr_list(instrs, 6, 100)} }}")
            out.append("")
            if len(body_bytes) <= 250:
                if len(body_bytes) > 60:
                    out.append("set_option maxRecDepth 16384 in")
                out.append(f"/-- Exact kernel-verified typed decode theorem for `${name}` (func idx {idx}). -/")
                out.append(f"theorem decode_typed_{name}_isSome :")
                out.append(f"    (Wasm.TypedDecode.decodeTypedBody spec_{idx}.rawBytes).isSome = true := rfl")
                out.append("")
        out.append("end Generated.Decoded")
        out.append("")
        files[rel_path] = "\n".join(out)

    hub = [
        *group_imports,
        "",
        "/-!",
        "  AUTO-GENERATED by `verify/extract_all.py` — DO NOT EDIT BY HAND.",
        "  Hub module re-exporting all auto-decoded Wasm32 kernel ASTs (`Generated.Decoded.*`).",
        f"  Source binary: `{wasm_path}`",
        f"  SHA-256: `{info['sha256']}`",
        "-/",
        "",
        "namespace Generated.Decoded",
        "",
        f'def WASM_SHA256 : String := "{info["sha256"]}"',
        "def wasmSha256 : String := WASM_SHA256",
        "",
        "end Generated.Decoded",
        "",
    ]
    files["Decoded.lean"] = "\n".join(hub)
    return files


def generate_all(info: dict, wasm_path: str) -> dict:
    out = {
        "KernelBytes.lean": generate_kernel_bytes(info, wasm_path),
        "DeepKernelBytes.lean": generate_deep_kernel_bytes(info, wasm_path),
        "ExprSubstBytes.lean": generate_expr_subst_bytes(info, wasm_path),
        "VerticalBytes.lean": generate_vertical_bytes(info, wasm_path),
    }
    out.update(generate_all_kernel_bytes_split(info, wasm_path))
    out.update(generate_decoded_modules(info, wasm_path))
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Check all verify/Generated/*.lean match the binary")
    parser.add_argument("--stats", action="store_true", help="Print extraction statistics")
    parser.add_argument("--wasm", default=WASM_PATH)
    parser.add_argument("--gen-dir", default=GEN_DIR)
    args = parser.parse_args()

    info = parse_wasm(args.wasm)
    generated = generate_all(info, args.wasm)
    expected_files = set(generated.keys())

    if args.stats:
        dec = [f for f in info["funcs"] if f["decodable"]]
        dec_bytes = sum(len(f["body"]) for f in dec)
        print(f"Wasm binary : {args.wasm} ({info['size']} bytes, SHA-256: {info['sha256']})")
        print(f"Decodable   : {len(dec)} / {info['total_defined_funcs']} functions ({100.0 * len(dec) / info['total_defined_funcs']:.2f}%)")
        print(f"Bytecode    : {dec_bytes} / {info['code_sec_bytes']} code-section bytes ({100.0 * dec_bytes / info['code_sec_bytes']:.2f}%)")
        return

    if args.check:
        ok = True
        if os.path.isdir(args.gen_dir):
            existing_files = discover_generated_files(args.gen_dir)
            stale = existing_files - expected_files
            if stale:
                print(f"ERROR: stale generated files in {args.gen_dir}: {sorted(stale)}", file=sys.stderr)
                ok = False
        for fname, content in sorted(generated.items()):
            fpath = os.path.join(args.gen_dir, fname)
            if not os.path.exists(fpath):
                print(f"ERROR: {fpath} does not exist.", file=sys.stderr)
                ok = False
                continue
            with open(fpath, "r") as f:
                existing = f.read()
            if existing != content:
                print(f"ERROR: {fpath} is out of date with {args.wasm} (SHA-256 {info['sha256']})!", file=sys.stderr)
                ok = False
        if not ok:
            print("Re-run `python3 verify/extract_all.py` and re-verify all Lean proofs.", file=sys.stderr)
            sys.exit(1)
        print(f"OK: all {len(generated)} generated modules match {args.wasm} (SHA-256: {info['sha256']})")
        return

    os.makedirs(args.gen_dir, exist_ok=True)
    # Remove any stale .lean files in verify/Generated/ (including subdirectories)
    for rel in sorted(discover_generated_files(args.gen_dir) - expected_files):
        stale_path = os.path.join(args.gen_dir, rel)
        os.remove(stale_path)
        print(f"Removed stale file {stale_path}")

    for fname, content in sorted(generated.items()):
        fpath = os.path.join(args.gen_dir, fname)
        os.makedirs(os.path.dirname(fpath), exist_ok=True)
        with open(fpath, "w") as f:
            f.write(content)

    dec = [f for f in info["funcs"] if f["decodable"]]
    print(f"Generated {len(generated)} modules in {args.gen_dir} from {args.wasm}")
    print(f"  WASM_SHA256 : {info['sha256']}")
    print(f"  Decodable   : {len(dec)} / {info['total_defined_funcs']} functions ({sum(len(f['body']) for f in dec)} bytes)")


if __name__ == "__main__":
    main()
