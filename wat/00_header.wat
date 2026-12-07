  ;; ===========================================================================
  ;; 00_header.wat — Shared Linear Memory (1,088 MiB Mathlib-Scale), Globals,
  ;;                 Bump Allocators & Canaries
  ;; ===========================================================================

  ;; 2,048 MiB = 32,768 pages of 64 KiB (demand-paged virtual memory on Linux)
  ;;   0x06800000..0x327FFFF0 : Expr Arena Seg 0 (704 MiB, 23,068,655 Exprs, id < 0x015FFFF0)
  ;;   0x44000000..0x47FFFFFC : Expr HT          (64 MiB, 16,777,216 slots, mask <= 0xFFFFFF)
  ;;   0x48000000..0x48FFFFF0 : Name Arena Seg 1 (16 MiB,  1,048,560 Names, id in [0x04600000, 0x046FFFF0))
  ;;   0x49000000..0x53FFFFF0 : Expr Arena Seg 1 (176 MiB, 5,767,152 Exprs, id in [0x02140000, 0x026BFFF0))
  ;;   0x5C000000..0x61FFFFF0 : Aux List Arena   (96 MiB)
  ;;   0x62000000..0x627FFFF0 : expr_has_lp bits (8 MiB, 67,108,864 bits)
  ;;   0x62800000..0x7FFFFFF0 : Expr Arena Seg 2 (472 MiB, 15,466,480 Exprs, id in [0x02E00000, 0x03CBFFF0))
  ;;   Total live capacity: 44,302,287 Exprs (1,352 MiB), 3,145,710 Names (48 MiB)
  (memory (export "memory") 32768 32768)

  ;; Arena pointers & counters
  (global $g_str_ptr      (mut i32) (i32.const 0x00010000))
  (global $g_name_cnt     (mut i32) (i32.const 1))          ;; 0 = Name.anonymous
  (global $g_level_cnt    (mut i32) (i32.const 1))          ;; 0 = Level.zero
  (global $g_expr_cnt     (mut i32) (i32.const 1))          ;; 0 = NULL; valid >= 1
  (global $g_aux_ptr      (mut i32) (i32.const 0x5C000000))
  (global $g_decl_cnt     (mut i32) (i32.const 1))          ;; 0 = NULL; valid >= 1
  (global $g_lctx_sp      (mut i32) (i32.const 0))          ;; fvar_id = 1..g_lctx_sp
  (global $g_lctx_gen     (mut i32) (i32.const 1))          ;; monotonic gen bumped on lctx_push
  (global $g_lctx_reclaim_gen (mut i32) (i32.const 1))      ;; g_lctx_gen at last reclaim/init
  (global $g_sp_a         (mut i32) (i32.const 0x3A000000)) ;; Work Stack A
  (global $g_sp_b         (mut i32) (i32.const 0x3B000000)) ;; Work Stack B
  (global $g_cache_epoch  (mut i32) (i32.const 1))
  (global $g_trans_epoch  (mut i32) (i32.const 1))
  (global $g_decl_mark    (mut i32) (i32.const 0x7FFFFFFF))
  (global $g_lsubst_epoch (mut i32) (i32.const 1))
  (global $g_quot_init    (mut i32) (i32.const 0))          ;; 1 once add_quot called
  (global $g_initialized  (mut i32) (i32.const 0))          ;; 0 on fresh zeroed memory

  ;; Dynamic hash table masks (start small to avoid zero-page faults, double on >50% load)
  (global $g_name_ht_mask  (mut i32) (i32.const 0xFFFF))    ;; 65,536 slots = 256 KiB (up to 0x3FFFFF)
  (global $g_level_ht_mask (mut i32) (i32.const 0xFFFF))    ;; 65,536 slots = 256 KiB (up to 0x1FFFFF)
  (global $g_expr_ht_mask  (mut i32) (i32.const 0x3FFFF))   ;; 262,144 slots = 1 MiB (up to 0xFFFFFF = 64 MiB)
  (global $g_env_ht_mask   (mut i32) (i32.const 0xFFFF))    ;; 65,536 slots = 256 KiB (up to 0x1FFFFF)

  ;; ---------------------------------------------------------------------------
  ;; Error helpers (stored at 0x0000..0x000B)
  ;; ---------------------------------------------------------------------------
  (func $set_error (param $code i32) (param $a i32) (param $b i32)
    ;; Only record the first error if none is currently set (or overwrite if code==0)
    (if (i32.or (i32.eqz (i32.load (i32.const 0))) (i32.eqz (local.get $code)))
      (then
        (i32.store (i32.const 0) (local.get $code))
        (i32.store (i32.const 4) (local.get $a))
        (i32.store (i32.const 8) (local.get $b))
      )
    )
  )

  (func $get_error (result i32)
    (i32.load (i32.const 0))
  )

  (func $clear_error
    (i32.store (i32.const 0) (i32.const 0))
    (i32.store (i32.const 4) (i32.const 0))
    (i32.store (i32.const 8) (i32.const 0))
  )

  ;; ---------------------------------------------------------------------------
  ;; Stats counters at 0x0010..0x003F
  ;; +0x10: hash_hits, +0x14: hash_misses, +0x18: whnf_steps,
  ;; +0x1C: defeq_calls, +0x20: defeq_hits, +0x24: infer_calls, +0x28: infer_hits,
  ;; +0x3C: unknown_const_seen flag
  ;; ---------------------------------------------------------------------------
  (func $stat_inc (param $off i32)
    (i32.store (local.get $off) (i32.add (i32.load (local.get $off)) (i32.const 1)))
  )

  ;; ---------------------------------------------------------------------------
  ;; Canary words (0xDEADBEEF placed at region_base - 4)
  ;; ---------------------------------------------------------------------------
  (func $write_canaries
    (i32.store (i32.const 0x0000FFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x01FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x03FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x04FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x05FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x067FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x327FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x347FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x34FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x38FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x39FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x3AFFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x3BFFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x41FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x53FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x5BFFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x61FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x627FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x7FFFFFFC) (i32.const 0xDEADBEEF))
  )

  (func $check_canaries (result i32)
    (if (i32.ne (i32.load (i32.const 0x0000FFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x01FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x03FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x04FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x05FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x067FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x327FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x347FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x34FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x38FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x39FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x3AFFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x3BFFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x41FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x53FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x5BFFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x61FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x627FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x7FFFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Kernel initialization / reset
  ;; ---------------------------------------------------------------------------
  (func $kernel_init
    (local $sz i32)
    ;; Clear error & stats (0x0000..0x0040)
    (memory.fill (i32.const 0) (i32.const 0) (i32.const 64))

    ;; Reset globals
    (global.set $g_str_ptr     (i32.const 0x00010000))
    (global.set $g_name_cnt    (i32.const 1))
    (global.set $g_level_cnt   (i32.const 1))
    (global.set $g_expr_cnt    (i32.const 1))
    (global.set $g_aux_ptr     (i32.const 0x5C000000))
    (global.set $g_decl_cnt    (i32.const 1))
    (global.set $g_lctx_sp     (i32.const 0))
    (global.set $g_lctx_gen    (i32.const 1))
    (global.set $g_lctx_reclaim_gen (i32.const 1))
    (i32.store (i32.const 0x39C00000) (i32.const 0))
    (global.set $g_sp_a        (i32.const 0x3A000000))
    (global.set $g_sp_b        (i32.const 0x3B000000))
    (global.set $g_cache_epoch (i32.const 1))
    (global.set $g_trans_epoch (i32.const 1))
    (global.set $g_decl_mark   (i32.const 0x7FFFFFFF))
    (global.set $g_lsubst_epoch (i32.const 1))
    (global.set $g_quot_init   (i32.const 0))

    ;; Only zero hash tables & caches on re-init (fresh Wasm memory is already 0)
    ;; Zero only up to (mask + 1) * 4 bytes (strictly below canary) for dynamic HTs.
    (if (global.get $g_initialized)
      (then
        (local.set $sz (i32.shl (i32.add (global.get $g_name_ht_mask) (i32.const 1)) (i32.const 2)))
        (if (i32.gt_u (local.get $sz) (i32.const 0x00FFFFFC)) (then (local.set $sz (i32.const 0x00FFFFFC))))
        (memory.fill (i32.const 0x04000000) (i32.const 0) (local.get $sz))

        (local.set $sz (i32.shl (i32.add (global.get $g_level_ht_mask) (i32.const 1)) (i32.const 2)))
        (if (i32.gt_u (local.get $sz) (i32.const 0x007FFFFC)) (then (local.set $sz (i32.const 0x007FFFFC))))
        (memory.fill (i32.const 0x06000000) (i32.const 0) (local.get $sz))

        (local.set $sz (i32.shl (i32.add (global.get $g_expr_ht_mask) (i32.const 1)) (i32.const 2)))
        (if (i32.gt_u (local.get $sz) (i32.const 0x04000000)) (then (local.set $sz (i32.const 0x04000000))))
        (memory.fill (i32.const 0x44000000) (i32.const 0) (local.get $sz))

        (local.set $sz (i32.shl (i32.add (global.get $g_env_ht_mask) (i32.const 1)) (i32.const 2)))
        (if (i32.gt_u (local.get $sz) (i32.const 0x007FFFFC)) (then (local.set $sz (i32.const 0x007FFFFC))))
        (memory.fill (i32.const 0x34800000) (i32.const 0) (local.get $sz))

        (memory.fill (i32.const 0x35000000) (i32.const 0) (i32.const 0x03FFFFFC))
        (memory.fill (i32.const 0x62000000) (i32.const 0) (i32.const 0x007FFFFC))
      )
    )
    ;; Reset dynamic hash table masks to initial sizes
    (global.set $g_name_ht_mask  (i32.const 0xFFFF))
    (global.set $g_level_ht_mask (i32.const 0xFFFF))
    (global.set $g_expr_ht_mask  (i32.const 0x3FFFF))
    (global.set $g_env_ht_mask   (i32.const 0xFFFF))
    (global.set $g_initialized (i32.const 1))

    ;; Initialize Name.anonymous at NameId=0 (0x02000000)
    (i32.store (i32.const 0x02000000) (i32.const 0)) ;; tag = Anon
    (i32.store (i32.const 0x02000004) (i32.const 0))
    (i32.store (i32.const 0x02000008) (i32.const 0))
    (i32.store (i32.const 0x0200000C) (i32.const 0x811C9DC5))

    ;; Initialize Level.zero at LevelId=0 (0x05000000)
    (i32.store (i32.const 0x05000000) (i32.const 0)) ;; tag = Zero
    (i32.store (i32.const 0x05000004) (i32.const 0))
    (i32.store (i32.const 0x05000008) (i32.const 0))
    (i32.store (i32.const 0x0500000C) (i32.const 0x9E3779B9))

    (call $write_canaries)
  )

  ;; ---------------------------------------------------------------------------
  ;; Bump allocators & Cache epoch
  ;; ---------------------------------------------------------------------------
  (func $bump_cache_epoch
    (global.set $g_cache_epoch (i32.add (global.get $g_cache_epoch) (i32.const 1)))
    (global.set $g_trans_epoch (i32.add (global.get $g_trans_epoch) (i32.const 1)))
  )

  ;; Two-epoch cache helpers:
  ;; Persistent entries (both ExprIds < $g_decl_mark) use (g_cache_epoch << 1) [even].
  ;; Transient entries (either ExprId >= $g_decl_mark) use (g_trans_epoch << 1) | 1 [odd].
  (func $cache_epoch_for (param $a i32) (param $b i32) (result i32)
    (local $mark i32)
    (local.set $mark (global.get $g_decl_mark))
    (if (i32.and (i32.lt_u (local.get $a) (local.get $mark))
                 (i32.lt_u (local.get $b) (local.get $mark)))
      (then (return (i32.shl (global.get $g_cache_epoch) (i32.const 1))))
    )
    (i32.or (i32.shl (global.get $g_trans_epoch) (i32.const 1)) (i32.const 1))
  )

  (func $cache_epoch_valid (param $ep i32) (result i32)
    (i32.or
      (i32.eq (local.get $ep) (i32.shl (global.get $g_cache_epoch) (i32.const 1)))
      (i32.eq (local.get $ep) (i32.or (i32.shl (global.get $g_trans_epoch) (i32.const 1)) (i32.const 1))))
  )

  ;; Allocates count_u32 * 4 bytes in Aux List Arena, returns byte offset (0 on OOM)
  (func $aux_alloc (param $count_u32 i32) (result i32)
    (local $ptr i32)
    (local $next i32)
    (local.set $ptr (global.get $g_aux_ptr))
    (local.set $next (i32.add (local.get $ptr) (i32.shl (local.get $count_u32) (i32.const 2))))
    (if (i32.gt_u (local.get $next) (i32.const 0x61FFFFF0))
      (then
        (call $set_error (i32.const 1) (local.get $ptr) (local.get $count_u32))
        (return (i32.const 0))
      )
    )
    (global.set $g_aux_ptr (local.get $next))
    (local.get $ptr)
  )

  ;; Copies UTF-8 string from src_ptr[0..len] into String Arena as [u32 len][bytes] (4B aligned)
  (func $str_intern (param $src_ptr i32) (param $len i32) (result i32)
    (local $ptr i32)
    (local $aligned i32)
    (local $next i32)
    (local.set $ptr (global.get $g_str_ptr))
    (local.set $aligned (i32.and (i32.add (local.get $len) (i32.const 3)) (i32.const -4)))
    (local.set $next (i32.add (i32.add (local.get $ptr) (i32.const 4)) (local.get $aligned)))
    (if (i32.gt_u (local.get $next) (i32.const 0x01FFFFF0))
      (then
        (call $set_error (i32.const 1) (local.get $ptr) (local.get $len))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $ptr) (local.get $len))
    (memory.copy (i32.add (local.get $ptr) (i32.const 4)) (local.get $src_ptr) (local.get $len))
    (global.set $g_str_ptr (local.get $next))
    (local.get $ptr)
  )

  ;; ---------------------------------------------------------------------------
  ;; Local Context (lctx) stack at 0x39000000 (16 bytes/entry, fvar_id >= 1)
  ;; Per-depth generation table at 0x39C00000 (4 bytes/entry, up to 786,430)
  ;; ---------------------------------------------------------------------------
  (func $lctx_push (param $name i32) (param $ty i32) (param $val i32) (param $binfo i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local $gen i32)
    (local $old_gen i32)
    (local $par_gen i32)
    (local.set $id (i32.add (global.get $g_lctx_sp) (i32.const 1)))
    (if (i32.ge_u (local.get $id) (i32.const 786430))
      (then
        (call $set_error (i32.const 13) (local.get $id) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (global.set $g_lctx_sp (local.get $id))
    (local.set $addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $id) (i32.const 4))))
    ;; Reuse lctx_gen[id] if (ty, val) is identical and lctx[1..id-1] & reclaim epoch are unchanged!
    (local.set $old_gen (i32.load offset=0x39C00000 (i32.shl (local.get $id) (i32.const 2))))
    (local.set $par_gen (i32.load offset=0x39C00000 (i32.shl (i32.sub (local.get $id) (i32.const 1)) (i32.const 2))))
    (if (i32.and
          (i32.and (i32.gt_u (local.get $old_gen) (global.get $g_lctx_reclaim_gen))
                   (i32.gt_u (local.get $old_gen) (local.get $par_gen)))
          (i32.and (i32.eq (i32.load (local.get $addr)) (local.get $ty))
                   (i32.eq (i32.load offset=4 (local.get $addr)) (local.get $val))))
      (then
        (i32.store offset=8 (local.get $addr) (local.get $name))
        (i32.store offset=12 (local.get $addr) (local.get $binfo))
        (return (local.get $id))
      )
    )
    (local.set $gen (i32.add (global.get $g_lctx_gen) (i32.const 1)))
    (global.set $g_lctx_gen (local.get $gen))
    (i32.store offset=0x39C00000 (i32.shl (local.get $id) (i32.const 2)) (local.get $gen))
    (i32.store (local.get $addr) (local.get $ty))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $val))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $binfo))
    (local.get $id)
  )

  (func $lctx_pop
    (if (i32.gt_u (global.get $g_lctx_sp) (i32.const 0))
      (then
        (global.set $g_lctx_sp (i32.sub (global.get $g_lctx_sp) (i32.const 1)))
      )
    )
  )

  (func $lctx_get_type (param $fvar_id i32) (result i32)
    (i32.load (i32.add (i32.const 0x39000000) (i32.shl (local.get $fvar_id) (i32.const 4))))
  )

  (func $lctx_get_val (param $fvar_id i32) (result i32)
    (i32.load (i32.add (i32.const 0x39000004) (i32.shl (local.get $fvar_id) (i32.const 4))))
  )
