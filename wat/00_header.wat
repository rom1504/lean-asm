  ;; ===========================================================================
  ;; 00_header.wat — Shared Linear Memory, Globals, Bump Allocators & Canaries
  ;; ===========================================================================

  ;; 64 MiB = 1024 pages of 64 KiB
  (memory (export "memory") 1024 2048)

  ;; Arena pointers & counters
  (global $g_str_ptr      (mut i32) (i32.const 0x00010000))
  (global $g_name_cnt     (mut i32) (i32.const 1))          ;; 0 = Name.anonymous
  (global $g_level_cnt    (mut i32) (i32.const 1))          ;; 0 = Level.zero
  (global $g_expr_cnt     (mut i32) (i32.const 1))          ;; 0 = NULL; valid >= 1
  (global $g_aux_ptr      (mut i32) (i32.const 0x01E00000))
  (global $g_decl_cnt     (mut i32) (i32.const 1))          ;; 0 = NULL; valid >= 1
  (global $g_lctx_sp      (mut i32) (i32.const 0))          ;; fvar_id = 1..g_lctx_sp
  (global $g_lctx_gen     (mut i32) (i32.const 1))          ;; monotonic gen bumped on lctx_push
  (global $g_sp_a         (mut i32) (i32.const 0x02A00000)) ;; Work Stack A
  (global $g_sp_b         (mut i32) (i32.const 0x02C00000)) ;; Work Stack B
  (global $g_cache_epoch  (mut i32) (i32.const 1))
  (global $g_quot_init    (mut i32) (i32.const 0))          ;; 1 once add_quot called
  (global $g_initialized  (mut i32) (i32.const 0))          ;; 0 on fresh zeroed memory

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
  ;; +0x1C: defeq_calls, +0x20: defeq_hits, +0x24: infer_calls, +0x28: infer_hits
  ;; ---------------------------------------------------------------------------
  (func $stat_inc (param $off i32)
    (i32.store (local.get $off) (i32.add (i32.load (local.get $off)) (i32.const 1)))
  )

  ;; ---------------------------------------------------------------------------
  ;; Canary words (0xDEADBEEF placed at region_base - 4)
  ;; ---------------------------------------------------------------------------
  (func $write_canaries
    (i32.store (i32.const 0x0000FFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x001FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x003FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x005FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x007FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x009FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x019FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x01DFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x01FFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x021FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x023FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x027FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x029FFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x02BFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x02DFFFFC) (i32.const 0xDEADBEEF))
    (i32.store (i32.const 0x02FFFFFC) (i32.const 0xDEADBEEF))
  )

  (func $check_canaries (result i32)
    (if (i32.ne (i32.load (i32.const 0x0000FFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x001FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x003FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x005FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x007FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x009FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x019FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x01DFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x01FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x021FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x023FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x027FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x029FFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x02BFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x02DFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.const 0x02FFFFFC)) (i32.const 0xDEADBEEF)) (then (return (i32.const 0))))
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Kernel initialization / reset
  ;; ---------------------------------------------------------------------------
  (func $kernel_init
    ;; Clear error & stats (0x0000..0x0040)
    (memory.fill (i32.const 0) (i32.const 0) (i32.const 64))

    ;; Reset globals
    (global.set $g_str_ptr     (i32.const 0x00010000))
    (global.set $g_name_cnt    (i32.const 1))
    (global.set $g_level_cnt   (i32.const 1))
    (global.set $g_expr_cnt    (i32.const 1))
    (global.set $g_aux_ptr     (i32.const 0x01E00000))
    (global.set $g_decl_cnt    (i32.const 1))
    (global.set $g_lctx_sp     (i32.const 0))
    (global.set $g_lctx_gen    (i32.const 1))
    (global.set $g_sp_a        (i32.const 0x02A00000))
    (global.set $g_sp_b        (i32.const 0x02C00000))
    (global.set $g_cache_epoch (i32.const 1))
    (global.set $g_quot_init   (i32.const 0))

    ;; Only zero hash tables & caches on re-init (fresh Wasm memory is already 0)
    (if (global.get $g_initialized)
      (then
        (memory.fill (i32.const 0x00400000) (i32.const 0) (i32.const 0x001FFFFC))
        (memory.fill (i32.const 0x00800000) (i32.const 0) (i32.const 0x001FFFFC))
        (memory.fill (i32.const 0x01A00000) (i32.const 0) (i32.const 0x003FFFFC))
        (memory.fill (i32.const 0x02200000) (i32.const 0) (i32.const 0x001FFFFC))
        (memory.fill (i32.const 0x02400000) (i32.const 0) (i32.const 0x003FFFFC))
      )
    )
    (global.set $g_initialized (i32.const 1))

    ;; Initialize Name.anonymous at NameId=0 (0x00200000)
    (i32.store (i32.const 0x00200000) (i32.const 0)) ;; tag = Anon
    (i32.store (i32.const 0x00200004) (i32.const 0))
    (i32.store (i32.const 0x00200008) (i32.const 0))
    (i32.store (i32.const 0x0020000C) (i32.const 0x811C9DC5))

    ;; Initialize Level.zero at LevelId=0 (0x00600000)
    (i32.store (i32.const 0x00600000) (i32.const 0)) ;; tag = Zero
    (i32.store (i32.const 0x00600004) (i32.const 0))
    (i32.store (i32.const 0x00600008) (i32.const 0))
    (i32.store (i32.const 0x0060000C) (i32.const 0x9E3779B9))

    (call $write_canaries)
  )

  ;; ---------------------------------------------------------------------------
  ;; Bump allocators & Cache epoch
  ;; ---------------------------------------------------------------------------
  (func $bump_cache_epoch
    (global.set $g_cache_epoch (i32.add (global.get $g_cache_epoch) (i32.const 1)))
  )

  ;; Allocates count_u32 * 4 bytes in Aux List Arena, returns byte offset (0 on OOM)
  (func $aux_alloc (param $count_u32 i32) (result i32)
    (local $ptr i32)
    (local $next i32)
    (local.set $ptr (global.get $g_aux_ptr))
    (local.set $next (i32.add (local.get $ptr) (i32.shl (local.get $count_u32) (i32.const 2))))
    (if (i32.gt_u (local.get $next) (i32.const 0x01FFFFF0))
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
    (if (i32.gt_u (local.get $next) (i32.const 0x001FFFF0))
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
  ;; Local Context (lctx) stack at 0x02800000 (16 bytes/entry, fvar_id >= 1)
  ;; ---------------------------------------------------------------------------
  (func $lctx_push (param $name i32) (param $ty i32) (param $val i32) (param $binfo i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (i32.add (global.get $g_lctx_sp) (i32.const 1)))
    (if (i32.ge_u (local.get $id) (i32.const 131070))
      (then
        (call $set_error (i32.const 13) (local.get $id) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (global.set $g_lctx_sp (local.get $id))
    (global.set $g_lctx_gen (i32.add (global.get $g_lctx_gen) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x02800000) (i32.shl (local.get $id) (i32.const 4))))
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
    (i32.load (i32.add (i32.const 0x02800000) (i32.shl (local.get $fvar_id) (i32.const 4))))
  )

  (func $lctx_get_val (param $fvar_id i32) (result i32)
    (i32.load (i32.add (i32.const 0x02800004) (i32.shl (local.get $fvar_id) (i32.const 4))))
  )
