  ;; ===========================================================================
  ;; 03_checker.wat — Type Checker, Environment, Quotients & Inductives (Track 3)
  ;; ===========================================================================

  ;; ---------------------------------------------------------------------------
  ;; Private low-level memory helpers (prefixed $chk_ to avoid cross-track clash)
  ;; ---------------------------------------------------------------------------
  (func $chk_expr_addr (param $e i32) (result i32)
    (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5)))
  )

  (func $chk_expr_tag (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_a (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800004) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_b (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800008) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_c (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x0680000C) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_d (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800010) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_loose_bvar (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800018) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_expr_flags (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x0680001C) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $chk_decl_addr (param $d i32) (result i32)
    (i32.add (i32.const 0x32800000) (i32.shl (local.get $d) (i32.const 6)))
  )

  (func $chk_name_hash (param $n i32) (result i32)
    (local $h i32)
    (local.set $h (i32.load (i32.add (i32.const 0x0200000C) (i32.shl (local.get $n) (i32.const 4)))))
    (i32.mul (i32.xor (local.get $h) (local.get $n)) (i32.const 0x9E3779B1))
  )

  ;; Zero-leak wrapper around $expr_subst_levels: reclaims $g_aux_ptr if no new Expr was allocated.
  (func $chk_subst_levels (param $e i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
    (local $saved_expr i32)
    (local $saved_aux i32)
    (local $res i32)
    (local.set $saved_expr (global.get $g_expr_cnt))
    (local.set $saved_aux (global.get $g_aux_ptr))
    (local.set $res (call $expr_subst_levels (local.get $e) (local.get $p_off) (local.get $a_off) (local.get $len)))
    (if (i32.eq (global.get $g_expr_cnt) (local.get $saved_expr))
      (then (global.set $g_aux_ptr (local.get $saved_aux)))
    )
    (local.get $res)
  )

  ;; Scoped local-context cache key (shared state at 0x2C=ctx_id, 0x30=ctx_sp, 0x34=ctx_epoch)
  (func $chk_ctx_get (result i32)
    (if (i32.eqz (global.get $g_lctx_sp)) (then (return (i32.const 0))))
    (if (i32.and
          (i32.eq (i32.load (i32.const 0x30)) (global.get $g_lctx_sp))
          (i32.eq (i32.load (i32.const 0x34)) (global.get $g_cache_epoch)))
      (then (return (i32.load (i32.const 0x2C))))
    )
    (global.get $g_lctx_gen)
  )

  (func $chk_lctx_save (result i32)
    (call $chk_ctx_get)
  )

  (func $chk_lctx_push (param $name i32) (param $ty i32) (param $val i32) (param $binfo i32) (result i32)
    (local $id i32)
    (local.set $id (call $lctx_push (local.get $name) (local.get $ty) (local.get $val) (local.get $binfo)))
    (if (local.get $id)
      (then
        (i32.store (i32.const 0x2C) (global.get $g_lctx_gen))
        (i32.store (i32.const 0x30) (global.get $g_lctx_sp))
        (i32.store (i32.const 0x34) (global.get $g_cache_epoch))
      )
    )
    (local.get $id)
  )

  (func $chk_lctx_restore (param $saved_id i32)
    (i32.store (i32.const 0x2C) (local.get $saved_id))
    (i32.store (i32.const 0x30) (global.get $g_lctx_sp))
    (i32.store (i32.const 0x34) (global.get $g_cache_epoch))
  )

  ;; Work Stack B push/pop helpers (0x3B000000..0x3BFFFFF0)
  (func $chk_spb_push (param $v i32) (result i32)
    (local $sp i32)
    (local.set $sp (global.get $g_sp_b))
    (if (i32.ge_u (local.get $sp) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $sp) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $sp) (local.get $v))
    (global.set $g_sp_b (i32.add (local.get $sp) (i32.const 4)))
    (i32.const 1)
  )

  ;; Allocate a zeroed 64-byte Decl node in Decl Arena (max 524286 to stay below canary 0x347FFFFC)
  (func $chk_decl_alloc (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_decl_cnt))
    (if (i32.eq (local.get $id) (i32.const 1))
      (then (global.set $g_chk_env_mask (i32.const 0xFFFF)))
    )
    (if (i32.ge_u (local.get $id) (i32.const 524287))
      (then
        (call $set_error (i32.const 1) (local.get $id) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (global.set $g_decl_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (memory.fill (local.get $addr) (i32.const 0) (i32.const 64))
    (local.get $id)
  )

  ;; Check closedness: loose_bvar_range == 0 and has_fvar == 0
  (func $chk_is_closed (param $e i32) (result i32)
    (if (i32.eqz (local.get $e))
      (then
        (call $set_error (i32.const 12) (i32.const 0) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (call $chk_expr_loose_bvar (local.get $e))
      (then
        (call $set_error (i32.const 7) (local.get $e) (call $chk_expr_loose_bvar (local.get $e)))
        (return (i32.const 0))
      )
    )
    (if (i32.and (call $chk_expr_flags (local.get $e)) (i32.const 1))
      (then
        (call $set_error (i32.const 7) (local.get $e) (i32.const 1))
        (return (i32.const 0))
      )
    )
    (i32.const 1)
  )

  ;; Check that lparams[0..lparams_len-1] contains no duplicate NameIds
  (func $chk_lparams_unique (param $lparams_off i32) (param $lparams_len i32) (result i32)
    (local $i i32)
    (local $j i32)
    (local $ni i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $outer
        (br_if $done (i32.ge_u (local.get $i) (local.get $lparams_len)))
        (local.set $ni (i32.load (i32.add (local.get $lparams_off) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $j (i32.add (local.get $i) (i32.const 1)))
        (block $inner_done
          (loop $inner
            (br_if $inner_done (i32.ge_u (local.get $j) (local.get $lparams_len)))
            (if (i32.eq (local.get $ni) (i32.load (i32.add (local.get $lparams_off) (i32.shl (local.get $j) (i32.const 2)))))
              (then
                (call $set_error (i32.const 6) (local.get $ni) (local.get $j))
                (return (i32.const 0))
              )
            )
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $inner)
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $outer)
      )
    )
    (i32.const 1)
  )

  ;; Check that every Level.param(name) in $lvl is declared in lparams[0..lparams_len-1]
  (func $chk_level_lparams_ok (param $lvl i32) (param $lparams_off i32) (param $lparams_len i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local $name i32)
    (if (i32.eqz (local.get $lvl)) (then (return (i32.const 1))))
    (local.set $addr (i32.add (i32.const 0x05000000) (i32.shl (local.get $lvl) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    ;; Succ
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (return (call $chk_level_lparams_ok (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $lparams_off) (local.get $lparams_len)))
      )
    )
    ;; Max / IMax
    (if (i32.or (i32.eq (local.get $tag) (i32.const 2)) (i32.eq (local.get $tag) (i32.const 3)))
      (then
        (if (i32.eqz (call $chk_level_lparams_ok (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $lparams_off) (local.get $lparams_len)))
          (then (return (i32.const 0)))
        )
        (return (call $chk_level_lparams_ok (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $lparams_off) (local.get $lparams_len)))
      )
    )
    ;; Param
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $name (i32.load (i32.add (local.get $addr) (i32.const 4))))
        (if (call $chk_name_in_list (local.get $name) (local.get $lparams_off) (local.get $lparams_len))
          (then (return (i32.const 1)))
        )
        (call $set_error (i32.const 6) (local.get $name) (local.get $lvl))
        (return (i32.const 0))
      )
    )
    (i32.const 1)
  )

  ;; Epoch counter for self-contained DAG memoization in $chk_expr_lparams_ok
  ;; Uses Subst Cache region 0x38000000 (65,536 entries, 16B each) with sentinel offset 0xFFFFFFFF
  (global $g_chk_lp_epoch (mut i32) (i32.const 1))

  ;; Iterative DAG-memoized check that every Level.param in $root is in lparams[0..lparams_len-1]
  (func $chk_expr_lparams_ok (param $root i32) (param $lparams_off i32) (param $lparams_len i32) (result i32)
    (local $sp_base i32)
    (local $epoch i32)
    (local $e i32)
    (local $caddr i32)
    (local $tag i32)
    (local $lvls_off i32)
    (local $lvls_len i32)
    (local $i i32)
    (if (i32.eqz (local.get $root)) (then (return (i32.const 1))))
    (if (i32.eqz (call $expr_get_has_lp (local.get $root))) (then (return (i32.const 1))))
    (local.set $sp_base (global.get $g_sp_b))
    (local.set $epoch (i32.add (global.get $g_chk_lp_epoch) (i32.const 1)))
    (if (i32.eqz (local.get $epoch)) (then (local.set $epoch (i32.const 1))))
    (global.set $g_chk_lp_epoch (local.get $epoch))
    (if (i32.eqz (call $chk_spb_push (local.get $root)))
      (then (return (i32.const 0)))
    )
    (block $fail
      (block $done
        (loop $lp
          (br_if $done (i32.le_u (global.get $g_sp_b) (local.get $sp_base)))
          (global.set $g_sp_b (i32.sub (global.get $g_sp_b) (i32.const 4)))
          (local.set $e (i32.load (global.get $g_sp_b)))
          (br_if $lp (i32.eqz (local.get $e)))
          (br_if $lp (i32.eqz (call $expr_get_has_lp (local.get $e))))
          ;; Self-contained DAG memoization lookup/insert in 0x38000000
          (local.set $caddr
            (i32.add
              (i32.const 0x38000000)
              (i32.shl
                (i32.and
                  (i32.xor (local.get $e) (i32.shr_u (local.get $e) (i32.const 16)))
                  (i32.const 0xFFFF))
                (i32.const 4))))
          (if (i32.and
                (i32.eq (i32.load (i32.add (local.get $caddr) (i32.const 12))) (local.get $epoch))
                (i32.and
                  (i32.eq (i32.load (local.get $caddr)) (local.get $e))
                  (i32.eq (i32.load (i32.add (local.get $caddr) (i32.const 4))) (i32.const 0xFFFFFFFF))))
            (then (br $lp))
          )
          (i32.store (local.get $caddr) (local.get $e))
          (i32.store (i32.add (local.get $caddr) (i32.const 4)) (i32.const 0xFFFFFFFF))
          (i32.store (i32.add (local.get $caddr) (i32.const 8)) (i32.const 1))
          (i32.store (i32.add (local.get $caddr) (i32.const 12)) (local.get $epoch))
          (local.set $tag (call $chk_expr_tag (local.get $e)))
          ;; Sort (tag 2)
          (if (i32.eq (local.get $tag) (i32.const 2))
            (then
              (if (i32.eqz (call $chk_level_lparams_ok (call $chk_expr_a (local.get $e)) (local.get $lparams_off) (local.get $lparams_len)))
                (then (br $fail))
              )
              (br $lp)
            )
          )
          ;; Const (tag 3)
          (if (i32.eq (local.get $tag) (i32.const 3))
            (then
              (local.set $lvls_off (call $chk_expr_b (local.get $e)))
              (local.set $lvls_len (call $chk_expr_c (local.get $e)))
              (local.set $i (i32.const 0))
              (block $cl_done
                (loop $cl_lp
                  (br_if $cl_done (i32.ge_u (local.get $i) (local.get $lvls_len)))
                  (if (i32.eqz
                        (call $chk_level_lparams_ok
                          (i32.load (i32.add (local.get $lvls_off) (i32.shl (local.get $i) (i32.const 2))))
                          (local.get $lparams_off)
                          (local.get $lparams_len)))
                    (then (br $fail))
                  )
                  (local.set $i (i32.add (local.get $i) (i32.const 1)))
                  (br $cl_lp)
                )
              )
              (br $lp)
            )
          )
          ;; App (tag 4): a = fn, b = arg
          (if (i32.eq (local.get $tag) (i32.const 4))
            (then
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_b (local.get $e)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_a (local.get $e)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; Lam (tag 5) / ForallE (tag 6): b = dom, c = body
          (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
            (then
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_c (local.get $e)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_b (local.get $e)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; LetE (tag 7): b = ty, c = val, d = body
          (if (i32.eq (local.get $tag) (i32.const 7))
            (then
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_d (local.get $e)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_c (local.get $e)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_b (local.get $e)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; Proj (tag 10): c = struct_expr
          (if (i32.eq (local.get $tag) (i32.const 10))
            (then
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_c (local.get $e)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; MData (tag 11): a = inner
          (if (i32.eq (local.get $tag) (i32.const 11))
            (then
              (if (i32.eqz (call $chk_spb_push (call $chk_expr_a (local.get $e)))) (then (br $fail)))
              (br $lp)
            )
          )
          (br $lp)
        )
      )
      (global.set $g_sp_b (local.get $sp_base))
      (return (i32.const 1))
    )
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )

  ;; Construct short ASCII NameId using Work Stack B as temp buffer (len <= 8)
  (func $chk_mk_name_u32x2 (param $parent i32) (param $w0 i32) (param $w1 i32) (param $len i32) (result i32)
    (local $buf i32)
    (local $str_off i32)
    (local.set $buf (global.get $g_sp_b))
    (if (i32.ge_u (local.get $buf) (i32.const 0x3BFFFFE0))
      (then
        (call $set_error (i32.const 13) (local.get $buf) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $buf) (local.get $w0))
    (i32.store (i32.add (local.get $buf) (i32.const 4)) (local.get $w1))
    (local.set $str_off (call $str_intern (local.get $buf) (local.get $len)))
    (if (i32.eqz (local.get $str_off)) (then (return (i32.const 0))))
    (call $name_mk_str (local.get $parent) (local.get $str_off))
  )

  ;; ---------------------------------------------------------------------------
  ;; Dynamic Environment Hash Table (0x34800000, starts at 65,536 slots = 256 KiB,
  ;; doubles + rehashes at 50% load up to 1,048,576 slots = 4 MiB, mask 0xFFFFF).
  ;; Upper half 0x34C00000..0x34FFFFF0 serves as rehash scratch (strictly < canary 0x34FFFFFC).
  ;; Empty = 0, valid DeclId >= 1.
  ;; ---------------------------------------------------------------------------
  (global $g_chk_env_mask (mut i32) (i32.const 0xFFFF))

  (func $chk_env_slot (param $name i32) (result i32)
    (i32.and (call $chk_name_hash (local.get $name)) (global.get $g_chk_env_mask))
  )

  (func $chk_env_next (param $slot i32) (result i32)
    (i32.and (i32.add (local.get $slot) (i32.const 1)) (global.get $g_chk_env_mask))
  )

  (func $chk_env_dist (param $from i32) (param $to i32) (result i32)
    (i32.and (i32.sub (local.get $to) (local.get $from)) (global.get $g_chk_env_mask))
  )

  (func $chk_env_grow
    (local $old_mask i32)
    (local $old_cap i32)
    (local $old_bytes i32)
    (local $new_mask i32)
    (local $i i32)
    (local $d i32)
    (local $dname i32)
    (local $slot i32)
    (local $slot_addr i32)

    (local.set $old_mask (global.get $g_chk_env_mask))
    (if (i32.ge_u (local.get $old_mask) (i32.const 0xFFFFF))
      (then (return))
    )
    (local.set $old_cap (i32.add (local.get $old_mask) (i32.const 1)))
    (local.set $old_bytes (i32.shl (local.get $old_cap) (i32.const 2)))
    (local.set $new_mask (i32.or (i32.shl (local.get $old_mask) (i32.const 1)) (i32.const 1)))

    ;; Copy existing table to scratch at 0x34C00000 and zero new table [0..2*old_cap)
    (memory.copy (i32.const 0x34C00000) (i32.const 0x34800000) (local.get $old_bytes))
    (memory.fill (i32.const 0x34800000) (i32.const 0) (i32.shl (local.get $old_bytes) (i32.const 1)))
    (global.set $g_chk_env_mask (local.get $new_mask))

    ;; Re-insert all live entries from scratch
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $old_cap)))
        (local.set $d (i32.load (i32.add (i32.const 0x34C00000) (i32.shl (local.get $i) (i32.const 2)))))
        (if (local.get $d)
          (then
            (local.set $dname (i32.load (i32.add (call $chk_decl_addr (local.get $d)) (i32.const 4))))
            (local.set $slot (i32.and (call $chk_name_hash (local.get $dname)) (local.get $new_mask)))
            (block $placed
              (loop $probe
                (local.set $slot_addr (i32.add (i32.const 0x34800000) (i32.shl (local.get $slot) (i32.const 2))))
                (if (i32.eqz (i32.load (local.get $slot_addr)))
                  (then
                    (i32.store (local.get $slot_addr) (local.get $d))
                    (br $placed)
                  )
                )
                (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $new_mask)))
                (br $probe)
              )
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
  )

  (func $env_find (param $name i32) (result i32)
    (local $mask i32)
    (local $slot i32)
    (local $probes i32)
    (local $decl_id i32)
    (local $dname i32)
    (if (i32.le_u (global.get $g_decl_cnt) (i32.const 1))
      (then
        (global.set $g_chk_env_mask (i32.const 0xFFFF))
        (return (i32.const 0))
      )
    )
    (local.set $mask (global.get $g_chk_env_mask))
    (local.set $slot (i32.and (call $chk_name_hash (local.get $name)) (local.get $mask)))
    (local.set $probes (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.gt_u (local.get $probes) (local.get $mask)))
        (local.set $decl_id (i32.load (i32.add (i32.const 0x34800000) (i32.shl (local.get $slot) (i32.const 2)))))
        (if (i32.eqz (local.get $decl_id))
          (then (return (i32.const 0)))
        )
        (local.set $dname (i32.load (i32.add (call $chk_decl_addr (local.get $decl_id)) (i32.const 4))))
        (if (i32.eq (local.get $dname) (local.get $name))
          (then (return (local.get $decl_id)))
        )
        (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $mask)))
        (local.set $probes (i32.add (local.get $probes) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 0)
  )

  (func $env_insert (param $decl_id i32) (result i32)
    (local $name i32)
    (local $mask i32)
    (local $slot i32)
    (local $probes i32)
    (local $cur i32)
    (local $cur_name i32)
    (local $slot_addr i32)
    (if (i32.le_u (global.get $g_decl_cnt) (i32.const 1))
      (then (global.set $g_chk_env_mask (i32.const 0xFFFF)))
    )
    (if (i32.and
          (i32.lt_u (global.get $g_chk_env_mask) (i32.const 0xFFFFF))
          (i32.gt_u (global.get $g_decl_cnt) (i32.shr_u (global.get $g_chk_env_mask) (i32.const 1))))
      (then (call $chk_env_grow))
    )
    (local.set $mask (global.get $g_chk_env_mask))
    (local.set $name (i32.load (i32.add (call $chk_decl_addr (local.get $decl_id)) (i32.const 4))))
    (local.set $slot (i32.and (call $chk_name_hash (local.get $name)) (local.get $mask)))
    (local.set $probes (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.gt_u (local.get $probes) (local.get $mask)))
        (local.set $slot_addr (i32.add (i32.const 0x34800000) (i32.shl (local.get $slot) (i32.const 2))))
        (local.set $cur (i32.load (local.get $slot_addr)))
        (if (i32.eqz (local.get $cur))
          (then
            (i32.store (local.get $slot_addr) (local.get $decl_id))
            (return (i32.const 1))
          )
        )
        (local.set $cur_name (i32.load (i32.add (call $chk_decl_addr (local.get $cur)) (i32.const 4))))
        (if (i32.eq (local.get $cur_name) (local.get $name))
          (then
            (call $set_error (i32.const 8) (local.get $name) (local.get $decl_id))
            (return (i32.const 0))
          )
        )
        (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $mask)))
        (local.set $probes (i32.add (local.get $probes) (i32.const 1)))
        (br $lp)
      )
    )
    (call $set_error (i32.const 1) (local.get $name) (local.get $decl_id))
    (i32.const 0)
  )

  ;; Backward-shift deletion from Env Hash Table (used for rollback on failed inductive)
  (func $chk_env_remove (param $name i32)
    (local $mask i32)
    (local $i i32)
    (local $j i32)
    (local $k i32)
    (local $d i32)
    (local $dname i32)
    (local $probes i32)
    (local.set $mask (global.get $g_chk_env_mask))
    (local.set $i (i32.and (call $chk_name_hash (local.get $name)) (local.get $mask)))
    (local.set $probes (i32.const 0))
    ;; Locate slot $i
    (block $found
      (loop $find_lp
        (if (i32.gt_u (local.get $probes) (local.get $mask)) (then (return)))
        (local.set $d (i32.load (i32.add (i32.const 0x34800000) (i32.shl (local.get $i) (i32.const 2)))))
        (if (i32.eqz (local.get $d)) (then (return)))
        (local.set $dname (i32.load (i32.add (call $chk_decl_addr (local.get $d)) (i32.const 4))))
        (br_if $found (i32.eq (local.get $dname) (local.get $name)))
        (local.set $i (i32.and (i32.add (local.get $i) (i32.const 1)) (local.get $mask)))
        (local.set $probes (i32.add (local.get $probes) (i32.const 1)))
        (br $find_lp)
      )
    )
    ;; Clear slot $i and backward-shift subsequent colliding entries
    (i32.store (i32.add (i32.const 0x34800000) (i32.shl (local.get $i) (i32.const 2))) (i32.const 0))
    (local.set $j (i32.and (i32.add (local.get $i) (i32.const 1)) (local.get $mask)))
    (block $shift_done
      (loop $shift_lp
        (local.set $d (i32.load (i32.add (i32.const 0x34800000) (i32.shl (local.get $j) (i32.const 2)))))
        (br_if $shift_done (i32.eqz (local.get $d)))
        (local.set $dname (i32.load (i32.add (call $chk_decl_addr (local.get $d)) (i32.const 4))))
        (local.set $k (i32.and (call $chk_name_hash (local.get $dname)) (local.get $mask)))
        (if (i32.ge_u
              (i32.and (i32.sub (local.get $j) (local.get $k)) (local.get $mask))
              (i32.and (i32.sub (local.get $j) (local.get $i)) (local.get $mask)))
          (then
            (i32.store (i32.add (i32.const 0x34800000) (i32.shl (local.get $i) (i32.const 2))) (local.get $d))
            (i32.store (i32.add (i32.const 0x34800000) (i32.shl (local.get $j) (i32.const 2))) (i32.const 0))
            (local.set $i (local.get $j))
          )
        )
        (local.set $j (i32.and (i32.add (local.get $j) (i32.const 1)) (local.get $mask)))
        (br $shift_lp)
      )
    )
  )

  ;; ---------------------------------------------------------------------------
  ;; $ensure_sort(e: i32) -> i32 (LevelId >= 0, or -1 on error)
  ;; ---------------------------------------------------------------------------
  (func $ensure_sort (param $e i32) (result i32)
    (local $w i32)
    (if (i32.eqz (local.get $e))
      (then
        (call $set_error (i32.const 5) (local.get $e) (i32.const 0))
        (return (i32.const -1))
      )
    )
    (local.set $w (call $whnf (local.get $e)))
    (if (i32.eqz (local.get $w))
      (then
        (call $set_error (i32.const 5) (local.get $e) (i32.const 0))
        (return (i32.const -1))
      )
    )
    (if (i32.eq (call $chk_expr_tag (local.get $w)) (i32.const 2))
      (then (return (call $chk_expr_a (local.get $w))))
    )
    (call $set_error (i32.const 5) (local.get $e) (local.get $w))
    (i32.const -1)
  )

  ;; Helper: check if type expression $ty lives in Prop (i.e. infer_type($ty) == Sort(0))
  (func $chk_is_prop_type (param $ty i32) (result i32)
    (local $tt i32)
    (local $lvl i32)
    (local.set $tt (call $infer_type (local.get $ty)))
    (if (i32.eqz (local.get $tt)) (then (return (i32.const 0))))
    (local.set $lvl (call $ensure_sort (local.get $tt)))
    (if (i32.lt_s (local.get $lvl) (i32.const 0)) (then (return (i32.const 0))))
    (call $level_is_zero (local.get $lvl))
  )

  ;; Helper: unwind App spine of $e onto Work Stack B in left-to-right arg order.
  ;; Returns head ExprId. Caller saves $base = $g_sp_b before call; count = ($g_sp_b - $base) >> 2.
  (func $chk_unwind_app (param $e i32) (result i32)
    (local $cur i32)
    (local $base i32)
    (local $lo i32)
    (local $hi i32)
    (local $tmp i32)
    (local.set $base (global.get $g_sp_b))
    (local.set $cur (local.get $e))
    (block $done
      (loop $lp
        (br_if $done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 4)))
        (if (i32.eqz (call $chk_spb_push (call $chk_expr_b (local.get $cur))))
          (then (return (i32.const 0)))
        )
        (local.set $cur (call $chk_expr_a (local.get $cur)))
        (br $lp)
      )
    )
    ;; Reverse pushed args in place so args[0] is leftmost arg
    (local.set $lo (local.get $base))
    (local.set $hi (i32.sub (global.get $g_sp_b) (i32.const 4)))
    (block $rev_done
      (loop $rev_lp
        (br_if $rev_done (i32.ge_u (local.get $lo) (local.get $hi)))
        (local.set $tmp (i32.load (local.get $lo)))
        (i32.store (local.get $lo) (i32.load (local.get $hi)))
        (i32.store (local.get $hi) (local.get $tmp))
        (local.set $lo (i32.add (local.get $lo) (i32.const 4)))
        (local.set $hi (i32.sub (local.get $hi) (i32.const 4)))
        (br $rev_lp)
      )
    )
    (local.get $cur)
  )

  ;; ---------------------------------------------------------------------------
  ;; Projection type inference helper ($chk_infer_proj)
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_proj (param $e i32) (result i32)
    (local $sname i32)
    (local $field_idx i32)
    (local $s_expr i32)
    (local $s_ty i32)
    (local $s_ty_w i32)
    (local $sp_save i32)
    (local $head i32)
    (local $n_args i32)
    (local $ind_decl i32)
    (local $ind_addr i32)
    (local $num_params i32)
    (local $num_ctors i32)
    (local $ctors_off i32)
    (local $ctor_name i32)
    (local $ctor_decl i32)
    (local $ctor_addr i32)
    (local $num_fields i32)
    (local $lvls_off i32)
    (local $lvls_len i32)
    (local $r i32)
    (local $i i32)
    (local $s_is_prop i32)
    (local $dom i32)
    (local $body i32)
    (local $proj_i i32)

    (local.set $sname (call $chk_expr_a (local.get $e)))
    (local.set $field_idx (call $chk_expr_b (local.get $e)))
    (local.set $s_expr (call $chk_expr_c (local.get $e)))

    (local.set $s_ty (call $infer_type (local.get $s_expr)))
    (if (i32.eqz (local.get $s_ty)) (then (return (i32.const 0))))
    (local.set $s_ty_w (call $whnf (local.get $s_ty)))
    (if (i32.eqz (local.get $s_ty_w)) (then (return (i32.const 0))))

    (local.set $sp_save (global.get $g_sp_b))
    (local.set $head (call $chk_unwind_app (local.get $s_ty_w)))
    (if (i32.eqz (local.get $head))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (return (i32.const 0))
      )
    )
    (local.set $n_args (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_save)) (i32.const 2)))

    ;; Head must be Const(sname, lvls)
    (if (i32.or
          (i32.ne (call $chk_expr_tag (local.get $head)) (i32.const 3))
          (i32.ne (call $chk_expr_a (local.get $head)) (local.get $sname)))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 10) (local.get $e) (local.get $s_ty_w))
        (return (i32.const 0))
      )
    )

    ;; Lookup inductive declaration
    (local.set $ind_decl (call $env_find (local.get $sname)))
    (if (i32.eqz (local.get $ind_decl))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 10) (local.get $e) (local.get $sname))
        (return (i32.const 0))
      )
    )
    (local.set $ind_addr (call $chk_decl_addr (local.get $ind_decl)))
    ;; Must be Induct (kind == 6) with num_ctors == 1
    (local.set $num_params (i32.load (i32.add (local.get $ind_addr) (i32.const 24))))
    (local.set $num_ctors (i32.load (i32.add (local.get $ind_addr) (i32.const 32))))
    (local.set $ctors_off (i32.load (i32.add (local.get $ind_addr) (i32.const 36))))
    (if (i32.or
          (i32.ne (i32.load (local.get $ind_addr)) (i32.const 6))
          (i32.ne (local.get $num_ctors) (i32.const 1)))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 10) (local.get $e) (local.get $num_ctors))
        (return (i32.const 0))
      )
    )

    ;; Lookup single constructor declaration
    (local.set $ctor_name (i32.load (local.get $ctors_off)))
    (local.set $ctor_decl (call $env_find (local.get $ctor_name)))
    (if (i32.eqz (local.get $ctor_decl))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 10) (local.get $e) (local.get $ctor_name))
        (return (i32.const 0))
      )
    )
    (local.set $ctor_addr (call $chk_decl_addr (local.get $ctor_decl)))
    (local.set $num_fields (i32.load (i32.add (local.get $ctor_addr) (i32.const 32))))
    (if (i32.or
          (i32.ge_u (local.get $field_idx) (local.get $num_fields))
          (i32.lt_u (local.get $n_args) (local.get $num_params)))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 10) (local.get $e) (local.get $field_idx))
        (return (i32.const 0))
      )
    )

    ;; Instantiate constructor type with inductive's universe levels
    (local.set $lvls_off (call $chk_expr_b (local.get $head)))
    (local.set $lvls_len (call $chk_expr_c (local.get $head)))
    (if (i32.ne (local.get $lvls_len) (i32.load (i32.add (local.get $ctor_addr) (i32.const 12))))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (call $set_error (i32.const 6) (local.get $sname) (local.get $lvls_len))
        (return (i32.const 0))
      )
    )
    (if (local.get $lvls_len)
      (then
        (local.set $r
          (call $chk_subst_levels
            (i32.load (i32.add (local.get $ctor_addr) (i32.const 16)))
            (i32.load (i32.add (local.get $ctor_addr) (i32.const 8)))
            (local.get $lvls_off)
            (local.get $lvls_len)))
      )
      (else
        (local.set $r (i32.load (i32.add (local.get $ctor_addr) (i32.const 16))))
      )
    )

    ;; Instantiate num_params binders in batch (avoids num_params calls to $expr_instantiate1 / $expr_traverse)
    (local.set $i (i32.const 0))
    (local.set $dom (i32.const 0)) ;; $dom tracks batch start index j
    (block $p_done
      (loop $p_lp
        (br_if $p_done (i32.ge_u (local.get $i) (local.get $num_params)))
        (if (i32.ne (call $chk_expr_tag (local.get $r)) (i32.const 6))
          (then
            (if (i32.gt_u (local.get $i) (local.get $dom))
              (then
                (local.set $r
                  (call $r2_inst_rev_closed
                    (local.get $r)
                    (i32.add (local.get $sp_save) (i32.shl (local.get $dom) (i32.const 2)))
                    (i32.sub (local.get $i) (local.get $dom))
                    (i32.const 0)))
                (local.set $dom (local.get $i))
              )
            )
            (local.set $r (call $whnf (local.get $r)))
            (if (i32.ne (call $chk_expr_tag (local.get $r)) (i32.const 6))
              (then
                (global.set $g_sp_b (local.get $sp_save))
                (call $set_error (i32.const 10) (local.get $e) (local.get $r))
                (return (i32.const 0))
              )
            )
          )
        )
        (local.set $r (call $chk_expr_c (local.get $r)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $p_lp)
      )
    )
    (if (i32.gt_u (local.get $num_params) (local.get $dom))
      (then
        (local.set $r
          (call $r2_inst_rev_closed
            (local.get $r)
            (i32.add (local.get $sp_save) (i32.shl (local.get $dom) (i32.const 2)))
            (i32.sub (local.get $num_params) (local.get $dom))
            (i32.const 0)))
      )
    )
    ;; Done with args on Work Stack B
    (global.set $g_sp_b (local.get $sp_save))

    ;; Check if structure type lives in Prop (for proof-irrelevance soundness)
    (local.set $s_is_prop (call $chk_is_prop_type (local.get $s_ty_w)))

    ;; Walk fields 0 .. field_idx
    (local.set $i (i32.const 0))
    (block $f_done
      (loop $f_lp
        (local.set $r (call $whnf (local.get $r)))
        (if (i32.ne (call $chk_expr_tag (local.get $r)) (i32.const 6))
          (then
            (call $set_error (i32.const 10) (local.get $e) (local.get $r))
            (return (i32.const 0))
          )
        )
        (local.set $dom (call $chk_expr_b (local.get $r)))
        (local.set $body (call $chk_expr_c (local.get $r)))
        (if (i32.eq (local.get $i) (local.get $field_idx))
          (then
            ;; Soundness: cannot project a non-Prop field out of a Prop inductive
            (if (local.get $s_is_prop)
              (then
                (if (i32.eqz (call $chk_is_prop_type (local.get $dom)))
                  (then
                    (call $set_error (i32.const 10) (local.get $e) (local.get $dom))
                    (return (i32.const 0))
                  )
                )
              )
            )
            (return (local.get $dom))
          )
        )
        ;; Dependent earlier field in a Prop inductive must also be Prop if referenced
        (if (i32.and (local.get $s_is_prop) (i32.ne (call $chk_expr_loose_bvar (local.get $body)) (i32.const 0)))
          (then
            (if (i32.eqz (call $chk_is_prop_type (local.get $dom)))
              (then
                (call $set_error (i32.const 10) (local.get $e) (local.get $dom))
                (return (i32.const 0))
              )
            )
          )
        )
        (if (call $chk_expr_loose_bvar (local.get $body))
          (then
            (local.set $proj_i (call $expr_mk_proj (local.get $sname) (local.get $i) (local.get $s_expr)))
            (if (i32.eqz (call $chk_expr_loose_bvar (local.get $proj_i)))
              (then
                (i32.store (global.get $g_sp_b) (local.get $proj_i))
                (local.set $r (call $r2_inst_rev_closed (local.get $body) (global.get $g_sp_b) (i32.const 1) (i32.const 0)))
              )
              (else
                (local.set $r (call $expr_instantiate1 (local.get $body) (local.get $proj_i)))
              )
            )
          )
          (else
            (local.set $r (local.get $body))
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $f_lp)
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Iterative App type inference ($chk_infer_app) using Work Stack B ($g_sp_b)
  ;; Frame (12 bytes): [+0: expr, +4: state (1=wait_fn, 2=wait_arg), +8: t1]
  ;; ---------------------------------------------------------------------------
  ;; ---------------------------------------------------------------------------
  ;; Fully iterative spine-based App type inference ($chk_infer_app)
  ;; Uses Work Stack B for BOTH left App spines (with lazy batch $expr_instantiate_rev)
  ;; AND nested right-hand App arguments (zero Wasm call-stack recursion for deep Apps).
  ;; ---------------------------------------------------------------------------
  ;; Direct-Mapped InferType Cache at 0x36000000 (131,072 entries x 16B = 2 MiB)
  ;; Entry: [e, lctx_key, res | (infer_only << 31), epoch] (two-epoch: persistent even, transient odd)
  ;; Bit 31 of offset=8: 0 = full-checked (valid for both modes), 1 = infer_only (valid only when g_chk_infer_only != 0)
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_cache_get (param $e i32) (param $lctx_key i32) (result i32)
    (local $h i32)
    (local $caddr i32)
    (local $val i32)
    (local.set $h
      (i32.xor
        (i32.mul (local.get $e) (i32.const 0x9E3779B1))
        (i32.mul (local.get $lctx_key) (i32.const 0x85EBCA6B))))
    (local.set $caddr
      (i32.add (i32.const 0x36000000)
        (i32.shl (i32.and (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16))) (i32.const 0x1FFFF)) (i32.const 4))))
    (if (i32.eq (i32.load (local.get $caddr)) (local.get $e))
      (then
        (if (i32.and
              (i32.eq (i32.load offset=4 (local.get $caddr)) (local.get $lctx_key))
              (call $cache_epoch_valid (i32.load offset=12 (local.get $caddr))))
          (then
            (local.set $val (i32.load offset=8 (local.get $caddr)))
            (if (i32.or (i32.ge_s (local.get $val) (i32.const 0)) (global.get $g_chk_infer_only))
              (then (return (i32.and (local.get $val) (i32.const 0x7FFFFFFF))))
            )
          )
        )
      )
    )
    (i32.const 0)
  )

  (func $chk_infer_cache_put (param $e i32) (param $lctx_key i32) (param $res i32)
    (local $h i32)
    (local $caddr i32)
    (local.set $h
      (i32.xor
        (i32.mul (local.get $e) (i32.const 0x9E3779B1))
        (i32.mul (local.get $lctx_key) (i32.const 0x85EBCA6B))))
    (local.set $caddr
      (i32.add (i32.const 0x36000000)
        (i32.shl (i32.and (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16))) (i32.const 0x1FFFF)) (i32.const 4))))
    (i32.store (local.get $caddr) (local.get $e))
    (i32.store offset=4 (local.get $caddr) (local.get $lctx_key))
    (i32.store offset=8 (local.get $caddr)
      (i32.or (local.get $res) (i32.shl (global.get $g_chk_infer_only) (i32.const 31))))
    (i32.store offset=12 (local.get $caddr) (call $cache_epoch_for (local.get $e) (local.get $res)))
  )

  ;; Frame layout on Work Stack B (28 bytes): [root, sp_args, k, i, j, f_ty, dom]
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_app (param $root i32) (result i32)
    (local $outer_sp i32)
    (local $sp_args i32)
    (local $cur i32)
    (local $k i32)
    (local $i i32)
    (local $j i32)
    (local $lo i32)
    (local $hi i32)
    (local $tmp i32)
    (local $f_ty i32)
    (local $dom i32)
    (local $arg i32)
    (local $arg_ty i32)
    (local $val i32)
    (local $lctx_key i32)
    (local $epoch i32)
    (local $cidx i32)
    (local $caddr i32)
    (local $fp i32)

    (local.set $outer_sp (global.get $g_sp_b))
    (local.set $epoch (global.get $g_cache_epoch))

    (loop $enter_root
      ;; 1. Walk left App spine of $root, pushing args [ak..a1] onto Work Stack B
      (local.set $sp_args (global.get $g_sp_b))
      (local.set $cur (local.get $root))
      (local.set $k (i32.const 0))
      (local.set $f_ty (i32.const 0))

      (local.set $cidx (call $chk_ctx_get))
      (block $spine_done
        (loop $spine
          (br_if $spine_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 4)))
          (if (i32.ne (local.get $cur) (local.get $root))
            (then
              (local.set $lctx_key
                (select
                  (local.get $cidx)
                  (i32.const 0)
                  (i32.and (call $chk_expr_flags (local.get $cur)) (i32.const 1))))
              (local.set $f_ty (call $chk_infer_cache_get (local.get $cur) (local.get $lctx_key)))
              (if (local.get $f_ty)
                (then
                  (call $stat_inc (i32.const 0x28))
                  (br $spine_done)
                )
              )
            )
          )
          (if (i32.ge_u (global.get $g_sp_b) (i32.const 0x3BFFFFF0))
            (then
              (global.set $g_sp_b (local.get $outer_sp))
              (call $set_error (i32.const 13) (local.get $cur) (i32.const 0))
              (return (i32.const 0))
            )
          )
          (i32.store (global.get $g_sp_b) (call $chk_expr_b (local.get $cur)))
          (global.set $g_sp_b (i32.add (global.get $g_sp_b) (i32.const 4)))
          (local.set $k (i32.add (local.get $k) (i32.const 1)))
          (local.set $cur (call $chk_expr_a (local.get $cur)))
          (br $spine)
        )
      )

      ;; 2. Reverse args slice in-place on Work Stack B so args[0]=a1 .. args[k-1]=ak
      (if (i32.gt_u (local.get $k) (i32.const 1))
        (then
          (local.set $lo (local.get $sp_args))
          (local.set $hi (i32.sub (global.get $g_sp_b) (i32.const 4)))
          (block $rev_done
            (loop $rev
              (br_if $rev_done (i32.ge_u (local.get $lo) (local.get $hi)))
              (local.set $tmp (i32.load (local.get $lo)))
              (i32.store (local.get $lo) (i32.load (local.get $hi)))
              (i32.store (local.get $hi) (local.get $tmp))
              (local.set $lo (i32.add (local.get $lo) (i32.const 4)))
              (local.set $hi (i32.sub (local.get $hi) (i32.const 4)))
              (br $rev)
            )
          )
        )
      )

      ;; 3. Infer head type if not already obtained from cache
      (if (i32.eqz (local.get $f_ty))
        (then
          (local.set $f_ty (call $infer_type (local.get $cur)))
          (if (i32.eqz (local.get $f_ty))
            (then
              (global.set $g_sp_b (local.get $outer_sp))
              (return (i32.const 0))
            )
          )
          (local.set $epoch (global.get $g_cache_epoch))
        )
      )

      (local.set $i (i32.const 0))
      (local.set $j (i32.const 0))

      ;; 4. Check each arg iteratively; unwind parent frames when a spine finishes
      (loop $arg_loop
        (if (i32.ge_u (local.get $i) (local.get $k))
          (then
            ;; Flush remaining batch instantiation once at the end of this spine
            (if (i32.gt_u (local.get $k) (local.get $j))
              (then
                (local.set $f_ty
                  (call $r2_inst_rev_closed
                    (local.get $f_ty)
                    (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                    (i32.sub (local.get $k) (local.get $j))
                    (i32.const 0)))
              )
            )
            ;; Pop this spine's args
            (global.set $g_sp_b (local.get $sp_args))
            ;; Store ($root -> $f_ty) in InferType Cache (tagged with bit 31 = g_chk_infer_only)
            (local.set $lctx_key
              (select
                (call $chk_ctx_get)
                (i32.const 0)
                (i32.and (call $chk_expr_flags (local.get $root)) (i32.const 1))))
            (call $chk_infer_cache_put (local.get $root) (local.get $lctx_key) (local.get $f_ty))

            ;; If back at outer_sp, we are done!
            (if (i32.eq (global.get $g_sp_b) (local.get $outer_sp))
              (then (return (local.get $f_ty)))
            )

            ;; Otherwise, pop parent frame and finish checking its arg_ty = $f_ty
            (local.set $arg_ty (local.get $f_ty))
            (local.set $fp (i32.sub (global.get $g_sp_b) (i32.const 28)))
            (global.set $g_sp_b (local.get $fp))
            (local.set $root    (i32.load (local.get $fp)))
            (local.set $sp_args (i32.load (i32.add (local.get $fp) (i32.const 4))))
            (local.set $k       (i32.load (i32.add (local.get $fp) (i32.const 8))))
            (local.set $i       (i32.load (i32.add (local.get $fp) (i32.const 12))))
            (local.set $j       (i32.load (i32.add (local.get $fp) (i32.const 16))))
            (local.set $f_ty    (i32.load (i32.add (local.get $fp) (i32.const 20))))
            (local.set $dom     (i32.load (i32.add (local.get $fp) (i32.const 24))))

            ;; Zero-allocation check: compare arg_ty against un-instantiated dom first!
            (if (i32.and
                  (i32.gt_u (local.get $i) (local.get $j))
                  (i32.gt_u (call $chk_expr_loose_bvar (local.get $dom)) (i32.const 0)))
              (then
                (if (i32.eqz
                      (call $r2_inst_eq_closed
                        (local.get $dom)
                        (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                        (i32.sub (local.get $i) (local.get $j))
                        (i32.const 0)
                        (local.get $arg_ty)))
                  (then
                    (local.set $dom
                      (call $r2_inst_rev_closed
                        (local.get $dom)
                        (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                        (i32.sub (local.get $i) (local.get $j))
                        (i32.const 0)))
                    (if (i32.ne (local.get $arg_ty) (local.get $dom))
                      (then
                        (if (i32.eqz (call $is_def_eq_types (local.get $arg_ty) (local.get $dom)))
                          (then
                            (global.set $g_sp_b (local.get $outer_sp))
                            (call $set_error (i32.const 3) (local.get $arg_ty) (local.get $dom))
                            (return (i32.const 0))
                          )
                        )
                      )
                    )
                  )
                )
              )
              (else
                (if (i32.ne (local.get $arg_ty) (local.get $dom))
                  (then
                    (if (i32.eqz (call $is_def_eq_types (local.get $arg_ty) (local.get $dom)))
                      (then
                        (global.set $g_sp_b (local.get $outer_sp))
                        (call $set_error (i32.const 3) (local.get $arg_ty) (local.get $dom))
                        (return (i32.const 0))
                      )
                    )
                  )
                )
              )
            )
            (local.set $f_ty (call $chk_expr_c (local.get $f_ty)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $arg_loop)
          )
        )

        ;; Ensure f_ty is a ForallE (flush pending batch before whnf if needed)
        (if (i32.ne (call $chk_expr_tag (local.get $f_ty)) (i32.const 6))
          (then
            (if (i32.gt_u (local.get $i) (local.get $j))
              (then
                (local.set $f_ty
                  (call $r2_inst_rev_closed
                    (local.get $f_ty)
                    (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                    (i32.sub (local.get $i) (local.get $j))
                    (i32.const 0)))
                (local.set $j (local.get $i))
              )
            )
            (local.set $f_ty (call $whnf (local.get $f_ty)))
            (if (i32.ne (call $chk_expr_tag (local.get $f_ty)) (i32.const 6))
              (then
                (global.set $g_sp_b (local.get $outer_sp))
                (call $set_error (i32.const 4) (local.get $root) (local.get $f_ty))
                (return (i32.const 0))
              )
            )
          )
        )

        ;; In infer_only mode (e.g. from is_def_eq / is_prop), skip arg type-checking & is_def_eq!
        (if (global.get $g_chk_infer_only)
          (then
            (local.set $f_ty (call $chk_expr_c (local.get $f_ty)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $arg_loop)
          )
        )

        ;; Keep domain un-instantiated until we need it (zero-alloc $r2_inst_eq_closed fast-path!)
        (local.set $dom (call $chk_expr_b (local.get $f_ty)))
        (local.set $arg (i32.load (i32.add (local.get $sp_args) (i32.shl (local.get $i) (i32.const 2)))))

        ;; If arg is an App, check cache first; on miss, push 28B frame and iterate (zero Wasm recursion!)
        (if (i32.eq (call $chk_expr_tag (local.get $arg)) (i32.const 4))
          (then
            (local.set $lctx_key
              (select
                (call $chk_ctx_get)
                (i32.const 0)
                (i32.and (call $chk_expr_flags (local.get $arg)) (i32.const 1))))
            (local.set $arg_ty (call $chk_infer_cache_get (local.get $arg) (local.get $lctx_key)))
            (if (local.get $arg_ty)
              (then (call $stat_inc (i32.const 0x28)))
            )
            (if (i32.eqz (local.get $arg_ty))
              (then
                (local.set $fp (global.get $g_sp_b))
                (if (i32.gt_u (i32.add (local.get $fp) (i32.const 28)) (i32.const 0x3BFFFFF0))
                  (then
                    (global.set $g_sp_b (local.get $outer_sp))
                    (call $set_error (i32.const 13) (local.get $arg) (i32.const 0))
                    (return (i32.const 0))
                  )
                )
                (i32.store (local.get $fp) (local.get $root))
                (i32.store (i32.add (local.get $fp) (i32.const 4)) (local.get $sp_args))
                (i32.store (i32.add (local.get $fp) (i32.const 8)) (local.get $k))
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $i))
                (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $j))
                (i32.store (i32.add (local.get $fp) (i32.const 20)) (local.get $f_ty))
                (i32.store (i32.add (local.get $fp) (i32.const 24)) (local.get $dom))
                (global.set $g_sp_b (i32.add (local.get $fp) (i32.const 28)))
                (local.set $root (local.get $arg))
                (br $enter_root)
              )
            )
          )
          (else
            (if (i32.and
                  (i32.eq (call $chk_expr_tag (local.get $arg)) (i32.const 5))
                  (i32.eq (call $chk_expr_tag (local.get $dom)) (i32.const 6)))
              (then
                (local.set $lctx_key
                  (select
                    (call $chk_ctx_get)
                    (i32.const 0)
                    (i32.and (call $chk_expr_flags (local.get $arg)) (i32.const 1))))
                (local.set $arg_ty (call $chk_infer_cache_get (local.get $arg) (local.get $lctx_key)))
                (if (local.get $arg_ty)
                  (then (call $stat_inc (i32.const 0x28)))
                  (else
                    (if (i32.and
                          (i32.gt_u (local.get $i) (local.get $j))
                          (i32.gt_u (call $chk_expr_loose_bvar (local.get $dom)) (i32.const 0)))
                      (then
                        (local.set $dom
                          (call $r2_inst_rev_closed
                            (local.get $dom)
                            (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                            (i32.sub (local.get $i) (local.get $j))
                            (i32.const 0)))
                      )
                    )
                    (if (i32.eqz (call $chk_check_type (local.get $arg) (local.get $dom)))
                      (then
                        (global.set $g_sp_b (local.get $outer_sp))
                        (return (i32.const 0))
                      )
                    )
                    (local.set $epoch (global.get $g_cache_epoch))
                    (local.set $f_ty (call $chk_expr_c (local.get $f_ty)))
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br $arg_loop)
                  )
                )
              )
              (else
                (local.set $arg_ty (call $infer_type (local.get $arg)))
                (if (i32.eqz (local.get $arg_ty))
                  (then
                    (global.set $g_sp_b (local.get $outer_sp))
                    (return (i32.const 0))
                  )
                )
                (local.set $epoch (global.get $g_cache_epoch))
              )
            )
          )
        )

        ;; Zero-allocation check: compare arg_ty against un-instantiated dom first!
        (if (i32.and
              (i32.gt_u (local.get $i) (local.get $j))
              (i32.gt_u (call $chk_expr_loose_bvar (local.get $dom)) (i32.const 0)))
          (then
            (if (i32.eqz
                  (call $r2_inst_eq_closed
                    (local.get $dom)
                    (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                    (i32.sub (local.get $i) (local.get $j))
                    (i32.const 0)
                    (local.get $arg_ty)))
              (then
                (local.set $dom
                  (call $r2_inst_rev_closed
                    (local.get $dom)
                    (i32.add (local.get $sp_args) (i32.shl (local.get $j) (i32.const 2)))
                    (i32.sub (local.get $i) (local.get $j))
                    (i32.const 0)))
                (if (i32.ne (local.get $arg_ty) (local.get $dom))
                  (then
                    (if (i32.eqz (call $is_def_eq_types (local.get $arg_ty) (local.get $dom)))
                      (then
                        (global.set $g_sp_b (local.get $outer_sp))
                        (call $set_error (i32.const 3) (local.get $arg_ty) (local.get $dom))
                        (return (i32.const 0))
                      )
                    )
                  )
                )
              )
            )
          )
          (else
            (if (i32.ne (local.get $arg_ty) (local.get $dom))
              (then
                (if (i32.eqz (call $is_def_eq_types (local.get $arg_ty) (local.get $dom)))
                  (then
                    (global.set $g_sp_b (local.get $outer_sp))
                    (call $set_error (i32.const 3) (local.get $arg_ty) (local.get $dom))
                    (return (i32.const 0))
                  )
                )
              )
            )
          )
        )
        (local.set $f_ty (call $chk_expr_c (local.get $f_ty)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $arg_loop)
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Iterative Lam spine type inference ($chk_infer_lam) using Work Stack B
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_lam (param $root i32) (result i32)
    (local $sp_base i32)
    (local $sp_lams i32)
    (local $lctx_base i32)
    (local $cur i32)
    (local $n i32)
    (local $dom i32)
    (local $t1 i32)
    (local $fvar i32)
    (local $res i32)
    (local $i i32)
    (local $lam_e i32)
    (local $saved_ctx i32)

    (local.set $sp_base (global.get $g_sp_b))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $chk_lctx_save))

    ;; Count contiguous Lam spine length
    (local.set $cur (local.get $root))
    (local.set $n (i32.const 0))
    (block $cnt_done
      (loop $cnt_lp
        (br_if $cnt_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 5)))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $cur (call $chk_expr_c (local.get $cur)))
        (br $cnt_lp)
      )
    )

    ;; Reserve n * 8 bytes on Work Stack B: [sp_base: n fvar exprs][sp_lams: n original Lam ExprIds]
    (local.set $sp_lams (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))))
    (if (i32.gt_u (i32.add (local.get $sp_lams) (i32.shl (local.get $n) (i32.const 2))) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $root) (local.get $n))
        (return (i32.const 0))
      )
    )
    (global.set $g_sp_b (i32.add (local.get $sp_lams) (i32.shl (local.get $n) (i32.const 2))))

    (block $fail
      ;; Unwind all contiguous Lam binders onto Work Stack B & lctx
      (local.set $cur (local.get $root))
      (local.set $i (i32.const 0))
      (block $down_done
        (loop $down
          (br_if $down_done (i32.ge_u (local.get $i) (local.get $n)))
          (i32.store (i32.add (local.get $sp_lams) (i32.shl (local.get $i) (i32.const 2))) (local.get $cur))
          (local.set $dom (call $chk_expr_b (local.get $cur)))
          (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $dom)) (i32.const 0)))
            (then
              (local.set $dom (call $r2_inst_rev_closed (local.get $dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
              (if (i32.eqz (local.get $dom)) (then (br $fail)))
            )
          )
          (if (i32.eqz (global.get $g_chk_infer_only))
            (then
              (local.set $t1 (call $infer_type (local.get $dom)))
              (if (i32.eqz (local.get $t1)) (then (br $fail)))
              (if (i32.lt_s (call $ensure_sort (local.get $t1)) (i32.const 0)) (then (br $fail)))
            )
          )

          (local.set $fvar
            (call $chk_lctx_push
              (call $chk_expr_a (local.get $cur))
              (local.get $dom)
              (i32.const 0)
              (call $chk_expr_d (local.get $cur))))
          (if (i32.eqz (local.get $fvar)) (then (br $fail)))
          (i32.store
            (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
            (call $expr_mk_fvar (local.get $fvar)))
          (local.set $cur (call $chk_expr_c (local.get $cur)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $down)
        )
      )

      ;; Instantiate and infer inner body
      (if (i32.and (i32.ne (local.get $n) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $cur)) (i32.const 0)))
        (then
          (local.set $cur (call $r2_inst_rev_closed (local.get $cur) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur)) (then (br $fail)))
        )
      )
      (local.set $res (call $infer_type (local.get $cur)))
      (global.set $g_lctx_sp (local.get $lctx_base))
      (call $chk_lctx_restore (local.get $saved_ctx))
      (if (i32.eqz (local.get $res)) (then (br $fail)))

      ;; Single O(DAG) range abstraction of all n contiguous fvars from body_ty,
      ;; then wrap with the original already-abstracted binder domains from $sp_lams!
      (local.set $res (call $r2_abstract_range (local.get $res) (local.get $lctx_base) (local.get $n)))
      (local.set $i (local.get $n))
      (block $up_done
        (loop $up
          (br_if $up_done (i32.eqz (local.get $i)))
          (local.set $i (i32.sub (local.get $i) (i32.const 1)))
          (local.set $lam_e (i32.load (i32.add (local.get $sp_lams) (i32.shl (local.get $i) (i32.const 2)))))
          (local.set $res
            (call $expr_mk_forall
              (call $chk_expr_a (local.get $lam_e))
              (call $chk_expr_b (local.get $lam_e))
              (local.get $res)
              (call $chk_expr_d (local.get $lam_e))))
          (br $up)
        )
      )

      (global.set $g_sp_b (local.get $sp_base))
      (return (local.get $res))
    )

    ;; Error path
    (global.set $g_lctx_sp (local.get $lctx_base))
    (call $chk_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )
  ;; ---------------------------------------------------------------------------
  ;; Iterative ForallE spine type inference ($chk_infer_forall) using Work Stack B
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_forall (param $root i32) (result i32)
    (local $sp_base i32)
    (local $sp_lvls i32)
    (local $lctx_base i32)
    (local $cur i32)
    (local $n i32)
    (local $i i32)
    (local $dom i32)
    (local $t1 i32)
    (local $l1 i32)
    (local $l2 i32)
    (local $fvar i32)
    (local $saved_ctx i32)

    (local.set $sp_base (global.get $g_sp_b))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $chk_lctx_save))

    ;; Count contiguous ForallE spine length
    (local.set $cur (local.get $root))
    (local.set $n (i32.const 0))
    (block $cnt_done
      (loop $cnt_lp
        (br_if $cnt_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $cur (call $chk_expr_c (local.get $cur)))
        (br $cnt_lp)
      )
    )

    ;; Reserve n * 8 bytes on Work Stack B: [sp_base: n fvar exprs][sp_lvls: n domain levels]
    (local.set $sp_lvls (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))))
    (if (i32.gt_u (i32.add (local.get $sp_lvls) (i32.shl (local.get $n) (i32.const 2))) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $root) (local.get $n))
        (return (i32.const 0))
      )
    )
    (global.set $g_sp_b (i32.add (local.get $sp_lvls) (i32.shl (local.get $n) (i32.const 2))))

    (block $fail
      (local.set $cur (local.get $root))
      (local.set $i (i32.const 0))
      (block $down_done
        (loop $down
          (br_if $down_done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $dom (call $chk_expr_b (local.get $cur)))
          (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $dom)) (i32.const 0)))
            (then
              (local.set $dom (call $r2_inst_rev_closed (local.get $dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
              (if (i32.eqz (local.get $dom)) (then (br $fail)))
            )
          )
          (local.set $t1 (call $infer_type (local.get $dom)))
          (if (i32.eqz (local.get $t1)) (then (br $fail)))
          (local.set $l1 (call $ensure_sort (local.get $t1)))
          (if (i32.lt_s (local.get $l1) (i32.const 0)) (then (br $fail)))
          (i32.store (i32.add (local.get $sp_lvls) (i32.shl (local.get $i) (i32.const 2))) (local.get $l1))

          (local.set $fvar
            (call $chk_lctx_push
              (call $chk_expr_a (local.get $cur))
              (local.get $dom)
              (i32.const 0)
              (call $chk_expr_d (local.get $cur))))
          (if (i32.eqz (local.get $fvar)) (then (br $fail)))
          (i32.store
            (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
            (call $expr_mk_fvar (local.get $fvar)))

          (local.set $cur (call $chk_expr_c (local.get $cur)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $down)
        )
      )

      ;; Instantiate and infer inner codomain
      (if (i32.and (i32.ne (local.get $n) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $cur)) (i32.const 0)))
        (then
          (local.set $cur (call $r2_inst_rev_closed (local.get $cur) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur)) (then (br $fail)))
        )
      )
      (local.set $t1 (call $infer_type (local.get $cur)))
      (global.set $g_lctx_sp (local.get $lctx_base))
      (call $chk_lctx_restore (local.get $saved_ctx))
      (if (i32.eqz (local.get $t1)) (then (br $fail)))
      (local.set $l2 (call $ensure_sort (local.get $t1)))
      (if (i32.lt_s (local.get $l2) (i32.const 0)) (then (br $fail)))

      ;; Fold imax right-to-left: imax(l_0, imax(l_1, ... imax(l_{n-1}, l2)))
      ;; Note: imax(1, l2) == l2 for all l2 (if l2=0 then 0; if l2>=1 then max(1,l2)=l2).
      (local.set $i (local.get $n))
      (block $up_done
        (loop $up
          (br_if $up_done (i32.eqz (local.get $i)))
          (local.set $i (i32.sub (local.get $i) (i32.const 1)))
          (local.set $l1 (i32.load (i32.add (local.get $sp_lvls) (i32.shl (local.get $i) (i32.const 2)))))
          (if (call $level_is_equiv (local.get $l1) (call $level_mk_succ (i32.const 0)))
            (then (nop))
            (else
              (local.set $l2 (call $level_mk_imax (local.get $l1) (local.get $l2)))
            )
          )
          (br $up)
        )
      )

      (global.set $g_sp_b (local.get $sp_base))
      (return (call $expr_mk_sort (local.get $l2)))
    )

    ;; Error path
    (global.set $g_lctx_sp (local.get $lctx_base))
    (call $chk_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )
  ;; ---------------------------------------------------------------------------
  ;; Iterative LetE spine type inference ($chk_infer_let) using Work Stack B
  ;; ---------------------------------------------------------------------------
  (func $chk_infer_let (param $root i32) (result i32)
    (local $sp_base i32)
    (local $sp_vals i32)
    (local $lctx_base i32)
    (local $cur i32)
    (local $n i32)
    (local $i i32)
    (local $ty i32)
    (local $val i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $fvar i32)
    (local $res i32)
    (local $fv_id i32)
    (local $saved_ctx i32)

    (local.set $sp_base (global.get $g_sp_b))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $chk_lctx_save))

    ;; Count contiguous LetE spine length
    (local.set $cur (local.get $root))
    (local.set $n (i32.const 0))
    (block $cnt_done
      (loop $cnt_lp
        (br_if $cnt_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 7)))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $cur (call $chk_expr_d (local.get $cur)))
        (br $cnt_lp)
      )
    )

    ;; Reserve n * 8 bytes on Work Stack B: [sp_base: n fvar exprs][sp_vals: n instantiated vals]
    (local.set $sp_vals (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))))
    (if (i32.gt_u (i32.add (local.get $sp_vals) (i32.shl (local.get $n) (i32.const 2))) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $root) (local.get $n))
        (return (i32.const 0))
      )
    )
    (global.set $g_sp_b (i32.add (local.get $sp_vals) (i32.shl (local.get $n) (i32.const 2))))

    (block $fail
      (local.set $cur (local.get $root))
      (local.set $i (i32.const 0))
      (block $down_done
        (loop $down
          (br_if $down_done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $ty (call $chk_expr_b (local.get $cur)))
          (local.set $val (call $chk_expr_c (local.get $cur)))
          (if (local.get $i)
            (then
              (if (call $chk_expr_loose_bvar (local.get $ty))
                (then
                  (local.set $ty (call $r2_inst_rev_closed (local.get $ty) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $ty)) (then (br $fail)))
                )
              )
              (if (call $chk_expr_loose_bvar (local.get $val))
                (then
                  (local.set $val (call $r2_inst_rev_closed (local.get $val) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $val)) (then (br $fail)))
                )
              )
            )
          )
          (if (i32.eqz (global.get $g_chk_infer_only))
            (then
              (local.set $t1 (call $infer_type (local.get $ty)))
              (if (i32.eqz (local.get $t1)) (then (br $fail)))
              (if (i32.lt_s (call $ensure_sort (local.get $t1)) (i32.const 0)) (then (br $fail)))

              (local.set $t2 (call $infer_type (local.get $val)))
              (if (i32.eqz (local.get $t2)) (then (br $fail)))
              (if (i32.eqz (call $is_def_eq_types (local.get $t2) (local.get $ty)))
                (then
                  (call $set_error (i32.const 3) (local.get $t2) (local.get $ty))
                  (br $fail)
                )
              )
            )
          )

          (local.set $fvar (call $chk_lctx_push (call $chk_expr_a (local.get $cur)) (local.get $ty) (local.get $val) (i32.const 0)))
          (if (i32.eqz (local.get $fvar)) (then (br $fail)))
          (i32.store
            (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
            (call $expr_mk_fvar (local.get $fvar)))
          (i32.store (i32.add (local.get $sp_vals) (i32.shl (local.get $i) (i32.const 2))) (local.get $val))

          (local.set $cur (call $chk_expr_d (local.get $cur)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $down)
        )
      )

      ;; Instantiate and infer inner body
      (if (i32.and (i32.ne (local.get $n) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $cur)) (i32.const 0)))
        (then
          (local.set $cur (call $r2_inst_rev_closed (local.get $cur) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur)) (then (br $fail)))
        )
      )
      (local.set $res (call $infer_type (local.get $cur)))
      (global.set $g_lctx_sp (local.get $lctx_base))
      (call $chk_lctx_restore (local.get $saved_ctx))
      (if (i32.eqz (local.get $res)) (then (br $fail)))

      ;; Substitute fvar_{n-1}..fvar_0 -> val_{n-1}..val_0 in reverse dependency order
      (local.set $i (local.get $n))
      (block $up_done
        (loop $up
          (br_if $up_done (i32.eqz (local.get $i)))
          (br_if $up_done (i32.eqz (i32.and (call $chk_expr_flags (local.get $res)) (i32.const 1))))
          (local.set $i (i32.sub (local.get $i) (i32.const 1)))
          (local.set $fv_id
            (call $chk_expr_a (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2))))))
          (local.set $val (i32.load (i32.add (local.get $sp_vals) (i32.shl (local.get $i) (i32.const 2)))))
          (local.set $res
            (call $expr_instantiate1
              (call $expr_abstract1 (local.get $res) (local.get $fv_id))
              (local.get $val)))
          (br $up)
        )
      )

      (call $chk_lctx_restore (local.get $saved_ctx))
      (global.set $g_sp_b (local.get $sp_base))
      (return (local.get $res))
    )

    ;; Error path
    (global.set $g_lctx_sp (local.get $lctx_base))
    (call $chk_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )
  ;; ---------------------------------------------------------------------------
  ;; $infer_type(e: i32) -> i32
  ;; Uses InferType Cache at 0x36000000 with mask 0x1FFFF (131,072 entries x 16B = 2 MiB)
  ;; ---------------------------------------------------------------------------
  (func $infer_type (param $e i32) (result i32)
    (local $lctx_sp i32)
    (local $epoch i32)
    (local $cidx i32)
    (local $caddr i32)
    (local $tag i32)
    (local $res i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $d i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $fvar i32)
    (local $l1 i32)
    (local $l2 i32)
    (local $daddr i32)

    (if (i32.eqz (local.get $e)) (then (return (i32.const 0))))
    (call $stat_inc (i32.const 0x24))

    ;; Check InferType Cache (key2 = 0 for closed exprs, $chk_ctx_get for FVar exprs)
    ;; Fast-path FVar (1) and BVar (0) BEFORE probing 2 MiB InferType Cache (avoids L3 miss + cache pollution)
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.le_u (local.get $tag) (i32.const 1))
      (then
        (local.set $a (call $chk_expr_a (local.get $e)))
        (if (i32.eqz (local.get $tag))
          (then
            (call $set_error (i32.const 7) (local.get $e) (local.get $a))
            (return (i32.const 0))
          )
        )
        (if (i32.or (i32.eqz (local.get $a)) (i32.gt_u (local.get $a) (global.get $g_lctx_sp)))
          (then
            (call $set_error (i32.const 7) (local.get $e) (local.get $a))
            (return (i32.const 0))
          )
        )
        (return (call $lctx_get_type (local.get $a)))
      )
    )

    ;; O(1) FVar fast-path (skip 2 MiB InferType Cache lookup/store for FVar!)
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (local.set $a (call $chk_expr_a (local.get $e)))
        (if (i32.or (i32.eqz (local.get $a)) (i32.gt_u (local.get $a) (global.get $g_lctx_sp)))
          (then
            (call $set_error (i32.const 7) (local.get $e) (local.get $a))
            (return (i32.const 0))
          )
        )
        (return (call $lctx_get_type (local.get $a)))
      )
    )

    (local.set $lctx_sp
      (select
        (call $chk_ctx_get)
        (i32.const 0)
        (i32.and (call $chk_expr_flags (local.get $e)) (i32.const 1))))
    (local.set $res (call $chk_infer_cache_get (local.get $e) (local.get $lctx_sp)))
    (if (local.get $res)
      (then
        (call $stat_inc (i32.const 0x28))
        (return (local.get $res))
      )
    )

    (local.set $a (call $chk_expr_a (local.get $e)))
    (local.set $b (call $chk_expr_b (local.get $e)))
    (local.set $c (call $chk_expr_c (local.get $e)))
    (local.set $d (call $chk_expr_d (local.get $e)))
    (local.set $res (i32.const 0))

    (block $store
      ;; 0 = BVar (loose!)
      (if (i32.eq (local.get $tag) (i32.const 0))
        (then
          (call $set_error (i32.const 7) (local.get $e) (local.get $a))
          (return (i32.const 0))
        )
      )

      ;; 1 = FVar
      (if (i32.eq (local.get $tag) (i32.const 1))
        (then
          (if (i32.or (i32.eqz (local.get $a)) (i32.gt_u (local.get $a) (global.get $g_lctx_sp)))
            (then
              (call $set_error (i32.const 7) (local.get $e) (local.get $a))
              (return (i32.const 0))
            )
          )
          (local.set $res (call $lctx_get_type (local.get $a)))
          (br $store)
        )
      )

      ;; 2 = Sort
      (if (i32.eq (local.get $tag) (i32.const 2))
        (then
          (local.set $res (call $expr_mk_sort (call $level_mk_succ (local.get $a))))
          (br $store)
        )
      )

      ;; 3 = Const (a = name, b = lvls_off, c = lvls_len)
      (if (i32.eq (local.get $tag) (i32.const 3))
        (then
          (local.set $t1 (call $env_find (local.get $a)))
          (if (i32.eqz (local.get $t1))
            (then
              (call $set_error (i32.const 2) (local.get $a) (local.get $e))
              (return (i32.const 0))
            )
          )
          (local.set $daddr (call $chk_decl_addr (local.get $t1)))
          (if (i32.ne (local.get $c) (i32.load (i32.add (local.get $daddr) (i32.const 12))))
            (then
              (call $set_error (i32.const 6) (local.get $a) (local.get $c))
              (return (i32.const 0))
            )
          )
          (if (local.get $c)
            (then
              (local.set $res
                (call $chk_subst_levels
                  (i32.load (i32.add (local.get $daddr) (i32.const 16)))
                  (i32.load (i32.add (local.get $daddr) (i32.const 8)))
                  (local.get $b)
                  (local.get $c)))
            )
            (else
              (local.set $res (i32.load (i32.add (local.get $daddr) (i32.const 16))))
            )
          )
          (br $store)
        )
      )

      ;; 4 = App (a = fn, b = arg) — iterative on Work Stack B to avoid Wasm stack overflow
      (if (i32.eq (local.get $tag) (i32.const 4))
        (then
          (return (call $chk_infer_app (local.get $e)))
        )
      )

      ;; 5 = Lam (a = name, b = dom, c = body, d = binfo) — iterative spine on Work Stack B
      (if (i32.eq (local.get $tag) (i32.const 5))
        (then
          (local.set $res (call $chk_infer_lam (local.get $e)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (br $store)
        )
      )

      ;; 6 = ForallE (a = name, b = dom, c = body, d = binfo) — iterative spine on Work Stack B
      (if (i32.eq (local.get $tag) (i32.const 6))
        (then
          (local.set $res (call $chk_infer_forall (local.get $e)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (br $store)
        )
      )

      ;; 7 = LetE (a = name, b = ty, c = val, d = body) — iterative spine on Work Stack B
      (if (i32.eq (local.get $tag) (i32.const 7))
        (then
          (local.set $res (call $chk_infer_let (local.get $e)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (br $store)
        )
      )

      ;; 8 = LitNat -> Const("Nat", [])
      (if (i32.eq (local.get $tag) (i32.const 8))
        (then
          ;; "Nat" = 0x0074614E (little-endian: 'N'=0x4E, 'a'=0x61, 't'=0x74)
          (local.set $t1 (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x0074614E) (i32.const 0) (i32.const 3)))
          (if (i32.eqz (call $env_find (local.get $t1)))
            (then
              (call $set_error (i32.const 2) (local.get $t1) (local.get $e))
              (return (i32.const 0))
            )
          )
          (local.set $res (call $expr_mk_const (local.get $t1) (i32.const 0) (i32.const 0)))
          (br $store)
        )
      )

      ;; 9 = LitStr -> Const("String", [])
      (if (i32.eq (local.get $tag) (i32.const 9))
        (then
          ;; "String" = 0x69727453 ('S','t','r','i'), 0x0000676E ('n','g')
          (local.set $t1 (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x69727453) (i32.const 0x0000676E) (i32.const 6)))
          (if (i32.eqz (call $env_find (local.get $t1)))
            (then
              (call $set_error (i32.const 2) (local.get $t1) (local.get $e))
              (return (i32.const 0))
            )
          )
          (local.set $res (call $expr_mk_const (local.get $t1) (i32.const 0) (i32.const 0)))
          (br $store)
        )
      )

      ;; 10 = Proj
      (if (i32.eq (local.get $tag) (i32.const 10))
        (then
          (local.set $res (call $chk_infer_proj (local.get $e)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (br $store)
        )
      )

      ;; 11 = MData
      (if (i32.eq (local.get $tag) (i32.const 11))
        (then
          (local.set $res (call $infer_type (local.get $a)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (br $store)
        )
      )

      (call $set_error (i32.const 12) (local.get $e) (local.get $tag))
      (return (i32.const 0))
    )

    ;; Store result in InferType Cache (tagged with bit 31 = g_chk_infer_only)
    (if (i32.and
          (i32.ne (local.get $res) (i32.const 0))
          (i32.or (i32.eqz (local.get $lctx_sp)) (i32.eq (call $chk_ctx_get) (local.get $lctx_sp))))
      (then
        (call $chk_infer_cache_put (local.get $e) (local.get $lctx_sp) (local.get $res))
      )
    )
    (local.get $res)
  )

  (global $g_chk_infer_only (mut i32) (i32.const 0))

  (func $infer_type_only (param $e i32) (result i32)
    (local $saved i32)
    (local $res i32)
    (local.set $saved (global.get $g_chk_infer_only))
    (global.set $g_chk_infer_only (i32.const 1))
    (local.set $res (call $infer_type (local.get $e)))
    (global.set $g_chk_infer_only (local.get $saved))
    (local.get $res)
  )

  ;; Bidirectional type checking: verify $val is well-typed AND its type is def-eq to $exp_ty.
  ;; Precondition: $exp_ty is already known to be a well-typed Sort in the current lctx.
  ;; Peels matching leading Lam/ForallE spines to avoid redundant domain checks,
  ;; $r2_abstract_range, $expr_mk_forall, and $r2_is_def_eq_binding re-instantiation.
  ;; Returns 1 on success, 0 on error (with $set_error called).
  (func $chk_check_type (param $val i32) (param $exp_ty i32) (result i32)
    (local $sp_base i32)
    (local $lctx_base i32)
    (local $saved_ctx i32)
    (local $cur_v i32)
    (local $cur_t i32)
    (local $n i32)
    (local $i i32)
    (local $v_dom i32)
    (local $t_dom i32)
    (local $t1 i32)
    (local $fvar i32)
    (local $all_dom_eq i32)
    (local $val_ty i32)

    ;; Fast fallback if not (Lam, ForallE)
    (if (i32.or
          (i32.ne (call $chk_expr_tag (local.get $val)) (i32.const 5))
          (i32.ne (call $chk_expr_tag (local.get $exp_ty)) (i32.const 6)))
      (then
        (local.set $val_ty (call $infer_type (local.get $val)))
        (if (i32.eqz (local.get $val_ty)) (then (return (i32.const 0))))
        (if (i32.ne (local.get $val_ty) (local.get $exp_ty))
          (then
            (if (i32.eqz (call $is_def_eq_types (local.get $val_ty) (local.get $exp_ty)))
              (then
                (call $set_error (i32.const 3) (local.get $val_ty) (local.get $exp_ty))
                (return (i32.const 0))
              )
            )
          )
        )
        (return (i32.const 1))
      )
    )

    ;; Count matching leading (Lam, ForallE) binder pairs
    (local.set $cur_v (local.get $val))
    (local.set $cur_t (local.get $exp_ty))
    (local.set $n (i32.const 0))
    (block $cnt_done
      (loop $cnt_lp
        (br_if $cnt_done
          (i32.or
            (i32.ne (call $chk_expr_tag (local.get $cur_v)) (i32.const 5))
            (i32.ne (call $chk_expr_tag (local.get $cur_t)) (i32.const 6))))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $cur_v (call $chk_expr_c (local.get $cur_v)))
        (local.set $cur_t (call $chk_expr_c (local.get $cur_t)))
        (br $cnt_lp)
      )
    )

    (local.set $sp_base (global.get $g_sp_b))
    (if (i32.gt_u (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $val) (local.get $n))
        (return (i32.const 0))
      )
    )
    (global.set $g_sp_b (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $chk_lctx_save))

    (block $fail
      (local.set $cur_v (local.get $val))
      (local.set $cur_t (local.get $exp_ty))
      (local.set $all_dom_eq (i32.const 1))
      (local.set $i (i32.const 0))
      (block $down_done
        (loop $down
          (br_if $down_done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $v_dom (call $chk_expr_b (local.get $cur_v)))
          (local.set $t_dom (call $chk_expr_b (local.get $cur_t)))
          (if (i32.and (local.get $all_dom_eq) (i32.eq (local.get $v_dom) (local.get $t_dom)))
            (then
              ;; Identical hash-consed domain in identical lctx: already verified well-typed in $exp_ty!
              (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $v_dom)) (i32.const 0)))
                (then
                  (local.set $v_dom (call $r2_inst_rev_closed (local.get $v_dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $v_dom)) (then (br $fail)))
                )
              )
            )
            (else
              (local.set $all_dom_eq (i32.const 0))
              (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $v_dom)) (i32.const 0)))
                (then
                  (local.set $v_dom (call $r2_inst_rev_closed (local.get $v_dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $v_dom)) (then (br $fail)))
                )
              )
              (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $t_dom)) (i32.const 0)))
                (then
                  (local.set $t_dom (call $r2_inst_rev_closed (local.get $t_dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $t_dom)) (then (br $fail)))
                )
              )
              (local.set $t1 (call $infer_type (local.get $v_dom)))
              (if (i32.eqz (local.get $t1)) (then (br $fail)))
              (if (i32.lt_s (call $ensure_sort (local.get $t1)) (i32.const 0)) (then (br $fail)))
              (if (i32.ne (local.get $v_dom) (local.get $t_dom))
                (then
                  (if (i32.eqz (call $is_def_eq_types (local.get $v_dom) (local.get $t_dom)))
                    (then
                      (call $set_error (i32.const 3) (local.get $v_dom) (local.get $t_dom))
                      (br $fail)
                    )
                  )
                )
              )
            )
          )
          (local.set $fvar
            (call $chk_lctx_push
              (call $chk_expr_a (local.get $cur_v))
              (local.get $v_dom)
              (i32.const 0)
              (call $chk_expr_d (local.get $cur_v))))
          (if (i32.eqz (local.get $fvar)) (then (br $fail)))
          (i32.store
            (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
            (call $expr_mk_fvar (local.get $fvar)))
          (local.set $cur_v (call $chk_expr_c (local.get $cur_v)))
          (local.set $cur_t (call $chk_expr_c (local.get $cur_t)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $down)
        )
      )

      ;; Instantiate inner body and expected result type with pushed FVars
      (if (call $chk_expr_loose_bvar (local.get $cur_v))
        (then
          (local.set $cur_v (call $r2_inst_rev_closed (local.get $cur_v) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur_v)) (then (br $fail)))
        )
      )
      (if (call $chk_expr_loose_bvar (local.get $cur_t))
        (then
          (local.set $cur_t (call $r2_inst_rev_closed (local.get $cur_t) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur_t)) (then (br $fail)))
        )
      )

      (local.set $val_ty (call $infer_type (local.get $cur_v)))
      (if (i32.eqz (local.get $val_ty)) (then (br $fail)))
      (if (i32.ne (local.get $val_ty) (local.get $cur_t))
        (then
          (if (i32.eqz (call $is_def_eq_types (local.get $val_ty) (local.get $cur_t)))
            (then
              (call $set_error (i32.const 3) (local.get $val_ty) (local.get $cur_t))
              (br $fail)
            )
          )
        )
      )

      (global.set $g_lctx_sp (local.get $lctx_base))
      (call $chk_lctx_restore (local.get $saved_ctx))
      (global.set $g_sp_b (local.get $sp_base))
      (return (i32.const 1))
    )

    ;; Error path
    (global.set $g_lctx_sp (local.get $lctx_base))
    (call $chk_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )

  ;; Fused declaration type+value verification:
  ;; Verifies (1) $type : Sort (and Sort 0 if $require_prop != 0), AND
  ;;          (2) $val is well-typed with type def-eq to $type.
  ;; Peels matching leading (Lam, ForallE) binders ONCE so domain instantiations,
  ;; FVar pushes, and all FVar-keyed Infer/WHNF/DefEq cache entries are shared
  ;; between checking $type and checking $val!
  (func $chk_verify_decl_pair (param $val i32) (param $type i32) (param $require_prop i32) (result i32)
    (local $sp_base i32)
    (local $lctx_base i32)
    (local $saved_ctx i32)
    (local $cur_v i32)
    (local $cur_t i32)
    (local $n i32)
    (local $i i32)
    (local $v_dom i32)
    (local $t_dom i32)
    (local $orig_t_dom i32)
    (local $t1 i32)
    (local $lvl i32)
    (local $fvar i32)

    ;; Fallback when not (Lam, ForallE)
    (if (i32.or
          (i32.ne (call $chk_expr_tag (local.get $val)) (i32.const 5))
          (i32.ne (call $chk_expr_tag (local.get $type)) (i32.const 6)))
      (then
        (local.set $t1 (call $infer_type (local.get $type)))
        (if (i32.eqz (local.get $t1)) (then (return (i32.const 0))))
        (local.set $lvl (call $ensure_sort (local.get $t1)))
        (if (i32.lt_s (local.get $lvl) (i32.const 0)) (then (return (i32.const 0))))
        (if (local.get $require_prop)
          (then
            (if (i32.eqz (call $level_is_zero (local.get $lvl)))
              (then
                (call $set_error (i32.const 3) (local.get $type) (local.get $lvl))
                (return (i32.const 0))
              )
            )
          )
        )
        (return (call $chk_check_type (local.get $val) (local.get $type)))
      )
    )

    ;; Count matching leading (Lam, ForallE) binder pairs
    (local.set $cur_v (local.get $val))
    (local.set $cur_t (local.get $type))
    (local.set $n (i32.const 0))
    (block $cnt_done
      (loop $cnt_lp
        (br_if $cnt_done
          (i32.or
            (i32.ne (call $chk_expr_tag (local.get $cur_v)) (i32.const 5))
            (i32.ne (call $chk_expr_tag (local.get $cur_t)) (i32.const 6))))
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (local.set $cur_v (call $chk_expr_c (local.get $cur_v)))
        (local.set $cur_t (call $chk_expr_c (local.get $cur_t)))
        (br $cnt_lp)
      )
    )

    (local.set $sp_base (global.get $g_sp_b))
    (if (i32.gt_u (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $val) (local.get $n))
        (return (i32.const 0))
      )
    )
    (global.set $g_sp_b (i32.add (local.get $sp_base) (i32.shl (local.get $n) (i32.const 2))))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $chk_lctx_save))

    (block $fail
      (local.set $cur_v (local.get $val))
      (local.set $cur_t (local.get $type))
      (local.set $i (i32.const 0))
      (block $down_done
        (loop $down
          (br_if $down_done (i32.ge_u (local.get $i) (local.get $n)))
          (local.set $v_dom (call $chk_expr_b (local.get $cur_v)))
          (local.set $orig_t_dom (call $chk_expr_b (local.get $cur_t)))
          (local.set $t_dom (local.get $orig_t_dom))
          (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $t_dom)) (i32.const 0)))
            (then
              (local.set $t_dom (call $r2_inst_rev_closed (local.get $t_dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
              (if (i32.eqz (local.get $t_dom)) (then (br $fail)))
            )
          )
          ;; Check ForallE domain is a valid Sort
          (local.set $t1 (call $infer_type (local.get $t_dom)))
          (if (i32.eqz (local.get $t1)) (then (br $fail)))
          (if (i32.lt_s (call $ensure_sort (local.get $t1)) (i32.const 0)) (then (br $fail)))

          ;; If Lam domain differs syntactically, instantiate, verify Sort, and check def-eq
          (if (i32.ne (local.get $v_dom) (local.get $orig_t_dom))
            (then
              (if (i32.and (i32.ne (local.get $i) (i32.const 0)) (i32.ne (call $chk_expr_loose_bvar (local.get $v_dom)) (i32.const 0)))
                (then
                  (local.set $v_dom (call $r2_inst_rev_closed (local.get $v_dom) (local.get $sp_base) (local.get $i) (i32.const 0)))
                  (if (i32.eqz (local.get $v_dom)) (then (br $fail)))
                )
              )
              (local.set $t1 (call $infer_type (local.get $v_dom)))
              (if (i32.eqz (local.get $t1)) (then (br $fail)))
              (if (i32.lt_s (call $ensure_sort (local.get $t1)) (i32.const 0)) (then (br $fail)))
              (if (i32.ne (local.get $v_dom) (local.get $t_dom))
                (then
                  (if (i32.eqz (call $is_def_eq_types (local.get $v_dom) (local.get $t_dom)))
                    (then
                      (call $set_error (i32.const 3) (local.get $v_dom) (local.get $t_dom))
                      (br $fail)
                    )
                  )
                )
              )
            )
          )

          (local.set $fvar
            (call $chk_lctx_push
              (call $chk_expr_a (local.get $cur_t))
              (local.get $t_dom)
              (i32.const 0)
              (call $chk_expr_d (local.get $cur_t))))
          (if (i32.eqz (local.get $fvar)) (then (br $fail)))
          (i32.store
            (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
            (call $expr_mk_fvar (local.get $fvar)))
          (local.set $cur_v (call $chk_expr_c (local.get $cur_v)))
          (local.set $cur_t (call $chk_expr_c (local.get $cur_t)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $down)
        )
      )

      ;; Instantiate inner result type ONCE and verify it is a valid Sort (Sort 0 if require_prop)
      ;; Note: imax(l_0, ..., l_{n-1}, l_R) == 0 iff level_is_zero(l_R).
      (if (call $chk_expr_loose_bvar (local.get $cur_t))
        (then
          (local.set $cur_t (call $r2_inst_rev_closed (local.get $cur_t) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur_t)) (then (br $fail)))
        )
      )
      (local.set $t1 (call $infer_type (local.get $cur_t)))
      (if (i32.eqz (local.get $t1)) (then (br $fail)))
      (local.set $lvl (call $ensure_sort (local.get $t1)))
      (if (i32.lt_s (local.get $lvl) (i32.const 0)) (then (br $fail)))
      (if (local.get $require_prop)
        (then
          (if (i32.eqz (call $level_is_zero (local.get $lvl)))
            (then
              (call $set_error (i32.const 3) (local.get $type) (local.get $lvl))
              (br $fail)
            )
          )
        )
      )

      ;; Instantiate inner value body and check against $cur_t in the EXACT SAME lctx!
      (if (call $chk_expr_loose_bvar (local.get $cur_v))
        (then
          (local.set $cur_v (call $r2_inst_rev_closed (local.get $cur_v) (local.get $sp_base) (local.get $n) (i32.const 0)))
          (if (i32.eqz (local.get $cur_v)) (then (br $fail)))
        )
      )
      (if (i32.eqz (call $chk_check_type (local.get $cur_v) (local.get $cur_t)))
        (then (br $fail))
      )

      (global.set $g_lctx_sp (local.get $lctx_base))
      (call $chk_lctx_restore (local.get $saved_ctx))
      (global.set $g_sp_b (local.get $sp_base))
      (return (i32.const 1))
    )

    ;; Error path
    (global.set $g_lctx_sp (local.get $lctx_base))
    (call $chk_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Declarations: $add_axiom, $add_def, $add_thm, $add_opaque
  ;; ---------------------------------------------------------------------------
  (func $add_axiom (param $name i32) (param $lparams_off i32) (param $lparams_len i32) (param $type i32) (result i32)
    (local $ty_ty i32)
    (local $id i32)
    (local $addr i32)
    (if (call $env_find (local.get $name))
      (then
        (call $set_error (i32.const 8) (local.get $name) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (i32.eqz (call $chk_is_closed (local.get $type))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_lparams_unique (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $type) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (local.set $ty_ty (call $infer_type (local.get $type)))
    (if (i32.eqz (local.get $ty_ty)) (then (return (i32.const 0))))
    (if (i32.lt_s (call $ensure_sort (local.get $ty_ty)) (i32.const 0)) (then (return (i32.const 0))))

    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (i32.const 1)) ;; kind = Axiom
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lparams_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lparams_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $type))

    (if (i32.eqz (call $env_insert (local.get $id))) (then (return (i32.const 0))))
    (if (i32.load (i32.const 0x3C))
      (then
        (i32.store (i32.const 0x3C) (i32.const 0))
        (call $bump_cache_epoch)
      )
    )
    (i32.const 1)
  )

  (func $add_def (param $name i32) (param $lparams_off i32) (param $lparams_len i32) (param $type i32) (param $val i32) (param $hints i32) (result i32)
    (local $ty_ty i32)
    (local $val_ty i32)
    (local $id i32)
    (local $addr i32)
    (if (call $env_find (local.get $name))
      (then
        (call $set_error (i32.const 8) (local.get $name) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (i32.eqz (call $chk_is_closed (local.get $type))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_is_closed (local.get $val))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_lparams_unique (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $type) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $val) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_verify_decl_pair (local.get $val) (local.get $type) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (i32.const 2)) ;; kind = Def
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lparams_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lparams_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $type))
    (i32.store (i32.add (local.get $addr) (i32.const 20)) (local.get $val))
    (i32.store (i32.add (local.get $addr) (i32.const 24)) (local.get $hints))

    (if (i32.eqz (call $env_insert (local.get $id))) (then (return (i32.const 0))))
    (if (i32.load (i32.const 0x3C))
      (then
        (i32.store (i32.const 0x3C) (i32.const 0))
        (call $bump_cache_epoch)
      )
    )
    (i32.const 1)
  )

  (func $add_thm (param $name i32) (param $lparams_off i32) (param $lparams_len i32) (param $type i32) (param $val i32) (result i32)
    (local $ty_ty i32)
    (local $lvl i32)
    (local $val_ty i32)
    (local $id i32)
    (local $addr i32)
    (if (call $env_find (local.get $name))
      (then
        (call $set_error (i32.const 8) (local.get $name) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (i32.eqz (call $chk_is_closed (local.get $type))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_is_closed (local.get $val))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_lparams_unique (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $type) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $val) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    ;; Theorem type must be a Prop (Sort 0) and value must match
    (if (i32.eqz (call $chk_verify_decl_pair (local.get $val) (local.get $type) (i32.const 1)))
      (then (return (i32.const 0)))
    )

    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (i32.const 3)) ;; kind = Thm
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lparams_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lparams_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $type))
    (i32.store (i32.add (local.get $addr) (i32.const 20)) (local.get $val))
    (i32.store (i32.add (local.get $addr) (i32.const 24)) (i32.const 0)) ;; hints = 0 (opaque)

    (if (i32.eqz (call $env_insert (local.get $id))) (then (return (i32.const 0))))
    (if (i32.load (i32.const 0x3C))
      (then
        (i32.store (i32.const 0x3C) (i32.const 0))
        (call $bump_cache_epoch)
      )
    )
    (i32.const 1)
  )

  (func $add_opaque (param $name i32) (param $lparams_off i32) (param $lparams_len i32) (param $type i32) (param $val i32) (result i32)
    (local $ty_ty i32)
    (local $val_ty i32)
    (local $id i32)
    (local $addr i32)
    (if (call $env_find (local.get $name))
      (then
        (call $set_error (i32.const 8) (local.get $name) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (i32.eqz (call $chk_is_closed (local.get $type))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_is_closed (local.get $val))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_lparams_unique (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $type) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $val) (local.get $lparams_off) (local.get $lparams_len))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_verify_decl_pair (local.get $val) (local.get $type) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (i32.const 4)) ;; kind = Opaque
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lparams_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lparams_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $type))
    (i32.store (i32.add (local.get $addr) (i32.const 20)) (local.get $val))
    (i32.store (i32.add (local.get $addr) (i32.const 24)) (i32.const 0))

    (if (i32.eqz (call $env_insert (local.get $id))) (then (return (i32.const 0))))
    (if (i32.load (i32.const 0x3C))
      (then
        (i32.store (i32.const 0x3C) (i32.const 0))
        (call $bump_cache_epoch)
      )
    )
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Quotients: $add_quot() -> i32
  ;; Registers Quot, Quot.mk, Quot.lift, Quot.ind (kind = 5)
  ;; ---------------------------------------------------------------------------
  (func $chk_insert_quot_decl (param $name i32) (param $lp_off i32) (param $lp_len i32) (param $ty i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (i32.const 5)) ;; kind = Quot
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lp_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lp_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $ty))
    (call $env_insert (local.get $id))
  )

  (func $add_quot (result i32)
    (local $n_quot i32)
    (local $n_mk i32)
    (local $n_lift i32)
    (local $n_ind i32)
    (local $n_eq i32)
    (local $n_u i32)
    (local $n_v i32)
    (local $l_u i32)
    (local $l_v i32)
    (local $lp_u i32)
    (local $lp_uv i32)
    (local $lv_u i32)
    (local $lv_v i32)
    (local $sort_u i32)
    (local $sort_v i32)
    (local $prop i32)
    (local $rel_ty i32)
    (local $c_quot_u i32)
    (local $c_mk_u i32)
    (local $c_eq_v i32)
    (local $t i32)
    (local $t2 i32)

    (if (global.get $g_quot_init) (then (return (i32.const 1))))

    ;; Names
    ;; "Quot" = 0x746F7551, "mk" = 0x00006B6D, "lift" = 0x7466696C, "ind" = 0x00646E69
    ;; "Eq" = 0x00007145, "u" = 0x00000075, "v" = 0x00000076
    (local.set $n_quot (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x746F7551) (i32.const 0) (i32.const 4)))
    (local.set $n_mk   (call $chk_mk_name_u32x2 (local.get $n_quot) (i32.const 0x00006B6D) (i32.const 0) (i32.const 2)))
    (local.set $n_lift (call $chk_mk_name_u32x2 (local.get $n_quot) (i32.const 0x7466696C) (i32.const 0) (i32.const 4)))
    (local.set $n_ind  (call $chk_mk_name_u32x2 (local.get $n_quot) (i32.const 0x00646E69) (i32.const 0) (i32.const 3)))
    (local.set $n_eq   (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x00007145) (i32.const 0) (i32.const 2)))
    (local.set $n_u    (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x00000075) (i32.const 0) (i32.const 1)))
    (local.set $n_v    (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x00000076) (i32.const 0) (i32.const 1)))

    (local.set $l_u (call $level_mk_param (local.get $n_u)))
    (local.set $l_v (call $level_mk_param (local.get $n_v)))

    ;; lparams arrays in Aux
    (local.set $lp_u (call $aux_alloc (i32.const 1)))
    (if (i32.eqz (local.get $lp_u)) (then (return (i32.const 0))))
    (i32.store (local.get $lp_u) (local.get $n_u))

    (local.set $lp_uv (call $aux_alloc (i32.const 2)))
    (if (i32.eqz (local.get $lp_uv)) (then (return (i32.const 0))))
    (i32.store (local.get $lp_uv) (local.get $n_u))
    (i32.store (i32.add (local.get $lp_uv) (i32.const 4)) (local.get $n_v))

    ;; level arg lists in Aux
    (local.set $lv_u (call $aux_alloc (i32.const 1)))
    (if (i32.eqz (local.get $lv_u)) (then (return (i32.const 0))))
    (i32.store (local.get $lv_u) (local.get $l_u))

    (local.set $lv_v (call $aux_alloc (i32.const 1)))
    (if (i32.eqz (local.get $lv_v)) (then (return (i32.const 0))))
    (i32.store (local.get $lv_v) (local.get $l_v))

    (local.set $sort_u (call $expr_mk_sort (local.get $l_u)))
    (local.set $sort_v (call $expr_mk_sort (local.get $l_v)))
    (local.set $prop   (call $expr_mk_sort (i32.const 0)))

    ;; rel_ty under (α : Sort u): BVar(0) -> BVar(1) -> Prop
    (local.set $rel_ty
      (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 0))
        (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 1)) (local.get $prop) (i32.const 0))
        (i32.const 0)))

    (local.set $c_quot_u (call $expr_mk_const (local.get $n_quot) (local.get $lv_u) (i32.const 1)))
    (local.set $c_mk_u   (call $expr_mk_const (local.get $n_mk) (local.get $lv_u) (i32.const 1)))
    (local.set $c_eq_v   (call $expr_mk_const (local.get $n_eq) (local.get $lv_v) (i32.const 1)))

    ;; 1. Quot.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> Sort u
    (local.set $t
      (call $expr_mk_forall (i32.const 0) (local.get $sort_u)
        (call $expr_mk_forall (i32.const 0) (local.get $rel_ty) (local.get $sort_u) (i32.const 0))
        (i32.const 1)))
    (if (i32.eqz (call $chk_insert_quot_decl (local.get $n_quot) (local.get $lp_u) (i32.const 1) (local.get $t)))
      (then (return (i32.const 0)))
    )

    ;; 2. Quot.mk.{u} : {α : Sort u} -> (r : α -> α -> Prop) -> α -> Quot.{u} α r
    ;; Under α, r, a: α=2, r=1, a=0
    (local.set $t
      (call $expr_mk_app
        (call $expr_mk_app (local.get $c_quot_u) (call $expr_mk_bvar (i32.const 2)))
        (call $expr_mk_bvar (i32.const 1))))
    (local.set $t
      (call $expr_mk_forall (i32.const 0) (local.get $sort_u)
        (call $expr_mk_forall (i32.const 0) (local.get $rel_ty)
          (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 1)) (local.get $t) (i32.const 0))
          (i32.const 0))
        (i32.const 1)))
    (if (i32.eqz (call $chk_insert_quot_decl (local.get $n_mk) (local.get $lp_u) (i32.const 1) (local.get $t)))
      (then (return (i32.const 0)))
    )

    ;; 3. Quot.lift.{u, v} : {α : Sort u} -> {r : α -> α -> Prop} -> {β : Sort v}
    ;;    -> (f : α -> β) -> (∀ a b, r a b -> Eq.{v} β (f a) (f b)) -> Quot.{u} α r -> β
    ;; Under α, r, β, f, a, b, hab: α=6, r=5, β=4, f=3, a=2, b=1, hab=0
    (local.set $t2
      (call $expr_mk_app
        (call $expr_mk_app
          (call $expr_mk_app (local.get $c_eq_v) (call $expr_mk_bvar (i32.const 4)))
          (call $expr_mk_app (call $expr_mk_bvar (i32.const 3)) (call $expr_mk_bvar (i32.const 2))))
        (call $expr_mk_app (call $expr_mk_bvar (i32.const 3)) (call $expr_mk_bvar (i32.const 1)))))
    ;; hab : r a b (under α, r, β, f, a, b: r=4, a=1, b=0)
    (local.set $t2
      (call $expr_mk_forall (i32.const 0)
        (call $expr_mk_app (call $expr_mk_app (call $expr_mk_bvar (i32.const 4)) (call $expr_mk_bvar (i32.const 1))) (call $expr_mk_bvar (i32.const 0)))
        (local.get $t2)
        (i32.const 0)))
    ;; b : α (under α, r, β, f, a: α=4), a : α (under α, r, β, f: α=3)
    (local.set $t2
      (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 3))
        (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 4)) (local.get $t2) (i32.const 0))
        (i32.const 0)))
    ;; q : Quot.{u} α r -> β (under α, r, β, f, h: α=4, r=3; under q: β=3)
    (local.set $t
      (call $expr_mk_forall (i32.const 0)
        (call $expr_mk_app (call $expr_mk_app (local.get $c_quot_u) (call $expr_mk_bvar (i32.const 4))) (call $expr_mk_bvar (i32.const 3)))
        (call $expr_mk_bvar (i32.const 3))
        (i32.const 0)))
    ;; Wrap h, f, β, r, α
    (local.set $t
      (call $expr_mk_forall (i32.const 0) (local.get $sort_u)
        (call $expr_mk_forall (i32.const 0) (local.get $rel_ty)
          (call $expr_mk_forall (i32.const 0) (local.get $sort_v)
            ;; f : α -> β (under α, r, β: α=2, under x: β=1)
            (call $expr_mk_forall (i32.const 0)
              (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 2)) (call $expr_mk_bvar (i32.const 1)) (i32.const 0))
              (call $expr_mk_forall (i32.const 0) (local.get $t2) (local.get $t) (i32.const 0))
              (i32.const 0))
            (i32.const 1))
          (i32.const 1))
        (i32.const 1)))
    (if (i32.eqz (call $chk_insert_quot_decl (local.get $n_lift) (local.get $lp_uv) (i32.const 2) (local.get $t)))
      (then (return (i32.const 0)))
    )

    ;; 4. Quot.ind.{u} : {α : Sort u} -> {r : α -> α -> Prop} -> {β : Quot.{u} α r -> Prop}
    ;;    -> (∀ a : α, β (Quot.mk.{u} α r a)) -> ∀ q : Quot.{u} α r, β q
    ;; h_ty under α, r, β (α=2, r=1, β=0): ∀ a : α, β (Quot.mk.{u} α r a)
    ;; Under a: α=3, r=2, β=1, a=0
    (local.set $t2
      (call $expr_mk_forall (i32.const 0) (call $expr_mk_bvar (i32.const 2))
        (call $expr_mk_app (call $expr_mk_bvar (i32.const 1))
          (call $expr_mk_app
            (call $expr_mk_app
              (call $expr_mk_app (local.get $c_mk_u) (call $expr_mk_bvar (i32.const 3)))
              (call $expr_mk_bvar (i32.const 2)))
            (call $expr_mk_bvar (i32.const 0))))
        (i32.const 0)))
    ;; ∀ q : Quot.{u} α r, β q (under α, r, β, h: α=3, r=2; under q: β=2, q=0)
    (local.set $t
      (call $expr_mk_forall (i32.const 0)
        (call $expr_mk_app (call $expr_mk_app (local.get $c_quot_u) (call $expr_mk_bvar (i32.const 3))) (call $expr_mk_bvar (i32.const 2)))
        (call $expr_mk_app (call $expr_mk_bvar (i32.const 2)) (call $expr_mk_bvar (i32.const 0)))
        (i32.const 0)))
    ;; β_ty under α, r (α=1, r=0): Quot.{u} α r -> Prop
    (local.set $t
      (call $expr_mk_forall (i32.const 0) (local.get $sort_u)
        (call $expr_mk_forall (i32.const 0) (local.get $rel_ty)
          (call $expr_mk_forall (i32.const 0)
            (call $expr_mk_forall (i32.const 0)
              (call $expr_mk_app (call $expr_mk_app (local.get $c_quot_u) (call $expr_mk_bvar (i32.const 1))) (call $expr_mk_bvar (i32.const 0)))
              (local.get $prop)
              (i32.const 0))
            (call $expr_mk_forall (i32.const 0) (local.get $t2) (local.get $t) (i32.const 0))
            (i32.const 1))
          (i32.const 1))
        (i32.const 1)))
    (if (i32.eqz (call $chk_insert_quot_decl (local.get $n_ind) (local.get $lp_u) (i32.const 1) (local.get $t)))
      (then (return (i32.const 0)))
    )

    (global.set $g_quot_init (i32.const 1))
    (call $bump_cache_epoch)
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Inductive Positivity & Occurrence Helpers (Mutual + Nested Aware)
  ;; meta_ptr array: up to 64 * 64B entries (stride = 64 = shl 6):
  ;;   +0:  ind_name        +4:  num_indices     +8:  ind_lvl        +12: ind_decl_id
  ;;   +16: k_rule          +20: elim_to_prop    +24: ctor_base_idx  +28: rec_name
  ;;   +32: ind_type        +36: ctors_off       +40: num_ctors      +44: is_aux (0/1)
  ;;   +48: aux_app_fn      +52: aux_j_params    +56: aux_j_lvls_off +60: aux_j_lvls_len
  ;; ---------------------------------------------------------------------------
  ;; Returns index m in 0..num_inds-1 if $name == meta[m].ind_name (primary entries), else -1
  (func $chk_find_ind_idx (param $name i32) (param $meta_ptr i32) (param $num_inds i32) (result i32)
    (local $m i32)
    (local $meta_m i32)
    (local.set $m (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $m) (local.get $num_inds)))
        (local.set $meta_m (i32.add (local.get $meta_ptr) (i32.shl (local.get $m) (i32.const 6))))
        (if (i32.and
              (i32.eqz (i32.load (i32.add (local.get $meta_m) (i32.const 44))))
              (i32.eq (i32.load (local.get $meta_m)) (local.get $name)))
          (then (return (local.get $m)))
        )
        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const -1)
  )

  ;; Construct Name.str(parent, "rec_<n>") for nested inductive aux recursors (n >= 1)
  (func $chk_mk_rec_n_name (param $parent i32) (param $n i32) (result i32)
    (local $buf i32)
    (local $len i32)
    (local $str_off i32)
    (local.set $buf (global.get $g_sp_b))
    (if (i32.ge_u (local.get $buf) (i32.const 0x3BFFFFE0))
      (then
        (call $set_error (i32.const 13) (local.get $buf) (i32.const 0))
        (return (i32.const 0))
      )
    )
    ;; "rec_" = 0x5F636572
    (i32.store (local.get $buf) (i32.const 0x5F636572))
    (local.set $len (i32.const 4))
    (if (i32.lt_u (local.get $n) (i32.const 10))
      (then
        (i32.store8 (i32.add (local.get $buf) (i32.const 4)) (i32.add (i32.const 48) (local.get $n)))
        (local.set $len (i32.const 5))
      )
      (else
        (i32.store8 (i32.add (local.get $buf) (i32.const 4)) (i32.add (i32.const 48) (i32.div_u (local.get $n) (i32.const 10))))
        (i32.store8 (i32.add (local.get $buf) (i32.const 5)) (i32.add (i32.const 48) (i32.rem_u (local.get $n) (i32.const 10))))
        (local.set $len (i32.const 6))
      )
    )
    (local.set $str_off (call $str_intern (local.get $buf) (local.get $len)))
    (if (i32.eqz (local.get $str_off)) (then (return (i32.const 0))))
    (call $name_mk_str (local.get $parent) (local.get $str_off))
  )

  ;; Instantiate aux_app_fn (Lam p_0 .. Lam p_{P-1}, App(J, a...)) with sp_params[0..num_params-1].
  ;; If is_fvar_id == 1, sp_params holds fvar_ids; if 0, sp_params holds fvar ExprIds.
  (func $chk_inst_aux_app (param $aux_app_fn i32) (param $sp_params i32) (param $num_params i32) (param $is_fvar_id i32) (result i32)
    (local $cur i32)
    (local $i i32)
    (local $arg i32)
    (local.set $cur (local.get $aux_app_fn))
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $num_params)))
        (local.set $arg (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $i) (i32.const 2)))))
        (if (local.get $is_fvar_id)
          (then (local.set $arg (call $expr_mk_fvar (local.get $arg))))
        )
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (local.get $arg)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (local.get $cur)
  )

  ;; Returns 1 if any Const(ind_name_m, ...) in the mutual block occurs syntactically in $e
  (func $chk_occurs_any_ind (param $e i32) (param $meta_ptr i32) (param $num_inds i32) (result i32)
    (local $tag i32)
    (if (i32.eqz (local.get $e)) (then (return (i32.const 0))))
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    ;; Const
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (return (i32.ge_s (call $chk_find_ind_idx (call $chk_expr_a (local.get $e)) (local.get $meta_ptr) (local.get $num_inds)) (i32.const 0)))
      )
    )
    ;; App (a, b)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (if (call $chk_occurs_any_ind (call $chk_expr_a (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))
          (then (return (i32.const 1)))
        )
        (return (call $chk_occurs_any_ind (call $chk_expr_b (local.get $e)) (local.get $meta_ptr) (local.get $num_inds)))
      )
    )
    ;; Lam / ForallE (b = dom, c = body)
    (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
      (then
        (if (call $chk_occurs_any_ind (call $chk_expr_b (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))
          (then (return (i32.const 1)))
        )
        (return (call $chk_occurs_any_ind (call $chk_expr_c (local.get $e)) (local.get $meta_ptr) (local.get $num_inds)))
      )
    )
    ;; LetE (b = ty, c = val, d = body)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (if (call $chk_occurs_any_ind (call $chk_expr_b (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))
          (then (return (i32.const 1)))
        )
        (if (call $chk_occurs_any_ind (call $chk_expr_c (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))
          (then (return (i32.const 1)))
        )
        (return (call $chk_occurs_any_ind (call $chk_expr_d (local.get $e)) (local.get $meta_ptr) (local.get $num_inds)))
      )
    )
    ;; Proj (c = struct_expr)
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $chk_occurs_any_ind (call $chk_expr_c (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))))
    )
    ;; MData (a = inner)
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $chk_occurs_any_ind (call $chk_expr_a (local.get $e)) (local.get $meta_ptr) (local.get $num_inds))))
    )
    (i32.const 0)
  )

  ;; Register a nested inductive occurrence J.{us} arg_0..arg_{J_P-1} in meta_ptr[total_inds].
  ;; Returns 1 if valid (either already registered or newly added), 0 if invalid.
  (func $chk_register_nested_ind
    (param $head i32)
    (param $args_ptr i32)
    (param $n_args i32)
    (param $meta_ptr i32)
    (param $orig_num_inds i32)
    (param $total_inds_ptr i32)
    (param $param_fvars_ptr i32)
    (param $num_params i32)
    (result i32)

    (local $j_name i32)
    (local $j_decl_id i32)
    (local $j_addr i32)
    (local $j_lp_off i32)
    (local $j_lp_len i32)
    (local $j_type i32)
    (local $j_num_params i32)
    (local $j_num_indices i32)
    (local $j_num_ctors i32)
    (local $j_ctors_off i32)
    (local $us_off i32)
    (local $us_len i32)
    (local $i i32)
    (local $c i32)
    (local $m i32)
    (local $total_inds i32)
    (local $aux_app i32)
    (local $aux_app_fn i32)
    (local $fv_expr i32)
    (local $fv_id i32)
    (local $lctx_addr i32)
    (local $lctx_save i32)
    (local $cur i32)
    (local $cur_lvl i32)
    (local $j_lvl i32)
    (local $fvar i32)
    (local $aux_ind_type i32)
    (local $aux_ctors i32)
    (local $c_name i32)
    (local $c_ty i32)
    (local $meta_new i32)
    (local $rec_name i32)

    (local.set $j_name (call $chk_expr_a (local.get $head)))
    (local.set $us_off (call $chk_expr_b (local.get $head)))
    (local.set $us_len (call $chk_expr_c (local.get $head)))

    (local.set $j_decl_id (call $env_find (local.get $j_name)))
    (if (i32.eqz (local.get $j_decl_id)) (then (return (i32.const 0))))
    (local.set $j_addr (call $chk_decl_addr (local.get $j_decl_id)))
    ;; Must be an Induct decl (kind == 6)
    (if (i32.ne (i32.load (local.get $j_addr)) (i32.const 6)) (then (return (i32.const 0))))

    (local.set $j_lp_off      (i32.load (i32.add (local.get $j_addr) (i32.const 8))))
    (local.set $j_lp_len      (i32.load (i32.add (local.get $j_addr) (i32.const 12))))
    (local.set $j_type        (i32.load (i32.add (local.get $j_addr) (i32.const 16))))
    (local.set $j_num_params  (i32.load (i32.add (local.get $j_addr) (i32.const 24))))
    (local.set $j_num_indices (i32.load (i32.add (local.get $j_addr) (i32.const 28))))
    (local.set $j_num_ctors   (i32.load (i32.add (local.get $j_addr) (i32.const 32))))
    (local.set $j_ctors_off   (i32.load (i32.add (local.get $j_addr) (i32.const 36))))

    ;; Must supply exact level count and full params + indices
    (if (i32.ne (local.get $us_len) (local.get $j_lp_len)) (then (return (i32.const 0))))
    (if (i32.ne (local.get $n_args) (i32.add (local.get $j_num_params) (local.get $j_num_indices)))
      (then (return (i32.const 0)))
    )

    ;; Indices of J must NOT contain any primary inductive
    (local.set $i (local.get $j_num_params))
    (block $idx_ok
      (loop $idx_lp
        (br_if $idx_ok (i32.ge_u (local.get $i) (local.get $n_args)))
        (if (call $chk_occurs_any_ind
              (i32.load (i32.add (local.get $args_ptr) (i32.shl (local.get $i) (i32.const 2))))
              (local.get $meta_ptr)
              (local.get $orig_num_inds))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $idx_lp)
      )
    )

    ;; Build aux_app = App(Const(J, us), arg_0 .. arg_{j_num_params - 1})
    (local.set $aux_app (local.get $head))
    (local.set $i (i32.const 0))
    (block $aa_done
      (loop $aa_lp
        (br_if $aa_done (i32.ge_u (local.get $i) (local.get $j_num_params)))
        (local.set $aux_app
          (call $expr_mk_app
            (local.get $aux_app)
            (i32.load (i32.add (local.get $args_ptr) (i32.shl (local.get $i) (i32.const 2))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $aa_lp)
      )
    )

    ;; Abstract outer param_fvars[num_params-1 .. 0] into Lam -> aux_app_fn
    (local.set $aux_app_fn (local.get $aux_app))
    (local.set $i (local.get $num_params))
    (block $aaf_done
      (loop $aaf_lp
        (br_if $aaf_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_expr (i32.load (i32.add (local.get $param_fvars_ptr) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $fv_id (call $chk_expr_a (local.get $fv_expr)))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $aux_app_fn
          (call $expr_mk_lam
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $aux_app_fn) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (br $aaf_lp)
      )
    )

    ;; aux_app_fn MUST be closed (no FVars from constructor fields or local Pi binders!)
    (if (i32.and (call $chk_expr_flags (local.get $aux_app_fn)) (i32.const 1))
      (then (return (i32.const 0)))
    )

    ;; Check if already registered in meta[orig_num_inds .. total_inds - 1]
    (local.set $total_inds (i32.load (local.get $total_inds_ptr)))
    (local.set $m (local.get $orig_num_inds))
    (block $dup_done
      (loop $dup_lp
        (br_if $dup_done (i32.ge_u (local.get $m) (local.get $total_inds)))
        (local.set $meta_new (i32.add (local.get $meta_ptr) (i32.shl (local.get $m) (i32.const 6))))
        (if (i32.or
              (i32.eq (i32.load (i32.add (local.get $meta_new) (i32.const 48))) (local.get $aux_app_fn))
              (call $is_def_eq (i32.load (i32.add (local.get $meta_new) (i32.const 48))) (local.get $aux_app_fn)))
          (then (return (i32.const 1)))
        )
        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $dup_lp)
      )
    )

    ;; Capacity check (max 64 total inductives in a mutual+nested block)
    (if (i32.ge_u (local.get $total_inds) (i32.const 64)) (then (return (i32.const 0))))

    ;; Build aux_ind_type: subst J lparams -> us, instantiate J's j_num_params with arg_0..arg_{J_P-1}
    (local.set $cur (local.get $j_type))
    (if (local.get $j_lp_len)
      (then
        (local.set $cur (call $chk_subst_levels (local.get $cur) (local.get $j_lp_off) (local.get $us_off) (local.get $j_lp_len)))
      )
    )
    (local.set $i (i32.const 0))
    (block $jtp_done
      (loop $jtp_lp
        (br_if $jtp_done (i32.ge_u (local.get $i) (local.get $j_num_params)))
        (local.set $cur (call $whnf (local.get $cur)))
        (if (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)) (then (return (i32.const 0))))
        (local.set $cur
          (call $expr_instantiate1
            (call $chk_expr_c (local.get $cur))
            (i32.load (i32.add (local.get $args_ptr) (i32.shl (local.get $i) (i32.const 2))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $jtp_lp)
      )
    )

    ;; Extract j_lvl by walking j_num_indices binders on $cur
    (local.set $lctx_save (global.get $g_lctx_sp))
    (local.set $cur_lvl (local.get $cur))
    (local.set $i (i32.const 0))
    (block $jli_done
      (loop $jli_lp
        (br_if $jli_done (i32.ge_u (local.get $i) (local.get $j_num_indices)))
        (local.set $cur_lvl (call $whnf (local.get $cur_lvl)))
        (if (i32.ne (call $chk_expr_tag (local.get $cur_lvl)) (i32.const 6))
          (then
            (global.set $g_lctx_sp (local.get $lctx_save))
            (return (i32.const 0))
          )
        )
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur_lvl))
            (call $chk_expr_b (local.get $cur_lvl))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur_lvl))))
        (local.set $cur_lvl (call $expr_instantiate1 (call $chk_expr_c (local.get $cur_lvl)) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $jli_lp)
      )
    )
    (local.set $cur_lvl (call $whnf (local.get $cur_lvl)))
    (global.set $g_lctx_sp (local.get $lctx_save))
    (if (i32.ne (call $chk_expr_tag (local.get $cur_lvl)) (i32.const 2)) (then (return (i32.const 0))))
    (local.set $j_lvl (call $chk_expr_a (local.get $cur_lvl)))

    ;; Abstract outer param_fvars into ForallE around $cur -> aux_ind_type
    (local.set $aux_ind_type (local.get $cur))
    (local.set $i (local.get $num_params))
    (block $ait_done
      (loop $ait_lp
        (br_if $ait_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_expr (i32.load (i32.add (local.get $param_fvars_ptr) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $fv_id (call $chk_expr_a (local.get $fv_expr)))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $aux_ind_type
          (call $expr_mk_forall
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $aux_ind_type) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (br $ait_lp)
      )
    )

    ;; Build aux_ctors in Aux Arena (j_num_ctors * 2 u32s: [ctor_name, inst_ctor_type])
    (local.set $aux_ctors (i32.const 0))
    (if (local.get $j_num_ctors)
      (then
        (local.set $aux_ctors (call $aux_alloc (i32.shl (local.get $j_num_ctors) (i32.const 1))))
        (if (i32.eqz (local.get $aux_ctors)) (then (return (i32.const 0))))
        (local.set $c (i32.const 0))
        (block $ac_done
          (loop $ac_lp
            (br_if $ac_done (i32.ge_u (local.get $c) (local.get $j_num_ctors)))
            (local.set $c_name (i32.load (i32.add (local.get $j_ctors_off) (i32.shl (local.get $c) (i32.const 3)))))
            (local.set $c_ty   (i32.load (i32.add (i32.add (local.get $j_ctors_off) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4))))
            (if (local.get $j_lp_len)
              (then
                (local.set $c_ty (call $chk_subst_levels (local.get $c_ty) (local.get $j_lp_off) (local.get $us_off) (local.get $j_lp_len)))
              )
            )
            ;; Instantiate J's j_num_params binders with arg_0 .. arg_{j_num_params - 1}
            (local.set $i (i32.const 0))
            (block $acp_done
              (loop $acp_lp
                (br_if $acp_done (i32.ge_u (local.get $i) (local.get $j_num_params)))
                (local.set $c_ty (call $whnf (local.get $c_ty)))
                (if (i32.ne (call $chk_expr_tag (local.get $c_ty)) (i32.const 6)) (then (return (i32.const 0))))
                (local.set $c_ty
                  (call $expr_instantiate1
                    (call $chk_expr_c (local.get $c_ty))
                    (i32.load (i32.add (local.get $args_ptr) (i32.shl (local.get $i) (i32.const 2))))))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $acp_lp)
              )
            )
            ;; Abstract outer param_fvars into ForallE around c_ty
            (local.set $i (local.get $num_params))
            (block $aca_done
              (loop $aca_lp
                (br_if $aca_done (i32.eqz (local.get $i)))
                (local.set $i (i32.sub (local.get $i) (i32.const 1)))
                (local.set $fv_expr (i32.load (i32.add (local.get $param_fvars_ptr) (i32.shl (local.get $i) (i32.const 2)))))
                (local.set $fv_id (call $chk_expr_a (local.get $fv_expr)))
                (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
                (local.set $c_ty
                  (call $expr_mk_forall
                    (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                    (i32.load (local.get $lctx_addr))
                    (call $expr_abstract1 (local.get $c_ty) (local.get $fv_id))
                    (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
                (br $aca_lp)
              )
            )
            (i32.store (i32.add (local.get $aux_ctors) (i32.shl (local.get $c) (i32.const 3))) (local.get $c_name))
            (i32.store (i32.add (i32.add (local.get $aux_ctors) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4)) (local.get $c_ty))
            (local.set $c (i32.add (local.get $c) (i32.const 1)))
            (br $ac_lp)
          )
        )
      )
    )

    ;; rec_name = meta[0].ind_name.rec_<total_inds - orig_num_inds + 1>
    (local.set $rec_name
      (call $chk_mk_rec_n_name
        (i32.load (local.get $meta_ptr))
        (i32.add (i32.sub (local.get $total_inds) (local.get $orig_num_inds)) (i32.const 1))))
    (if (i32.eqz (local.get $rec_name)) (then (return (i32.const 0))))

    ;; Populate meta[total_inds]
    (local.set $meta_new (i32.add (local.get $meta_ptr) (i32.shl (local.get $total_inds) (i32.const 6))))
    (i32.store (local.get $meta_new) (local.get $j_name))
    (i32.store (i32.add (local.get $meta_new) (i32.const 4))  (local.get $j_num_indices))
    (i32.store (i32.add (local.get $meta_new) (i32.const 8))  (local.get $j_lvl))
    (i32.store (i32.add (local.get $meta_new) (i32.const 12)) (i32.const 0))
    (i32.store (i32.add (local.get $meta_new) (i32.const 16)) (i32.const 0))
    (i32.store (i32.add (local.get $meta_new) (i32.const 20)) (i32.const 0))
    (i32.store (i32.add (local.get $meta_new) (i32.const 24)) (i32.const 0))
    (i32.store (i32.add (local.get $meta_new) (i32.const 28)) (local.get $rec_name))
    (i32.store (i32.add (local.get $meta_new) (i32.const 32)) (local.get $aux_ind_type))
    (i32.store (i32.add (local.get $meta_new) (i32.const 36)) (local.get $aux_ctors))
    (i32.store (i32.add (local.get $meta_new) (i32.const 40)) (local.get $j_num_ctors))
    (i32.store (i32.add (local.get $meta_new) (i32.const 44)) (i32.const 1))
    (i32.store (i32.add (local.get $meta_new) (i32.const 48)) (local.get $aux_app_fn))
    (i32.store (i32.add (local.get $meta_new) (i32.const 52)) (local.get $j_num_params))
    (i32.store (i32.add (local.get $meta_new) (i32.const 56)) (local.get $us_off))
    (i32.store (i32.add (local.get $meta_new) (i32.const 60)) (local.get $us_len))

    (i32.store (local.get $total_inds_ptr) (i32.add (local.get $total_inds) (i32.const 1)))
    (i32.const 1)
  )

  ;; Mutual + Nested strict positivity check for a constructor field type $dom w.r.t. primary inductives.
  ;; If a valid nested inductive occurrence is found, registers it into meta_ptr[*total_inds_ptr].
  ;; Returns 1 if strictly positive, 0 otherwise.
  (func $chk_is_pos_arg_mutual
    (param $dom i32)
    (param $meta_ptr i32)
    (param $orig_num_inds i32)
    (param $total_inds_ptr i32)
    (param $param_fvars_ptr i32)
    (param $num_params i32)
    (result i32)

    (local $d i32)
    (local $fvar i32)
    (local $res i32)
    (local $sp_save i32)
    (local $head i32)
    (local $n_args i32)
    (local $i i32)
    (local $arg_i i32)

    (local.set $d (call $whnf (local.get $dom)))
    (if (i32.eqz (local.get $d)) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_occurs_any_ind (local.get $d) (local.get $meta_ptr) (local.get $orig_num_inds)))
      (then (return (i32.const 1)))
    )

    ;; ForallE: NONE of the mutual inductives may occur in domain (negative position!), recurse on body
    (if (i32.eq (call $chk_expr_tag (local.get $d)) (i32.const 6))
      (then
        (if (call $chk_occurs_any_ind (call $whnf (call $chk_expr_b (local.get $d))) (local.get $meta_ptr) (local.get $orig_num_inds))
          (then (return (i32.const 0)))
        )
        (if (call $chk_occurs_any_ind (call $chk_expr_b (local.get $d)) (local.get $meta_ptr) (local.get $orig_num_inds))
          (then (return (i32.const 0)))
        )
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $d))
            (call $chk_expr_b (local.get $d))
            (i32.const 0)
            (call $chk_expr_d (local.get $d))))
        (if (i32.eqz (local.get $fvar)) (then (return (i32.const 0))))
        (local.set $res
          (call $chk_is_pos_arg_mutual
            (call $expr_instantiate1 (call $chk_expr_c (local.get $d)) (call $expr_mk_fvar (local.get $fvar)))
            (local.get $meta_ptr)
            (local.get $orig_num_inds)
            (local.get $total_inds_ptr)
            (local.get $param_fvars_ptr)
            (local.get $num_params)))
        (call $lctx_pop)
        (return (local.get $res))
      )
    )

    ;; Otherwise, unwind App: either direct Const(I_m, ...) OR nested Const(J, us)
    (local.set $sp_save (global.get $g_sp_b))
    (local.set $head (call $chk_unwind_app (local.get $d)))
    (if (i32.eqz (local.get $head))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (return (i32.const 0))
      )
    )
    (local.set $n_args (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_save)) (i32.const 2)))
    (if (i32.ne (call $chk_expr_tag (local.get $head)) (i32.const 3))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (return (i32.const 0))
      )
    )

    ;; If head is NOT one of the primary inductives, try nested inductive registration
    (if (i32.lt_s (call $chk_find_ind_idx (call $chk_expr_a (local.get $head)) (local.get $meta_ptr) (local.get $orig_num_inds)) (i32.const 0))
      (then
        (local.set $res
          (call $chk_register_nested_ind
            (local.get $head)
            (local.get $sp_save)
            (local.get $n_args)
            (local.get $meta_ptr)
            (local.get $orig_num_inds)
            (local.get $total_inds_ptr)
            (local.get $param_fvars_ptr)
            (local.get $num_params)))
        (global.set $g_sp_b (local.get $sp_save))
        (return (local.get $res))
      )
    )

    (if (i32.lt_u (local.get $n_args) (local.get $num_params))
      (then
        (global.set $g_sp_b (local.get $sp_save))
        (return (i32.const 0))
      )
    )
    (local.set $i (i32.const 0))
    (block $args_ok
      (loop $args_lp
        (br_if $args_ok (i32.ge_u (local.get $i) (local.get $n_args)))
        (local.set $arg_i (i32.load (i32.add (local.get $sp_save) (i32.shl (local.get $i) (i32.const 2)))))
        (if (call $chk_occurs_any_ind (local.get $arg_i) (local.get $meta_ptr) (local.get $orig_num_inds))
          (then
            (global.set $g_sp_b (local.get $sp_save))
            (return (i32.const 0))
          )
        )
        ;; Check parameter match for i < num_params
        (if (i32.lt_u (local.get $i) (local.get $num_params))
          (then
            (if (i32.eqz
                  (call $is_def_eq
                    (local.get $arg_i)
                    (i32.load (i32.add (local.get $param_fvars_ptr) (i32.shl (local.get $i) (i32.const 2))))))
              (then
                (global.set $g_sp_b (local.get $sp_save))
                (return (i32.const 0))
              )
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $args_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_save))
    (i32.const 1)
  )

  ;; Helper: determine which inductive index r (0..num_inds-1, primary or aux) a recursive field targets, or -1
  (func $chk_field_rec_ind
    (param $f_ty i32)
    (param $meta_ptr i32)
    (param $num_inds i32)
    (param $sp_params i32)
    (param $num_params i32)
    (result i32)

    (local $lctx_save i32)
    (local $sp_save i32)
    (local $cur i32)
    (local $fvar i32)
    (local $head i32)
    (local $n_args i32)
    (local $res i32)
    (local $m i32)
    (local $meta_m i32)
    (local $j_params i32)
    (local $prefix i32)
    (local $i i32)
    (local $expected i32)

    (local.set $lctx_save (global.get $g_lctx_sp))
    (local.set $cur (local.get $f_ty))
    (block $u_done
      (loop $u_lp
        (local.set $cur (call $whnf (local.get $cur)))
        (br_if $u_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur))
            (call $chk_expr_b (local.get $cur))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur))))
        (if (i32.eqz (local.get $fvar))
          (then
            (global.set $g_lctx_sp (local.get $lctx_save))
            (return (i32.const -1))
          )
        )
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
        (br $u_lp)
      )
    )
    (local.set $sp_save (global.get $g_sp_b))
    (local.set $head (call $chk_unwind_app (local.get $cur)))
    (local.set $n_args (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_save)) (i32.const 2)))
    (local.set $res (i32.const -1))

    (if (i32.and (i32.ne (local.get $head) (i32.const 0)) (i32.eq (call $chk_expr_tag (local.get $head)) (i32.const 3)))
      (then
        ;; 1. Check primary inductives first
        (local.set $res (call $chk_find_ind_idx (call $chk_expr_a (local.get $head)) (local.get $meta_ptr) (local.get $num_inds)))
        ;; 2. If not primary, check aux (nested) inductives
        (if (i32.lt_s (local.get $res) (i32.const 0))
          (then
            (local.set $m (i32.const 0))
            (block $aux_done
              (loop $aux_lp
                (br_if $aux_done (i32.ge_u (local.get $m) (local.get $num_inds)))
                (local.set $meta_m (i32.add (local.get $meta_ptr) (i32.shl (local.get $m) (i32.const 6))))
                (if (i32.and
                      (i32.load (i32.add (local.get $meta_m) (i32.const 44)))
                      (i32.eq (i32.load (local.get $meta_m)) (call $chk_expr_a (local.get $head))))
                  (then
                    (local.set $j_params (i32.load (i32.add (local.get $meta_m) (i32.const 52))))
                    (if (i32.ge_u (local.get $n_args) (local.get $j_params))
                      (then
                        (local.set $prefix (local.get $head))
                        (local.set $i (i32.const 0))
                        (block $pf_done
                          (loop $pf_lp
                            (br_if $pf_done (i32.ge_u (local.get $i) (local.get $j_params)))
                            (local.set $prefix
                              (call $expr_mk_app
                                (local.get $prefix)
                                (i32.load (i32.add (local.get $sp_save) (i32.shl (local.get $i) (i32.const 2))))))
                            (local.set $i (i32.add (local.get $i) (i32.const 1)))
                            (br $pf_lp)
                          )
                        )
                        (local.set $expected
                          (call $chk_inst_aux_app
                            (i32.load (i32.add (local.get $meta_m) (i32.const 48)))
                            (local.get $sp_params)
                            (local.get $num_params)
                            (i32.const 1)))
                        (if (call $is_def_eq (local.get $prefix) (local.get $expected))
                          (then
                            (local.set $res (local.get $m))
                            (br $aux_done)
                          )
                        )
                      )
                    )
                  )
                )
                (local.set $m (i32.add (local.get $m) (i32.const 1)))
                (br $aux_lp)
              )
            )
          )
        )
      )
    )
    (global.set $g_sp_b (local.get $sp_save))
    (global.set $g_lctx_sp (local.get $lctx_save))
    (local.get $res)
  )

  ;; Helper: build I_r.rec.{rec_lvls} p_0..p_{P-1} motive_0..motive_{K-1} minor_0..minor_{C_tot-1}
  (func $chk_build_rec_prefix
    (param $rec_name i32)
    (param $rec_lvls_off i32)
    (param $rec_lp_len i32)
    (param $sp_params i32)
    (param $num_params i32)
    (param $sp_motives i32)
    (param $num_inds i32)
    (param $sp_minors i32)
    (param $total_ctors i32)
    (result i32)

    (local $res i32)
    (local $i i32)
    (local $fv_id i32)

    (local.set $res (call $expr_mk_const (local.get $rec_name) (local.get $rec_lvls_off) (local.get $rec_lp_len)))
    (local.set $i (i32.const 0))
    (block $p_done
      (loop $p_lp
        (br_if $p_done (i32.ge_u (local.get $i) (local.get $num_params)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $res (call $expr_mk_app (local.get $res) (call $expr_mk_fvar (local.get $fv_id))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $p_lp)
      )
    )
    (local.set $i (i32.const 0))
    (block $m_done
      (loop $m_lp
        (br_if $m_done (i32.ge_u (local.get $i) (local.get $num_inds)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $res (call $expr_mk_app (local.get $res) (call $expr_mk_fvar (local.get $fv_id))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $m_lp)
      )
    )
    (local.set $i (i32.const 0))
    (block $c_done
      (loop $c_lp
        (br_if $c_done (i32.ge_u (local.get $i) (local.get $total_ctors)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_minors) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $res (call $expr_mk_app (local.get $res) (call $expr_mk_fvar (local.get $fv_id))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $c_lp)
      )
    )
    (local.get $res)
  )

  ;; Helper: check if name $cand appears in Aux array [$arr_off .. $arr_off + $len*4]
  (func $chk_name_in_list (param $cand i32) (param $arr_off i32) (param $len i32) (result i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.eq (i32.load (i32.add (local.get $arr_off) (i32.shl (local.get $i) (i32.const 2)))) (local.get $cand))
          (then (return (i32.const 1)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 0)
  )

  ;; Helper: pick a fresh universe parameter name for recursor motive (u_1, u_2, ...)
  (func $chk_fresh_u_name (param $lparams_off i32) (param $lparams_len i32) (result i32)
    (local $cand i32)
    (local $n i32)
    ;; Try "u_1" first (0x00315F75)
    (local.set $cand (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x00315F75) (i32.const 0) (i32.const 3)))
    (if (i32.eqz (call $chk_name_in_list (local.get $cand) (local.get $lparams_off) (local.get $lparams_len)))
      (then (return (local.get $cand)))
    )
    ;; Try "u_2" .. "u_9"
    (local.set $n (i32.const 2))
    (block $done
      (loop $lp
        (br_if $done (i32.gt_u (local.get $n) (i32.const 9)))
        (local.set $cand
          (call $chk_mk_name_u32x2
            (i32.const 0)
            (i32.or (i32.const 0x00305F75) (i32.shl (local.get $n) (i32.const 16)))
            (i32.const 0)
            (i32.const 3)))
        (if (i32.eqz (call $chk_name_in_list (local.get $cand) (local.get $lparams_off) (local.get $lparams_len)))
          (then (return (local.get $cand)))
        )
        (local.set $n (i32.add (local.get $n) (i32.const 1)))
        (br $lp)
      )
    )
    ;; Fallback "u_m" (0x006D5F75)
    (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x006D5F75) (i32.const 0) (i32.const 3))
  )

  ;; Helper: build IH type for a recursive field $f_expr of type $f_ty (which may be a ForallE telescope)
  ;; Given $motive_expr, $num_params, $num_indices.
  (func $chk_build_ih_type (param $f_expr i32) (param $f_ty i32) (param $motive_expr i32) (param $num_params i32) (param $num_indices i32) (result i32)
    (local $cur i32)
    (local $sp_xs i32)
    (local $n_xs i32)
    (local $fvar i32)
    (local $f_applied i32)
    (local $sp_args i32)
    (local $head i32)
    (local $res i32)
    (local $i i32)
    (local $fv_id i32)
    (local $lctx_addr i32)

    (local.set $sp_xs (global.get $g_sp_b))
    (local.set $cur (local.get $f_ty))
    (local.set $f_applied (local.get $f_expr))

    ;; Unwind ForallE binders of f_ty
    (block $u_done
      (loop $u_lp
        (local.set $cur (call $whnf (local.get $cur)))
        (br_if $u_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur))
            (call $chk_expr_b (local.get $cur))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur))))
        (if (i32.eqz (call $chk_spb_push (local.get $fvar))) (then (return (i32.const 0))))
        (local.set $f_applied (call $expr_mk_app (local.get $f_applied) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
        (br $u_lp)
      )
    )
    (local.set $n_xs (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_xs)) (i32.const 2)))

    ;; $cur is now I p_0..p_{P-1} idx_0..idx_{M-1}
    (local.set $sp_args (global.get $g_sp_b))
    (local.set $head (call $chk_unwind_app (local.get $cur)))
    (local.set $res (local.get $motive_expr))
    (local.set $i (i32.const 0))
    (block $idx_done
      (loop $idx_lp
        (br_if $idx_done (i32.ge_u (local.get $i) (local.get $num_indices)))
        (local.set $res
          (call $expr_mk_app
            (local.get $res)
            (i32.load (i32.add (local.get $sp_args) (i32.shl (i32.add (local.get $num_params) (local.get $i)) (i32.const 2))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $idx_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_args))
    (local.set $res (call $expr_mk_app (local.get $res) (local.get $f_applied)))

    ;; Abstract x_{n_xs-1} .. x_0 into ForallE and pop lctx
    (local.set $i (local.get $n_xs))
    (block $abs_done
      (loop $abs_lp
        (br_if $abs_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_xs) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $res
          (call $expr_mk_forall
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $res) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (call $lctx_pop)
        (br $abs_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_xs))
    (local.get $res)
  )

  ;; Helper: build IH value (recursive call) for rhs_i of recursor rule
  ;; $rec_prefix is I.rec.{rec_lvls} p_0..p_{P-1} motive minor_0..minor_{C-1}
  (func $chk_build_ih_val (param $f_expr i32) (param $f_ty i32) (param $rec_prefix i32) (param $num_params i32) (param $num_indices i32) (result i32)
    (local $cur i32)
    (local $sp_xs i32)
    (local $n_xs i32)
    (local $fvar i32)
    (local $f_applied i32)
    (local $sp_args i32)
    (local $head i32)
    (local $res i32)
    (local $i i32)
    (local $fv_id i32)
    (local $lctx_addr i32)

    (local.set $sp_xs (global.get $g_sp_b))
    (local.set $cur (local.get $f_ty))
    (local.set $f_applied (local.get $f_expr))

    (block $u_done
      (loop $u_lp
        (local.set $cur (call $whnf (local.get $cur)))
        (br_if $u_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur))
            (call $chk_expr_b (local.get $cur))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur))))
        (if (i32.eqz (call $chk_spb_push (local.get $fvar))) (then (return (i32.const 0))))
        (local.set $f_applied (call $expr_mk_app (local.get $f_applied) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
        (br $u_lp)
      )
    )
    (local.set $n_xs (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_xs)) (i32.const 2)))

    (local.set $sp_args (global.get $g_sp_b))
    (local.set $head (call $chk_unwind_app (local.get $cur)))
    (local.set $res (local.get $rec_prefix))
    (local.set $i (i32.const 0))
    (block $idx_done
      (loop $idx_lp
        (br_if $idx_done (i32.ge_u (local.get $i) (local.get $num_indices)))
        (local.set $res
          (call $expr_mk_app
            (local.get $res)
            (i32.load (i32.add (local.get $sp_args) (i32.shl (i32.add (local.get $num_params) (local.get $i)) (i32.const 2))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $idx_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_args))
    (local.set $res (call $expr_mk_app (local.get $res) (local.get $f_applied)))

    ;; Abstract x_{n_xs-1} .. x_0 into Lam and pop lctx
    (local.set $i (local.get $n_xs))
    (block $abs_done
      (loop $abs_lp
        (br_if $abs_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_xs) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $res
          (call $expr_mk_lam
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $res) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (call $lctx_pop)
        (br $abs_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_xs))
    (local.get $res)
  )

  ;; Helper: build Recursor declaration (type + rules) for inductive $k in a mutual block and register it
  (func $chk_build_mutual_recursor
    (param $k i32)
    (param $lparams_off i32)
    (param $lparams_len i32)
    (param $num_params i32)
    (param $inds_off i32)
    (param $num_inds i32)
    (param $meta_ptr i32)
    (param $total_ctors i32)
    (param $elim_to_prop i32)
    (result i32)

    (local $meta_k i32)
    (local $ind_k_rec i32)
    (local $ind_name i32)
    (local $num_indices_k i32)
    (local $k_rule_k i32)
    (local $ctor_base_k i32)
    (local $rec_name i32)
    (local $ctors_off_k i32)
    (local $num_ctors_k i32)
    (local $rec_lp_len i32)
    (local $rec_lp_off i32)
    (local $motive_u_name i32)
    (local $motive_lvl i32)
    (local $ind_lvls_off i32)
    (local $rec_lvls_off i32)
    (local $rules_off i32)
    (local $sp_base i32)
    (local $lctx_base i32)
    (local $sp_params i32)
    (local $sp_motives i32)
    (local $sp_minors i32)
    (local $sp_idxs i32)
    (local $sp_fields i32)
    (local $sp_ihs i32)
    (local $sp_ret i32)
    (local $cur i32)
    (local $cur_after_params_k i32)
    (local $m i32)
    (local $c i32)
    (local $i i32)
    (local $j i32)
    (local $r i32)
    (local $minor_idx i32)
    (local $meta_m i32)
    (local $ind_m_rec i32)
    (local $ind_name_m i32)
    (local $num_indices_m i32)
    (local $ctors_off_m i32)
    (local $num_ctors_m i32)
    (local $motive_m_fvar i32)
    (local $fvar i32)
    (local $fv_id i32)
    (local $lctx_addr i32)
    (local $motive_ty i32)
    (local $ind_app i32)
    (local $t_fvar i32)
    (local $ctor_name i32)
    (local $ctor_ty i32)
    (local $ctor_app i32)
    (local $n_fields i32)
    (local $n_ihs i32)
    (local $minor_ty i32)
    (local $rec_ty i32)
    (local $rec_prefix_r i32)
    (local $rhs i32)
    (local $f_ty i32)
    (local $ih_ty i32)
    (local $ih_val i32)
    (local $rec_decl_id i32)
    (local $rec_addr i32)
    (local $head i32)
    (local $meta_r i32)
    (local $r_num_params i32)
    (local $ret_param_skip i32)
    (local $sp_aux i32)
    (local $n_aux_args i32)

    (local.set $meta_k (i32.add (local.get $meta_ptr) (i32.shl (local.get $k) (i32.const 6))))
    (local.set $ind_name      (i32.load (local.get $meta_k)))
    (local.set $num_indices_k (i32.load (i32.add (local.get $meta_k) (i32.const 4))))
    (local.set $k_rule_k      (i32.load (i32.add (local.get $meta_k) (i32.const 16))))
    (local.set $ctor_base_k   (i32.load (i32.add (local.get $meta_k) (i32.const 24))))
    (local.set $rec_name      (i32.load (i32.add (local.get $meta_k) (i32.const 28))))
    (local.set $ctors_off_k   (i32.load (i32.add (local.get $meta_k) (i32.const 36))))
    (local.set $num_ctors_k   (i32.load (i32.add (local.get $meta_k) (i32.const 40))))

    (if (call $env_find (local.get $rec_name))
      (then
        (call $set_error (i32.const 8) (local.get $rec_name) (i32.const 0))
        (return (i32.const 0))
      )
    )

    ;; Build rec_lparams & level arrays in Aux
    (if (local.get $elim_to_prop)
      (then
        (local.set $rec_lp_len (local.get $lparams_len))
        (local.set $rec_lp_off (local.get $lparams_off))
        (local.set $motive_lvl (i32.const 0))
      )
      (else
        (local.set $motive_u_name (call $chk_fresh_u_name (local.get $lparams_off) (local.get $lparams_len)))
        (local.set $motive_lvl (call $level_mk_param (local.get $motive_u_name)))
        (local.set $rec_lp_len (i32.add (local.get $lparams_len) (i32.const 1)))
        (local.set $rec_lp_off (call $aux_alloc (local.get $rec_lp_len)))
        (if (i32.eqz (local.get $rec_lp_off)) (then (return (i32.const 0))))
        (i32.store (local.get $rec_lp_off) (local.get $motive_u_name))
        (local.set $i (i32.const 0))
        (block $lp_done
          (loop $lp_copy
            (br_if $lp_done (i32.ge_u (local.get $i) (local.get $lparams_len)))
            (i32.store
              (i32.add (local.get $rec_lp_off) (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))
              (i32.load (i32.add (local.get $lparams_off) (i32.shl (local.get $i) (i32.const 2)))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp_copy)
          )
        )
      )
    )

    ;; ind_lvls_off = [Param(lparams[0]), ...]
    (local.set $ind_lvls_off (i32.const 0))
    (if (local.get $lparams_len)
      (then
        (local.set $ind_lvls_off (call $aux_alloc (local.get $lparams_len)))
        (if (i32.eqz (local.get $ind_lvls_off)) (then (return (i32.const 0))))
        (local.set $i (i32.const 0))
        (block $il_done
          (loop $il_lp
            (br_if $il_done (i32.ge_u (local.get $i) (local.get $lparams_len)))
            (i32.store
              (i32.add (local.get $ind_lvls_off) (i32.shl (local.get $i) (i32.const 2)))
              (call $level_mk_param (i32.load (i32.add (local.get $lparams_off) (i32.shl (local.get $i) (i32.const 2))))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $il_lp)
          )
        )
      )
    )

    ;; rec_lvls_off = [Param(rec_lparams[0]), ...]
    (local.set $rec_lvls_off (i32.const 0))
    (if (local.get $rec_lp_len)
      (then
        (local.set $rec_lvls_off (call $aux_alloc (local.get $rec_lp_len)))
        (if (i32.eqz (local.get $rec_lvls_off)) (then (return (i32.const 0))))
        (local.set $i (i32.const 0))
        (block $rl_done
          (loop $rl_lp
            (br_if $rl_done (i32.ge_u (local.get $i) (local.get $rec_lp_len)))
            (i32.store
              (i32.add (local.get $rec_lvls_off) (i32.shl (local.get $i) (i32.const 2)))
              (call $level_mk_param (i32.load (i32.add (local.get $rec_lp_off) (i32.shl (local.get $i) (i32.const 2))))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $rl_lp)
          )
        )
      )
    )

    ;; Allocate recursor rules array in Aux (num_ctors_k * 3 u32s)
    (local.set $rules_off (i32.const 0))
    (if (local.get $num_ctors_k)
      (then
        (local.set $rules_off (call $aux_alloc (i32.mul (local.get $num_ctors_k) (i32.const 3))))
        (if (i32.eqz (local.get $rules_off)) (then (return (i32.const 0))))
      )
    )

    (local.set $sp_base (global.get $g_sp_b))
    (local.set $lctx_base (global.get $g_lctx_sp))
    (local.set $sp_params (local.get $sp_base))

    ;; 1. Push param fvars from ind_type_0
    (local.set $cur (i32.load (i32.add (local.get $inds_off) (i32.const 4))))
    (local.set $i (i32.const 0))
    (block $p_done
      (loop $p_lp
        (br_if $p_done (i32.ge_u (local.get $i) (local.get $num_params)))
        (local.set $cur (call $whnf (local.get $cur)))
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur))
            (call $chk_expr_b (local.get $cur))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur))))
        (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
          (then
            (global.set $g_lctx_sp (local.get $lctx_base))
            (global.set $g_sp_b (local.get $sp_base))
            (return (i32.const 0))
          )
        )
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $p_lp)
      )
    )

    ;; 2. Reserve num_inds slots at sp_motives and build motive_ty_m for m = 0..num_inds-1
    (local.set $sp_motives (global.get $g_sp_b))
    (local.set $m (i32.const 0))
    (block $mres_done
      (loop $mres_lp
        (br_if $mres_done (i32.ge_u (local.get $m) (local.get $num_inds)))
        (if (i32.eqz (call $chk_spb_push (i32.const 0)))
          (then
            (global.set $g_lctx_sp (local.get $lctx_base))
            (global.set $g_sp_b (local.get $sp_base))
            (return (i32.const 0))
          )
        )
        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $mres_lp)
      )
    )

    (local.set $cur_after_params_k (i32.const 0))
    (local.set $m (i32.const 0))
    (block $bm_done
      (loop $bm_lp
        (br_if $bm_done (i32.ge_u (local.get $m) (local.get $num_inds)))
        (local.set $meta_m (i32.add (local.get $meta_ptr) (i32.shl (local.get $m) (i32.const 6))))
        (local.set $ind_name_m    (i32.load (local.get $meta_m)))
        (local.set $num_indices_m (i32.load (i32.add (local.get $meta_m) (i32.const 4))))

        ;; Instantiate params on ind_type_m (meta_m[+32]) and build ind_app
        (local.set $cur (i32.load (i32.add (local.get $meta_m) (i32.const 32))))
        (if (i32.load (i32.add (local.get $meta_m) (i32.const 44)))
          (then
            ;; Aux (nested) inductive: ind_app = aux_app_fn(p_0..p_{P-1})
            (local.set $ind_app
              (call $chk_inst_aux_app
                (i32.load (i32.add (local.get $meta_m) (i32.const 48)))
                (local.get $sp_params)
                (local.get $num_params)
                (i32.const 1)))
          )
          (else
            ;; Primary inductive: ind_app = Const(ind_name_m, ind_lvls) p_0..p_{P-1}
            (local.set $ind_app (call $expr_mk_const (local.get $ind_name_m) (local.get $ind_lvls_off) (local.get $lparams_len)))
          )
        )
        (local.set $i (i32.const 0))
        (block $mp_done
          (loop $mp_lp
            (br_if $mp_done (i32.ge_u (local.get $i) (local.get $num_params)))
            (local.set $cur (call $whnf (local.get $cur)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $i) (i32.const 2)))))
            (if (i32.eqz (i32.load (i32.add (local.get $meta_m) (i32.const 44))))
              (then
                (local.set $ind_app (call $expr_mk_app (local.get $ind_app) (call $expr_mk_fvar (local.get $fv_id))))
              )
            )
            (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fv_id))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $mp_lp)
          )
        )
        (if (i32.eq (local.get $m) (local.get $k))
          (then (local.set $cur_after_params_k (local.get $cur)))
        )

        ;; Push indices of I_m
        (local.set $sp_idxs (global.get $g_sp_b))
        (local.set $i (i32.const 0))
        (block $mi_done
          (loop $mi_lp
            (br_if $mi_done (i32.ge_u (local.get $i) (local.get $num_indices_m)))
            (local.set $cur (call $whnf (local.get $cur)))
            (local.set $fvar
              (call $lctx_push
                (call $chk_expr_a (local.get $cur))
                (call $chk_expr_b (local.get $cur))
                (i32.const 0)
                (call $chk_expr_d (local.get $cur))))
            (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
              (then
                (global.set $g_lctx_sp (local.get $lctx_base))
                (global.set $g_sp_b (local.get $sp_base))
                (return (i32.const 0))
              )
            )
            (local.set $ind_app (call $expr_mk_app (local.get $ind_app) (call $expr_mk_fvar (local.get $fvar))))
            (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $mi_lp)
          )
        )
        ;; t : I_m p... idx... -> Sort motive_lvl
        (local.set $motive_ty
          (call $expr_mk_forall (i32.const 0) (local.get $ind_app) (call $expr_mk_sort (local.get $motive_lvl)) (i32.const 0)))
        ;; Abstract idx_{M_m-1} .. idx_0 and pop them
        (local.set $i (local.get $num_indices_m))
        (block $ma_done
          (loop $ma_lp
            (br_if $ma_done (i32.eqz (local.get $i)))
            (local.set $i (i32.sub (local.get $i) (i32.const 1)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_idxs) (i32.shl (local.get $i) (i32.const 2)))))
            (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
            (local.set $motive_ty
              (call $expr_mk_forall
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                (i32.load (local.get $lctx_addr))
                (call $expr_abstract1 (local.get $motive_ty) (local.get $fv_id))
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
            (call $lctx_pop)
            (br $ma_lp)
          )
        )
        (global.set $g_sp_b (local.get $sp_idxs))

        ;; Push motive_m fvar (binfo = 1 implicit) and save in sp_motives[m]
        (local.set $fvar (call $lctx_push (i32.const 0) (local.get $motive_ty) (i32.const 0) (i32.const 1)))
        (i32.store (i32.add (local.get $sp_motives) (i32.shl (local.get $m) (i32.const 2))) (local.get $fvar))

        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $bm_lp)
      )
    )

    ;; 3. Build minor_ty for EVERY constructor across all m = 0..num_inds-1
    (local.set $sp_minors (global.get $g_sp_b))
    (local.set $i (i32.const 0))
    (block $mr_done
      (loop $mr_lp
        (br_if $mr_done (i32.ge_u (local.get $i) (local.get $total_ctors)))
        (if (i32.eqz (call $chk_spb_push (i32.const 0)))
          (then
            (global.set $g_lctx_sp (local.get $lctx_base))
            (global.set $g_sp_b (local.get $sp_base))
            (return (i32.const 0))
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $mr_lp)
      )
    )

    (local.set $minor_idx (i32.const 0))
    (local.set $m (i32.const 0))
    (block $all_m_done
      (loop $all_m_lp
        (br_if $all_m_done (i32.ge_u (local.get $m) (local.get $num_inds)))
        (local.set $meta_m (i32.add (local.get $meta_ptr) (i32.shl (local.get $m) (i32.const 6))))
        (local.set $num_indices_m (i32.load (i32.add (local.get $meta_m) (i32.const 4))))
        (local.set $ctors_off_m   (i32.load (i32.add (local.get $meta_m) (i32.const 36))))
        (local.set $num_ctors_m   (i32.load (i32.add (local.get $meta_m) (i32.const 40))))
        (local.set $motive_m_fvar (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $m) (i32.const 2)))))

        (local.set $c (i32.const 0))
        (block $cm_done
          (loop $cm_lp
            (br_if $cm_done (i32.ge_u (local.get $c) (local.get $num_ctors_m)))
            (local.set $ctor_name (i32.load (i32.add (local.get $ctors_off_m) (i32.shl (local.get $c) (i32.const 3)))))
            (local.set $ctor_ty   (i32.load (i32.add (i32.add (local.get $ctors_off_m) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4))))

            ;; Skip num_params binders by instantiating with param fvars, and build ctor_app prefix
            (local.set $cur (local.get $ctor_ty))
            (if (i32.load (i32.add (local.get $meta_m) (i32.const 44)))
              (then
                ;; Aux inductive: ctor_app = Const(ctor_name, aux_j_lvls) a_0..a_{J_P-1}
                (local.set $ctor_app
                  (call $expr_mk_const
                    (local.get $ctor_name)
                    (i32.load (i32.add (local.get $meta_m) (i32.const 56)))
                    (i32.load (i32.add (local.get $meta_m) (i32.const 60)))))
                (local.set $sp_aux (global.get $g_sp_b))
                (local.set $head
                  (call $chk_unwind_app
                    (call $chk_inst_aux_app
                      (i32.load (i32.add (local.get $meta_m) (i32.const 48)))
                      (local.get $sp_params)
                      (local.get $num_params)
                      (i32.const 1))))
                (local.set $n_aux_args (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_aux)) (i32.const 2)))
                (local.set $j (i32.const 0))
                (block $ca_done
                  (loop $ca_lp
                    (br_if $ca_done (i32.ge_u (local.get $j) (local.get $n_aux_args)))
                    (local.set $ctor_app
                      (call $expr_mk_app
                        (local.get $ctor_app)
                        (i32.load (i32.add (local.get $sp_aux) (i32.shl (local.get $j) (i32.const 2))))))
                    (local.set $j (i32.add (local.get $j) (i32.const 1)))
                    (br $ca_lp)
                  )
                )
                (global.set $g_sp_b (local.get $sp_aux))
                (local.set $ret_param_skip (i32.load (i32.add (local.get $meta_m) (i32.const 52))))
              )
              (else
                (local.set $ctor_app (call $expr_mk_const (local.get $ctor_name) (local.get $ind_lvls_off) (local.get $lparams_len)))
                (local.set $ret_param_skip (local.get $num_params))
              )
            )
            (local.set $j (i32.const 0))
            (block $cp_done
              (loop $cp_lp
                (br_if $cp_done (i32.ge_u (local.get $j) (local.get $num_params)))
                (local.set $cur (call $whnf (local.get $cur)))
                (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $j) (i32.const 2)))))
                (if (i32.eqz (i32.load (i32.add (local.get $meta_m) (i32.const 44))))
                  (then
                    (local.set $ctor_app (call $expr_mk_app (local.get $ctor_app) (call $expr_mk_fvar (local.get $fv_id))))
                  )
                )
                (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fv_id))))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $cp_lp)
              )
            )

            ;; Push all fields of ctor (m, c)
            (local.set $sp_fields (global.get $g_sp_b))
            (block $cf_done
              (loop $cf_lp
                (local.set $cur (call $whnf (local.get $cur)))
                (br_if $cf_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
                (local.set $fvar
                  (call $lctx_push
                    (call $chk_expr_a (local.get $cur))
                    (call $chk_expr_b (local.get $cur))
                    (i32.const 0)
                    (call $chk_expr_d (local.get $cur))))
                (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
                  (then
                    (global.set $g_lctx_sp (local.get $lctx_base))
                    (global.set $g_sp_b (local.get $sp_base))
                    (return (i32.const 0))
                  )
                )
                (local.set $ctor_app (call $expr_mk_app (local.get $ctor_app) (call $expr_mk_fvar (local.get $fvar))))
                (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
                (br $cf_lp)
              )
            )
            (local.set $n_fields (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_fields)) (i32.const 2)))

            ;; Push IH fvars for recursive fields (targeting any I_r in the mutual block!)
            (local.set $sp_ihs (global.get $g_sp_b))
            (local.set $j (i32.const 0))
            (block $cih_done
              (loop $cih_lp
                (br_if $cih_done (i32.ge_u (local.get $j) (local.get $n_fields)))
                (local.set $fv_id (i32.load (i32.add (local.get $sp_fields) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $f_ty (call $lctx_get_type (local.get $fv_id)))
                (local.set $r (call $chk_field_rec_ind (local.get $f_ty) (local.get $meta_ptr) (local.get $num_inds) (local.get $sp_params) (local.get $num_params)))
                (if (i32.ge_s (local.get $r) (i32.const 0))
                  (then
                    (local.set $meta_r (i32.add (local.get $meta_ptr) (i32.shl (local.get $r) (i32.const 6))))
                    (local.set $r_num_params
                      (select
                        (i32.load (i32.add (local.get $meta_r) (i32.const 52)))
                        (local.get $num_params)
                        (i32.load (i32.add (local.get $meta_r) (i32.const 44)))))
                    (local.set $ih_ty
                      (call $chk_build_ih_type
                        (call $expr_mk_fvar (local.get $fv_id))
                        (local.get $f_ty)
                        (call $expr_mk_fvar (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $r) (i32.const 2)))))
                        (local.get $r_num_params)
                        (i32.load (i32.add (local.get $meta_r) (i32.const 4)))))
                    (local.set $fvar (call $lctx_push (i32.const 0) (local.get $ih_ty) (i32.const 0) (i32.const 0)))
                    (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
                      (then
                        (global.set $g_lctx_sp (local.get $lctx_base))
                        (global.set $g_sp_b (local.get $sp_base))
                        (return (i32.const 0))
                      )
                    )
                  )
                )
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $cih_lp)
              )
            )
            (local.set $n_ihs (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_ihs)) (i32.const 2)))

            ;; Build minor return type: motive_m ret_idx_0 .. ret_idx_{M_m-1} ctor_app
            (local.set $sp_ret (global.get $g_sp_b))
            (local.set $head (call $chk_unwind_app (local.get $cur)))
            (local.set $minor_ty (call $expr_mk_fvar (local.get $motive_m_fvar)))
            (local.set $j (i32.const 0))
            (block $cri_done
              (loop $cri_lp
                (br_if $cri_done (i32.ge_u (local.get $j) (local.get $num_indices_m)))
                (local.set $minor_ty
                  (call $expr_mk_app
                    (local.get $minor_ty)
                    (i32.load (i32.add (local.get $sp_ret) (i32.shl (i32.add (local.get $ret_param_skip) (local.get $j)) (i32.const 2))))))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $cri_lp)
              )
            )
            (global.set $g_sp_b (local.get $sp_ret))
            (local.set $minor_ty (call $expr_mk_app (local.get $minor_ty) (local.get $ctor_app)))

            ;; Abstract IHs (reverse) and pop
            (local.set $j (local.get $n_ihs))
            (block $aih_done
              (loop $aih_lp
                (br_if $aih_done (i32.eqz (local.get $j)))
                (local.set $j (i32.sub (local.get $j) (i32.const 1)))
                (local.set $fv_id (i32.load (i32.add (local.get $sp_ihs) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
                (local.set $minor_ty
                  (call $expr_mk_forall
                    (i32.const 0)
                    (i32.load (local.get $lctx_addr))
                    (call $expr_abstract1 (local.get $minor_ty) (local.get $fv_id))
                    (i32.const 0)))
                (call $lctx_pop)
                (br $aih_lp)
              )
            )

            ;; Abstract fields (reverse) and pop
            (local.set $j (local.get $n_fields))
            (block $af_done
              (loop $af_lp
                (br_if $af_done (i32.eqz (local.get $j)))
                (local.set $j (i32.sub (local.get $j) (i32.const 1)))
                (local.set $fv_id (i32.load (i32.add (local.get $sp_fields) (i32.shl (local.get $j) (i32.const 2)))))
                (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
                (local.set $minor_ty
                  (call $expr_mk_forall
                    (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                    (i32.load (local.get $lctx_addr))
                    (call $expr_abstract1 (local.get $minor_ty) (local.get $fv_id))
                    (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
                (call $lctx_pop)
                (br $af_lp)
              )
            )
            (global.set $g_sp_b (local.get $sp_fields))

            ;; Push minor fvar and save in sp_minors[minor_idx]
            (local.set $fvar (call $lctx_push (local.get $ctor_name) (local.get $minor_ty) (i32.const 0) (i32.const 0)))
            (i32.store (i32.add (local.get $sp_minors) (i32.shl (local.get $minor_idx) (i32.const 2))) (local.get $fvar))
            (local.set $minor_idx (i32.add (local.get $minor_idx) (i32.const 1)))

            (local.set $c (i32.add (local.get $c) (i32.const 1)))
            (br $cm_lp)
          )
        )

        (local.set $m (i32.add (local.get $m) (i32.const 1)))
        (br $all_m_lp)
      )
    )

    ;; 4. Build recursor rule RHS for each ctor c = 0 .. num_ctors_k - 1 of inductive k
    (local.set $c (i32.const 0))
    (block $rr_done
      (loop $rr_lp
        (br_if $rr_done (i32.ge_u (local.get $c) (local.get $num_ctors_k)))
        (local.set $ctor_name (i32.load (i32.add (local.get $ctors_off_k) (i32.shl (local.get $c) (i32.const 3)))))
        (local.set $ctor_ty   (i32.load (i32.add (i32.add (local.get $ctors_off_k) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4))))

        ;; Instantiate params
        (local.set $cur (local.get $ctor_ty))
        (local.set $j (i32.const 0))
        (block $rrp_done
          (loop $rrp_lp
            (br_if $rrp_done (i32.ge_u (local.get $j) (local.get $num_params)))
            (local.set $cur (call $whnf (local.get $cur)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fv_id))))
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $rrp_lp)
          )
        )

        ;; Push fields; start rhs = FVar(sp_minors[ctor_base_k + c])
        (local.set $sp_fields (global.get $g_sp_b))
        (local.set $rhs
          (call $expr_mk_fvar
            (i32.load (i32.add (local.get $sp_minors) (i32.shl (i32.add (local.get $ctor_base_k) (local.get $c)) (i32.const 2))))))
        (block $rrf_done
          (loop $rrf_lp
            (local.set $cur (call $whnf (local.get $cur)))
            (br_if $rrf_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
            (local.set $fvar
              (call $lctx_push
                (call $chk_expr_a (local.get $cur))
                (call $chk_expr_b (local.get $cur))
                (i32.const 0)
                (call $chk_expr_d (local.get $cur))))
            (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
              (then
                (global.set $g_lctx_sp (local.get $lctx_base))
                (global.set $g_sp_b (local.get $sp_base))
                (return (i32.const 0))
              )
            )
            (local.set $rhs (call $expr_mk_app (local.get $rhs) (call $expr_mk_fvar (local.get $fvar))))
            (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
            (br $rrf_lp)
          )
        )
        (local.set $n_fields (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_fields)) (i32.const 2)))

        ;; Apply IH values for recursive fields (calling I_r.rec for target inductive r!)
        (local.set $j (i32.const 0))
        (block $rrih_done
          (loop $rrih_lp
            (br_if $rrih_done (i32.ge_u (local.get $j) (local.get $n_fields)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_fields) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $f_ty (call $lctx_get_type (local.get $fv_id)))
            (local.set $r (call $chk_field_rec_ind (local.get $f_ty) (local.get $meta_ptr) (local.get $num_inds) (local.get $sp_params) (local.get $num_params)))
            (if (i32.ge_s (local.get $r) (i32.const 0))
              (then
                (local.set $meta_r (i32.add (local.get $meta_ptr) (i32.shl (local.get $r) (i32.const 6))))
                (local.set $r_num_params
                  (select
                    (i32.load (i32.add (local.get $meta_r) (i32.const 52)))
                    (local.get $num_params)
                    (i32.load (i32.add (local.get $meta_r) (i32.const 44)))))
                (local.set $rec_prefix_r
                  (call $chk_build_rec_prefix
                    (i32.load (i32.add (local.get $meta_r) (i32.const 28)))
                    (local.get $rec_lvls_off)
                    (local.get $rec_lp_len)
                    (local.get $sp_params)
                    (local.get $num_params)
                    (local.get $sp_motives)
                    (local.get $num_inds)
                    (local.get $sp_minors)
                    (local.get $total_ctors)))
                (local.set $ih_val
                  (call $chk_build_ih_val
                    (call $expr_mk_fvar (local.get $fv_id))
                    (local.get $f_ty)
                    (local.get $rec_prefix_r)
                    (local.get $r_num_params)
                    (i32.load (i32.add (local.get $meta_r) (i32.const 4)))))
                (local.set $rhs (call $expr_mk_app (local.get $rhs) (local.get $ih_val)))
              )
            )
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $rrih_lp)
          )
        )

        ;; Abstract fields (reverse) into Lam and pop them
        (local.set $j (local.get $n_fields))
        (block $rraf_done
          (loop $rraf_lp
            (br_if $rraf_done (i32.eqz (local.get $j)))
            (local.set $j (i32.sub (local.get $j) (i32.const 1)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_fields) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
            (local.set $rhs
              (call $expr_mk_lam
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                (i32.load (local.get $lctx_addr))
                (call $expr_abstract1 (local.get $rhs) (local.get $fv_id))
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
            (call $lctx_pop)
            (br $rraf_lp)
          )
        )
        (global.set $g_sp_b (local.get $sp_fields))

        ;; Abstract minors, motives, params into Lam (without popping yet!)
        (local.set $j (local.get $total_ctors))
        (block $rram_done
          (loop $rram_lp
            (br_if $rram_done (i32.eqz (local.get $j)))
            (local.set $j (i32.sub (local.get $j) (i32.const 1)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_minors) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
            (local.set $rhs
              (call $expr_mk_lam
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                (i32.load (local.get $lctx_addr))
                (call $expr_abstract1 (local.get $rhs) (local.get $fv_id))
                (i32.const 0)))
            (br $rram_lp)
          )
        )
        (local.set $j (local.get $num_inds))
        (block $rramot_done
          (loop $rramot_lp
            (br_if $rramot_done (i32.eqz (local.get $j)))
            (local.set $j (i32.sub (local.get $j) (i32.const 1)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
            (local.set $rhs
              (call $expr_mk_lam
                (i32.const 0)
                (i32.load (local.get $lctx_addr))
                (call $expr_abstract1 (local.get $rhs) (local.get $fv_id))
                (i32.const 1)))
            (br $rramot_lp)
          )
        )
        (local.set $j (local.get $num_params))
        (block $rrap_done
          (loop $rrap_lp
            (br_if $rrap_done (i32.eqz (local.get $j)))
            (local.set $j (i32.sub (local.get $j) (i32.const 1)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $j) (i32.const 2)))))
            (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
            (local.set $rhs
              (call $expr_mk_lam
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
                (i32.load (local.get $lctx_addr))
                (call $expr_abstract1 (local.get $rhs) (local.get $fv_id))
                (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
            (br $rrap_lp)
          )
        )

        ;; Store rule [ctor_name, n_fields, rhs] at rules_off + c * 12
        (i32.store (i32.add (local.get $rules_off) (i32.mul (local.get $c) (i32.const 12))) (local.get $ctor_name))
        (i32.store (i32.add (i32.add (local.get $rules_off) (i32.mul (local.get $c) (i32.const 12))) (i32.const 4)) (local.get $n_fields))
        (i32.store (i32.add (i32.add (local.get $rules_off) (i32.mul (local.get $c) (i32.const 12))) (i32.const 8)) (local.get $rhs))

        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $rr_lp)
      )
    )

    ;; 5. Build full rec_ty: ∀ p... motive_0..motive_{K-1} minor_0..minor_{C_tot-1} idx... (t : I_k p... idx...), motive_k idx... t
    (local.set $sp_idxs (global.get $g_sp_b))
    (local.set $cur (local.get $cur_after_params_k))
    (if (i32.load (i32.add (local.get $meta_k) (i32.const 44)))
      (then
        (local.set $ind_app
          (call $chk_inst_aux_app
            (i32.load (i32.add (local.get $meta_k) (i32.const 48)))
            (local.get $sp_params)
            (local.get $num_params)
            (i32.const 1)))
      )
      (else
        (local.set $ind_app (call $expr_mk_const (local.get $ind_name) (local.get $ind_lvls_off) (local.get $lparams_len)))
        (local.set $i (i32.const 0))
        (block $rpa_done
          (loop $rpa_lp
            (br_if $rpa_done (i32.ge_u (local.get $i) (local.get $num_params)))
            (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $i) (i32.const 2)))))
            (local.set $ind_app (call $expr_mk_app (local.get $ind_app) (call $expr_mk_fvar (local.get $fv_id))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $rpa_lp)
          )
        )
      )
    )
    (local.set $rec_ty
      (call $expr_mk_fvar (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $k) (i32.const 2))))))
    (local.set $i (i32.const 0))
    (block $ri_done
      (loop $ri_lp
        (br_if $ri_done (i32.ge_u (local.get $i) (local.get $num_indices_k)))
        (local.set $cur (call $whnf (local.get $cur)))
        (local.set $fvar
          (call $lctx_push
            (call $chk_expr_a (local.get $cur))
            (call $chk_expr_b (local.get $cur))
            (i32.const 0)
            (call $chk_expr_d (local.get $cur))))
        (if (i32.eqz (call $chk_spb_push (local.get $fvar)))
          (then
            (global.set $g_lctx_sp (local.get $lctx_base))
            (global.set $g_sp_b (local.get $sp_base))
            (return (i32.const 0))
          )
        )
        (local.set $ind_app (call $expr_mk_app (local.get $ind_app) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $rec_ty (call $expr_mk_app (local.get $rec_ty) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $ri_lp)
      )
    )
    ;; t : I_k p... idx...
    (local.set $t_fvar (call $lctx_push (i32.const 0) (local.get $ind_app) (i32.const 0) (i32.const 0)))
    (local.set $rec_ty (call $expr_mk_app (local.get $rec_ty) (call $expr_mk_fvar (local.get $t_fvar))))
    (local.set $rec_ty
      (call $expr_mk_forall (i32.const 0) (local.get $ind_app) (call $expr_abstract1 (local.get $rec_ty) (local.get $t_fvar)) (i32.const 0)))
    (call $lctx_pop)

    ;; Abstract indices (reverse) and pop
    (local.set $i (local.get $num_indices_k))
    (block $rai_done
      (loop $rai_lp
        (br_if $rai_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_idxs) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $rec_ty
          (call $expr_mk_forall
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $rec_ty) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (call $lctx_pop)
        (br $rai_lp)
      )
    )

    ;; Abstract minors (reverse) and pop
    (local.set $i (local.get $total_ctors))
    (block $ram_done
      (loop $ram_lp
        (br_if $ram_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_minors) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $rec_ty
          (call $expr_mk_forall
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $rec_ty) (local.get $fv_id))
            (i32.const 0)))
        (call $lctx_pop)
        (br $ram_lp)
      )
    )

    ;; Abstract motives (reverse) and pop
    (local.set $i (local.get $num_inds))
    (block $ramot_done
      (loop $ramot_lp
        (br_if $ramot_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_motives) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $rec_ty
          (call $expr_mk_forall
            (i32.const 0)
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $rec_ty) (local.get $fv_id))
            (i32.const 1)))
        (call $lctx_pop)
        (br $ramot_lp)
      )
    )

    ;; Abstract params (reverse) and pop
    (local.set $i (local.get $num_params))
    (block $rap_done
      (loop $rap_lp
        (br_if $rap_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (local.set $fv_id (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $lctx_addr (i32.add (i32.const 0x39000000) (i32.shl (local.get $fv_id) (i32.const 4))))
        (local.set $rec_ty
          (call $expr_mk_forall
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 8)))
            (i32.load (local.get $lctx_addr))
            (call $expr_abstract1 (local.get $rec_ty) (local.get $fv_id))
            (i32.load (i32.add (local.get $lctx_addr) (i32.const 12)))))
        (call $lctx_pop)
        (br $rap_lp)
      )
    )
    (global.set $g_sp_b (local.get $sp_base))

    ;; Register Rec decl (kind = 8)
    (local.set $rec_decl_id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $rec_decl_id)) (then (return (i32.const 0))))
    (local.set $rec_addr (call $chk_decl_addr (local.get $rec_decl_id)))
    (i32.store (local.get $rec_addr) (i32.const 8)) ;; kind = Rec
    (i32.store (i32.add (local.get $rec_addr) (i32.const 4)) (local.get $rec_name))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 8)) (local.get $rec_lp_off))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 12)) (local.get $rec_lp_len))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 16)) (local.get $rec_ty))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 20)) (local.get $ind_name))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 24)) (local.get $num_params))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 28)) (local.get $num_indices_k))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 32)) (local.get $num_inds))     ;; num_motives
    (i32.store (i32.add (local.get $rec_addr) (i32.const 36)) (local.get $total_ctors))  ;; num_minors
    (i32.store (i32.add (local.get $rec_addr) (i32.const 40)) (local.get $rules_off))
    (i32.store (i32.add (local.get $rec_addr) (i32.const 44)) (local.get $num_ctors_k))  ;; num_rules
    (i32.store (i32.add (local.get $rec_addr) (i32.const 48)) (local.get $k_rule_k))

    (call $env_insert (local.get $rec_decl_id))
  )

  ;; ---------------------------------------------------------------------------
  ;; $add_mutual_inductive(lparams_off, lparams_len, num_params, inds_off, num_inds, is_rec) -> i32
  ;; inds_off points to num_inds 16-byte records [ind_name, ind_type, ctors_off, num_ctors].
  ;; ---------------------------------------------------------------------------
  (func $add_mutual_inductive
    (param $lparams_off i32)
    (param $lparams_len i32)
    (param $num_params i32)
    (param $inds_off i32)
    (param $num_inds i32)
    (param $is_rec i32)
    (result i32)

    (local $saved_decl_cnt i32)
    (local $saved_lctx_sp i32)
    (local $saved_sp_b i32)
    (local $sp_meta i32)
    (local $sp_after_meta i32)
    (local $k i32)
    (local $c i32)
    (local $j i32)
    (local $idx i32)
    (local $ind_rec i32)
    (local $meta_k i32)
    (local $ind_name i32)
    (local $ind_type i32)
    (local $ctors_off i32)
    (local $num_ctors i32)
    (local $rec_name i32)
    (local $ty_ty i32)
    (local $cur i32)
    (local $cur0 i32)
    (local $total_binders i32)
    (local $num_indices i32)
    (local $ind_lvl i32)
    (local $ind_is_prop i32)
    (local $ind_may_be_prop i32)
    (local $any_ind_is_prop i32)
    (local $total_ctors i32)
    (local $ind_decl_id i32)
    (local $ind_addr i32)
    (local $inserted_inds i32)
    (local $inserted_ctors_total i32)
    (local $inserted_recs i32)
    (local $ctor_name i32)
    (local $ctor_type i32)
    (local $ctor_decl_id i32)
    (local $ctor_addr i32)
    (local $fvar i32)
    (local $fv_id i32)
    (local $fv_expr i32)
    (local $sp_params i32)
    (local $sp_fields i32)
    (local $sp_ret i32)
    (local $num_fields i32)
    (local $ctor0_fields i32)
    (local $dom i32)
    (local $dom_lvl i32)
    (local $head i32)
    (local $n_ret i32)
    (local $subsingleton_ok i32)
    (local $in_ret_idx i32)
    (local $k_rule i32)
    (local $elim_to_prop i32)
    (local $rb_rem i32)
    (local $total_inds_ptr i32)
    (local $total_inds i32)

    (if (i32.or (i32.eqz (local.get $num_inds)) (i32.gt_u (local.get $num_inds) (i32.const 64)))
      (then
        (call $set_error (i32.const 9) (local.get $num_inds) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (if (i32.eqz (call $chk_lparams_unique (local.get $lparams_off) (local.get $lparams_len)))
      (then (return (i32.const 0)))
    )

    (local.set $saved_decl_cnt (global.get $g_decl_cnt))
    (local.set $saved_lctx_sp (global.get $g_lctx_sp))
    (local.set $saved_sp_b (global.get $g_sp_b))
    (local.set $total_inds_ptr (local.get $saved_sp_b))
    (local.set $sp_meta (i32.add (local.get $saved_sp_b) (i32.const 4)))
    (local.set $sp_after_meta (i32.add (local.get $sp_meta) (i32.const 4096)))
    (if (i32.gt_u (local.get $sp_after_meta) (i32.const 0x3BFFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $num_inds) (i32.const 0))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $total_inds_ptr) (local.get $num_inds))
    (global.set $g_sp_b (local.get $sp_after_meta))

    (local.set $inserted_inds (i32.const 0))
    (local.set $inserted_ctors_total (i32.const 0))
    (local.set $inserted_recs (i32.const 0))
    (local.set $total_ctors (i32.const 0))
    (local.set $any_ind_is_prop (i32.const 0))

    (block $rollback
      ;; (a) Validate every inductive type in the mutual block
      (local.set $k (i32.const 0))
      (block $val_done
        (loop $val_lp
          (br_if $val_done (i32.ge_u (local.get $k) (local.get $num_inds)))
          (local.set $ind_rec (i32.add (local.get $inds_off) (i32.shl (local.get $k) (i32.const 4))))
          (local.set $meta_k  (i32.add (local.get $sp_meta)  (i32.shl (local.get $k) (i32.const 6))))
          (local.set $ind_name  (i32.load (local.get $ind_rec)))
          (local.set $ind_type  (i32.load (i32.add (local.get $ind_rec) (i32.const 4))))
          (local.set $ctors_off (i32.load (i32.add (local.get $ind_rec) (i32.const 8))))
          (local.set $num_ctors (i32.load (i32.add (local.get $ind_rec) (i32.const 12))))

          (if (call $env_find (local.get $ind_name))
            (then
              (call $set_error (i32.const 8) (local.get $ind_name) (i32.const 0))
              (br $rollback)
            )
          )
          (if (i32.eqz (call $chk_is_closed (local.get $ind_type))) (then (br $rollback)))
          (if (i32.eqz (call $chk_expr_lparams_ok (local.get $ind_type) (local.get $lparams_off) (local.get $lparams_len))) (then (br $rollback)))
          (local.set $ty_ty (call $infer_type (local.get $ind_type)))
          (if (i32.eqz (local.get $ty_ty)) (then (br $rollback)))
          (if (i32.lt_s (call $ensure_sort (local.get $ty_ty)) (i32.const 0)) (then (br $rollback)))

          ;; Walk inductive type telescope
          (local.set $cur (local.get $ind_type))
          (local.set $total_binders (i32.const 0))
          (block $it_done
            (loop $it_lp
              (local.set $cur (call $whnf (local.get $cur)))
              (br_if $it_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
              (local.set $fvar
                (call $lctx_push
                  (call $chk_expr_a (local.get $cur))
                  (call $chk_expr_b (local.get $cur))
                  (i32.const 0)
                  (call $chk_expr_d (local.get $cur))))
              (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
              (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
              (local.set $total_binders (i32.add (local.get $total_binders) (i32.const 1)))
              (br $it_lp)
            )
          )
          (global.set $g_lctx_sp (local.get $saved_lctx_sp))

          ;; Must end in Sort(ind_lvl) and have total_binders >= num_params
          (if (i32.or
                (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 2))
                (i32.lt_u (local.get $total_binders) (local.get $num_params)))
            (then
              (call $set_error (i32.const 9) (local.get $ind_name) (local.get $cur))
              (br $rollback)
            )
          )
          (local.set $ind_lvl (call $chk_expr_a (local.get $cur)))
          (local.set $num_indices (i32.sub (local.get $total_binders) (local.get $num_params)))
          (if (i32.eqz (call $level_is_nonzero (local.get $ind_lvl)))
            (then (local.set $any_ind_is_prop (i32.const 1)))
          )

          ;; rec_name = ind_name.rec ("rec" = 0x00636572)
          (local.set $rec_name (call $chk_mk_name_u32x2 (local.get $ind_name) (i32.const 0x00636572) (i32.const 0) (i32.const 3)))
          (if (i32.eqz (local.get $rec_name)) (then (br $rollback)))

          ;; Store meta[k] (64B stride)
          (i32.store (local.get $meta_k) (local.get $ind_name))
          (i32.store (i32.add (local.get $meta_k) (i32.const 4))  (local.get $num_indices))
          (i32.store (i32.add (local.get $meta_k) (i32.const 8))  (local.get $ind_lvl))
          (i32.store (i32.add (local.get $meta_k) (i32.const 12)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 16)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 20)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 24)) (local.get $total_ctors))
          (i32.store (i32.add (local.get $meta_k) (i32.const 28)) (local.get $rec_name))
          (i32.store (i32.add (local.get $meta_k) (i32.const 32)) (local.get $ind_type))
          (i32.store (i32.add (local.get $meta_k) (i32.const 36)) (local.get $ctors_off))
          (i32.store (i32.add (local.get $meta_k) (i32.const 40)) (local.get $num_ctors))
          (i32.store (i32.add (local.get $meta_k) (i32.const 44)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 48)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 52)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 56)) (i32.const 0))
          (i32.store (i32.add (local.get $meta_k) (i32.const 60)) (i32.const 0))

          (local.set $total_ctors (i32.add (local.get $total_ctors) (local.get $num_ctors)))

          ;; Check matching param types with ind_type_0 if k > 0 and num_params > 0
          (if (i32.and (i32.ne (local.get $k) (i32.const 0)) (i32.ne (local.get $num_params) (i32.const 0)))
            (then
              (local.set $cur0 (i32.load (i32.add (local.get $inds_off) (i32.const 4))))
              (local.set $cur (local.get $ind_type))
              (local.set $j (i32.const 0))
              (block $pm_done
                (loop $pm_lp
                  (br_if $pm_done (i32.ge_u (local.get $j) (local.get $num_params)))
                  (local.set $cur0 (call $whnf (local.get $cur0)))
                  (local.set $cur  (call $whnf (local.get $cur)))
                  (if (i32.eqz (call $is_def_eq (call $chk_expr_b (local.get $cur0)) (call $chk_expr_b (local.get $cur))))
                    (then
                      (call $set_error (i32.const 9) (local.get $ind_name) (local.get $j))
                      (br $rollback)
                    )
                  )
                  (local.set $fvar
                    (call $lctx_push
                      (call $chk_expr_a (local.get $cur0))
                      (call $chk_expr_b (local.get $cur0))
                      (i32.const 0)
                      (call $chk_expr_d (local.get $cur0))))
                  (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
                  (local.set $fv_expr (call $expr_mk_fvar (local.get $fvar)))
                  (local.set $cur0 (call $expr_instantiate1 (call $chk_expr_c (local.get $cur0)) (local.get $fv_expr)))
                  (local.set $cur  (call $expr_instantiate1 (call $chk_expr_c (local.get $cur))  (local.get $fv_expr)))
                  (local.set $j (i32.add (local.get $j) (i32.const 1)))
                  (br $pm_lp)
                )
              )
              (global.set $g_lctx_sp (local.get $saved_lctx_sp))
            )
          )

          (local.set $k (i32.add (local.get $k) (i32.const 1)))
          (br $val_lp)
        )
      )

      ;; (b) Provisionally register ALL num_inds Induct decls (kind = 6)
      (local.set $k (i32.const 0))
      (block $ins_ind_done
        (loop $ins_ind_lp
          (br_if $ins_ind_done (i32.ge_u (local.get $k) (local.get $num_inds)))
          (local.set $ind_rec (i32.add (local.get $inds_off) (i32.shl (local.get $k) (i32.const 4))))
          (local.set $meta_k  (i32.add (local.get $sp_meta)  (i32.shl (local.get $k) (i32.const 6))))
          (local.set $ind_name    (i32.load (local.get $ind_rec)))
          (local.set $ind_type    (i32.load (i32.add (local.get $ind_rec) (i32.const 4))))
          (local.set $ctors_off   (i32.load (i32.add (local.get $ind_rec) (i32.const 8))))
          (local.set $num_ctors   (i32.load (i32.add (local.get $ind_rec) (i32.const 12))))
          (local.set $num_indices (i32.load (i32.add (local.get $meta_k)  (i32.const 4))))

          (local.set $ind_decl_id (call $chk_decl_alloc))
          (if (i32.eqz (local.get $ind_decl_id)) (then (br $rollback)))
          (local.set $ind_addr (call $chk_decl_addr (local.get $ind_decl_id)))
          (i32.store (local.get $ind_addr) (i32.const 6)) ;; kind = Induct
          (i32.store (i32.add (local.get $ind_addr) (i32.const 4))  (local.get $ind_name))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 8))  (local.get $lparams_off))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 12)) (local.get $lparams_len))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 16)) (local.get $ind_type))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 24)) (local.get $num_params))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 28)) (local.get $num_indices))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 32)) (local.get $num_ctors))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 36)) (local.get $ctors_off))
          (i32.store (i32.add (local.get $ind_addr) (i32.const 40)) (i32.and (local.get $is_rec) (i32.const 1)))

          (if (i32.eqz (call $env_insert (local.get $ind_decl_id))) (then (br $rollback)))
          (i32.store (i32.add (local.get $meta_k) (i32.const 12)) (local.get $ind_decl_id))
          (local.set $inserted_inds (i32.add (local.get $inserted_inds) (i32.const 1)))

          (local.set $k (i32.add (local.get $k) (i32.const 1)))
          (br $ins_ind_lp)
        )
      )
      (call $bump_cache_epoch)

      ;; (c) & (d) Validate & register constructors for primary inductives, plus worklist for nested aux inductives
      (local.set $k (i32.const 0))
      (block $ind_ctors_done
        (loop $ind_ctors_lp
          (br_if $ind_ctors_done (i32.ge_u (local.get $k) (i32.load (local.get $total_inds_ptr))))
          (local.set $meta_k (i32.add (local.get $sp_meta) (i32.shl (local.get $k) (i32.const 6))))

          ;; Aux (nested) inductive branch: k >= num_inds
          (if (i32.ge_u (local.get $k) (local.get $num_inds))
            (then
              (local.set $ind_name  (i32.load (local.get $meta_k)))
              (local.set $ind_lvl   (i32.load (i32.add (local.get $meta_k) (i32.const 8))))
              (local.set $ctors_off (i32.load (i32.add (local.get $meta_k) (i32.const 36))))
              (local.set $num_ctors (i32.load (i32.add (local.get $meta_k) (i32.const 40))))
              (i32.store (i32.add (local.get $meta_k) (i32.const 24)) (local.get $total_ctors))
              (local.set $total_ctors (i32.add (local.get $total_ctors) (local.get $num_ctors)))
              (if (i32.eqz (call $level_is_nonzero (local.get $ind_lvl)))
                (then (local.set $any_ind_is_prop (i32.const 1)))
              )
              ;; Validate strict positivity of every expanded constructor field (may discover more nested inductives!)
              (local.set $c (i32.const 0))
              (block $aux_ctors_done
                (loop $aux_ctors_lp
                  (br_if $aux_ctors_done (i32.ge_u (local.get $c) (local.get $num_ctors)))
                  (local.set $ctor_name (i32.load (i32.add (local.get $ctors_off) (i32.shl (local.get $c) (i32.const 3)))))
                  (local.set $ctor_type (i32.load (i32.add (i32.add (local.get $ctors_off) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4))))
                  (local.set $sp_params (global.get $g_sp_b))
                  (local.set $cur (local.get $ctor_type))
                  (local.set $j (i32.const 0))
                  (block $acp_done
                    (loop $acp_lp
                      (br_if $acp_done (i32.ge_u (local.get $j) (local.get $num_params)))
                      (local.set $cur (call $whnf (local.get $cur)))
                      (if (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6))
                        (then
                          (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $j))
                          (br $rollback)
                        )
                      )
                      (local.set $fvar
                        (call $lctx_push
                          (call $chk_expr_a (local.get $cur))
                          (call $chk_expr_b (local.get $cur))
                          (i32.const 0)
                          (call $chk_expr_d (local.get $cur))))
                      (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
                      (if (i32.eqz (call $chk_spb_push (call $expr_mk_fvar (local.get $fvar)))) (then (br $rollback)))
                      (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
                      (local.set $j (i32.add (local.get $j) (i32.const 1)))
                      (br $acp_lp)
                    )
                  )
                  ;; Check strict positivity of every field of this expanded constructor
                  (block $acf_done
                    (loop $acf_lp
                      (local.set $cur (call $whnf (local.get $cur)))
                      (br_if $acf_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
                      (local.set $dom (call $chk_expr_b (local.get $cur)))
                      (if (i32.eqz
                            (call $chk_is_pos_arg_mutual
                              (local.get $dom)
                              (local.get $sp_meta)
                              (local.get $num_inds)
                              (local.get $total_inds_ptr)
                              (local.get $sp_params)
                              (local.get $num_params)))
                        (then
                          (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $dom))
                          (br $rollback)
                        )
                      )
                      (local.set $fvar
                        (call $lctx_push
                          (call $chk_expr_a (local.get $cur))
                          (local.get $dom)
                          (i32.const 0)
                          (call $chk_expr_d (local.get $cur))))
                      (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
                      (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
                      (br $acf_lp)
                    )
                  )
                  (global.set $g_lctx_sp (local.get $saved_lctx_sp))
                  (global.set $g_sp_b (local.get $sp_after_meta))
                  (local.set $c (i32.add (local.get $c) (i32.const 1)))
                  (br $aux_ctors_lp)
                )
              )
              (local.set $k (i32.add (local.get $k) (i32.const 1)))
              (br $ind_ctors_lp)
            )
          )

          (local.set $ind_rec (i32.add (local.get $inds_off) (i32.shl (local.get $k) (i32.const 4))))
          (local.set $ind_name    (i32.load (local.get $ind_rec)))
          (local.set $ctors_off   (i32.load (i32.add (local.get $ind_rec) (i32.const 8))))
          (local.set $num_ctors   (i32.load (i32.add (local.get $ind_rec) (i32.const 12))))
          (local.set $num_indices (i32.load (i32.add (local.get $meta_k)  (i32.const 4))))
          (local.set $ind_lvl     (i32.load (i32.add (local.get $meta_k)  (i32.const 8))))
          (local.set $ind_decl_id (i32.load (i32.add (local.get $meta_k)  (i32.const 12))))
          (local.set $ind_is_prop (call $level_is_zero (local.get $ind_lvl)))
          (local.set $ind_may_be_prop (i32.eqz (call $level_is_nonzero (local.get $ind_lvl))))
          (local.set $ctor0_fields (i32.const 0))

          ;; Subsingleton eligibility for Prop inductives:
          ;; num_inds == 1 && (num_ctors == 0 || (num_ctors == 1 && all non-param fields Prop or index-arg))
          (local.set $subsingleton_ok (i32.const 0))
          (if (i32.and (i32.eq (local.get $num_inds) (i32.const 1)) (i32.le_u (local.get $num_ctors) (i32.const 1)))
            (then (local.set $subsingleton_ok (i32.const 1)))
          )

          (local.set $c (i32.const 0))
          (block $ctors_done
            (loop $ctors_lp
              (br_if $ctors_done (i32.ge_u (local.get $c) (local.get $num_ctors)))
              (local.set $ctor_name (i32.load (i32.add (local.get $ctors_off) (i32.shl (local.get $c) (i32.const 3)))))
              (local.set $ctor_type (i32.load (i32.add (i32.add (local.get $ctors_off) (i32.shl (local.get $c) (i32.const 3))) (i32.const 4))))

              (if (call $env_find (local.get $ctor_name))
                (then
                  (call $set_error (i32.const 8) (local.get $ctor_name) (i32.const 0))
                  (br $rollback)
                )
              )
              (if (i32.eqz (call $chk_is_closed (local.get $ctor_type))) (then (br $rollback)))
              (if (i32.eqz (call $chk_expr_lparams_ok (local.get $ctor_type) (local.get $lparams_off) (local.get $lparams_len))) (then (br $rollback)))
              (local.set $ty_ty (call $infer_type (local.get $ctor_type)))
              (if (i32.eqz (local.get $ty_ty)) (then (br $rollback)))
              (if (i32.lt_s (call $ensure_sort (local.get $ty_ty)) (i32.const 0)) (then (br $rollback)))

              ;; Walk constructor telescope: first num_params binders
              (local.set $sp_params (global.get $g_sp_b))
              (local.set $cur (local.get $ctor_type))
              (local.set $j (i32.const 0))
              (block $cp_done
                (loop $cp_lp
                  (br_if $cp_done (i32.ge_u (local.get $j) (local.get $num_params)))
                  (local.set $cur (call $whnf (local.get $cur)))
                  (if (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6))
                    (then
                      (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $j))
                      (br $rollback)
                    )
                  )
                  (local.set $fvar
                    (call $lctx_push
                      (call $chk_expr_a (local.get $cur))
                      (call $chk_expr_b (local.get $cur))
                      (i32.const 0)
                      (call $chk_expr_d (local.get $cur))))
                  (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
                  (if (i32.eqz (call $chk_spb_push (call $expr_mk_fvar (local.get $fvar)))) (then (br $rollback)))
                  (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
                  (local.set $j (i32.add (local.get $j) (i32.const 1)))
                  (br $cp_lp)
                )
              )

              ;; Walk constructor fields: check universe constraints & mutual strict positivity
              (local.set $sp_fields (global.get $g_sp_b))
              (local.set $num_fields (i32.const 0))
              (block $cf_done
                (loop $cf_lp
                  (local.set $cur (call $whnf (local.get $cur)))
                  (br_if $cf_done (i32.ne (call $chk_expr_tag (local.get $cur)) (i32.const 6)))
                  (local.set $dom (call $chk_expr_b (local.get $cur)))

                  ;; Universe check: if !Prop, ind_lvl >= dom_lvl
                  (if (i32.eqz (local.get $ind_is_prop))
                    (then
                      (local.set $ty_ty (call $infer_type (local.get $dom)))
                      (if (i32.eqz (local.get $ty_ty)) (then (br $rollback)))
                      (local.set $dom_lvl (call $ensure_sort (local.get $ty_ty)))
                      (if (i32.lt_s (local.get $dom_lvl) (i32.const 0)) (then (br $rollback)))
                      (if (i32.eqz (call $level_is_geq (local.get $ind_lvl) (local.get $dom_lvl)))
                        (then
                          (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $dom_lvl))
                          (br $rollback)
                        )
                      )
                    )
                  )

                  ;; Mutual + Nested strict positivity check
                  (if (i32.eqz (call $chk_is_pos_arg_mutual (local.get $dom) (local.get $sp_meta) (local.get $num_inds) (local.get $total_inds_ptr) (local.get $sp_params) (local.get $num_params)))
                    (then
                      (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $dom))
                      (br $rollback)
                    )
                  )

                  (local.set $fvar
                    (call $lctx_push
                      (call $chk_expr_a (local.get $cur))
                      (local.get $dom)
                      (i32.const 0)
                      (call $chk_expr_d (local.get $cur))))
                  (if (i32.eqz (local.get $fvar)) (then (br $rollback)))
                  (if (i32.eqz (call $chk_spb_push (local.get $fvar))) (then (br $rollback)))
                  (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $cur)) (call $expr_mk_fvar (local.get $fvar))))
                  (local.set $num_fields (i32.add (local.get $num_fields) (i32.const 1)))
                  (br $cf_lp)
                )
              )

              ;; Validate constructor return type: Const(ind_name, lparams) p_0..p_{P-1} idx_0..idx_{M-1}
              (local.set $sp_ret (global.get $g_sp_b))
              (local.set $head (call $chk_unwind_app (local.get $cur)))
              (if (i32.eqz (local.get $head)) (then (br $rollback)))
              (local.set $n_ret (i32.shr_u (i32.sub (global.get $g_sp_b) (local.get $sp_ret)) (i32.const 2)))
              (if (i32.or
                    (i32.or
                      (i32.ne (call $chk_expr_tag (local.get $head)) (i32.const 3))
                      (i32.ne (call $chk_expr_a (local.get $head)) (local.get $ind_name)))
                    (i32.ne (local.get $n_ret) (i32.add (local.get $num_params) (local.get $num_indices))))
                (then
                  (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $cur))
                  (br $rollback)
                )
              )
              ;; Check level args of return head match lparams
              (if (i32.ne (call $chk_expr_c (local.get $head)) (local.get $lparams_len))
                (then
                  (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $head))
                  (br $rollback)
                )
              )
              (local.set $j (i32.const 0))
              (block $rl_ok
                (loop $rl_lp
                  (br_if $rl_ok (i32.ge_u (local.get $j) (local.get $lparams_len)))
                  (if (i32.eqz
                        (call $level_is_equiv
                          (i32.load (i32.add (call $chk_expr_b (local.get $head)) (i32.shl (local.get $j) (i32.const 2))))
                          (call $level_mk_param (i32.load (i32.add (local.get $lparams_off) (i32.shl (local.get $j) (i32.const 2)))))))
                    (then
                      (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $j))
                      (br $rollback)
                    )
                  )
                  (local.set $j (i32.add (local.get $j) (i32.const 1)))
                  (br $rl_lp)
                )
              )
              ;; Check return type params match constructor's param fvars
              (local.set $j (i32.const 0))
              (block $rp_ok
                (loop $rp_lp
                  (br_if $rp_ok (i32.ge_u (local.get $j) (local.get $num_params)))
                  (if (i32.eqz
                        (call $is_def_eq
                          (i32.load (i32.add (local.get $sp_ret) (i32.shl (local.get $j) (i32.const 2))))
                          (i32.load (i32.add (local.get $sp_params) (i32.shl (local.get $j) (i32.const 2))))))
                    (then
                      (call $set_error (i32.const 9) (local.get $ctor_name) (local.get $j))
                      (br $rollback)
                    )
                  )
                  (local.set $j (i32.add (local.get $j) (i32.const 1)))
                  (br $rp_lp)
                )
              )

              ;; Exact Subsingleton check for possibly-Prop inductive with num_inds == 1 && num_ctors == 1:
              ;; Every non-param field must either live in Prop OR appear as an index arg in return type.
              (if (i32.and (local.get $ind_may_be_prop) (local.get $subsingleton_ok))
                (then
                  (local.set $j (i32.const 0))
                  (block $sub_done
                    (loop $sub_lp
                      (br_if $sub_done (i32.ge_u (local.get $j) (local.get $num_fields)))
                      (local.set $fv_id (i32.load (i32.add (local.get $sp_fields) (i32.shl (local.get $j) (i32.const 2)))))
                      (local.set $dom (call $lctx_get_type (local.get $fv_id)))
                      (if (i32.eqz (call $chk_is_prop_type (local.get $dom)))
                        (then
                          ;; Not in Prop -> must appear as an index argument in sp_ret[num_params .. n_ret - 1]
                          (local.set $in_ret_idx (i32.const 0))
                          (local.set $fv_expr (call $expr_mk_fvar (local.get $fv_id)))
                          (local.set $idx (i32.const 0))
                          (block $idx_chk_done
                            (loop $idx_chk_lp
                              (br_if $idx_chk_done (i32.ge_u (local.get $idx) (local.get $num_indices)))
                              (if (call $is_def_eq
                                    (i32.load (i32.add (local.get $sp_ret) (i32.shl (i32.add (local.get $num_params) (local.get $idx)) (i32.const 2))))
                                    (local.get $fv_expr))
                                (then
                                  (local.set $in_ret_idx (i32.const 1))
                                  (br $idx_chk_done)
                                )
                              )
                              (local.set $idx (i32.add (local.get $idx) (i32.const 1)))
                              (br $idx_chk_lp)
                            )
                          )
                          (if (i32.eqz (local.get $in_ret_idx))
                            (then
                              (local.set $subsingleton_ok (i32.const 0))
                              (br $sub_done)
                            )
                          )
                        )
                      )
                      (local.set $j (i32.add (local.get $j) (i32.const 1)))
                      (br $sub_lp)
                    )
                  )
                )
              )

              ;; Restore lctx & Work Stack B (keeping sp_meta intact)
              (global.set $g_lctx_sp (local.get $saved_lctx_sp))
              (global.set $g_sp_b (local.get $sp_after_meta))

              ;; Register Ctor decl (kind = 7)
              (local.set $ctor_decl_id (call $chk_decl_alloc))
              (if (i32.eqz (local.get $ctor_decl_id)) (then (br $rollback)))
              (local.set $ctor_addr (call $chk_decl_addr (local.get $ctor_decl_id)))
              (i32.store (local.get $ctor_addr) (i32.const 7)) ;; kind = Ctor
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 4))  (local.get $ctor_name))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 8))  (local.get $lparams_off))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 12)) (local.get $lparams_len))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 16)) (local.get $ctor_type))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 20)) (local.get $ind_name))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 24)) (local.get $c)) ;; ctor_idx
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 28)) (local.get $num_params))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 32)) (local.get $num_fields))
              (i32.store (i32.add (local.get $ctor_addr) (i32.const 44)) (local.get $ind_decl_id))

              (if (i32.eqz (call $env_insert (local.get $ctor_decl_id))) (then (br $rollback)))
              (local.set $inserted_ctors_total (i32.add (local.get $inserted_ctors_total) (i32.const 1)))
              (if (i32.eqz (local.get $c))
                (then (local.set $ctor0_fields (local.get $num_fields)))
              )

              (local.set $c (i32.add (local.get $c) (i32.const 1)))
              (br $ctors_lp)
            )
          )

          ;; Determine k_rule flag: Prop && num_inds == 1 && num_ctors == 1 && ctor0_fields == 0
          (local.set $k_rule
            (i32.and
              (i32.and (local.get $ind_is_prop) (i32.eq (local.get $num_inds) (i32.const 1)))
              (i32.and (i32.eq (local.get $num_ctors) (i32.const 1)) (i32.eqz (local.get $ctor0_fields)))))
          (i32.store (i32.add (local.get $meta_k) (i32.const 16)) (local.get $k_rule))
          (if (local.get $k_rule)
            (then
              (local.set $ind_addr (call $chk_decl_addr (local.get $ind_decl_id)))
              (i32.store
                (i32.add (local.get $ind_addr) (i32.const 40))
                (i32.or (i32.load (i32.add (local.get $ind_addr) (i32.const 40))) (i32.const 8)))
            )
          )
          ;; elim_to_prop_k = ind_may_be_prop && !subsingleton_ok
          (i32.store
            (i32.add (local.get $meta_k) (i32.const 20))
            (i32.and (local.get $ind_may_be_prop) (i32.eqz (local.get $subsingleton_ok))))

          (local.set $k (i32.add (local.get $k) (i32.const 1)))
          (br $ind_ctors_lp)
        )
      )

      ;; (e) Generate and register Rec decl (kind = 8) for each inductive (primary + nested aux) in the block
      (local.set $total_inds (i32.load (local.get $total_inds_ptr)))
      (if (i32.eq (local.get $total_inds) (i32.const 1))
        (then (local.set $elim_to_prop (i32.load (i32.add (local.get $sp_meta) (i32.const 20)))))
        (else (local.set $elim_to_prop (local.get $any_ind_is_prop)))
      )
      (local.set $k (i32.const 0))
      (block $recs_done
        (loop $recs_lp
          (br_if $recs_done (i32.ge_u (local.get $k) (local.get $total_inds)))
          (if (i32.eqz
                (call $chk_build_mutual_recursor
                  (local.get $k)
                  (local.get $lparams_off)
                  (local.get $lparams_len)
                  (local.get $num_params)
                  (local.get $inds_off)
                  (local.get $total_inds)
                  (local.get $sp_meta)
                  (local.get $total_ctors)
                  (local.get $elim_to_prop)))
            (then (br $rollback))
          )
          (local.set $inserted_recs (i32.add (local.get $inserted_recs) (i32.const 1)))
          (local.set $k (i32.add (local.get $k) (i32.const 1)))
          (br $recs_lp)
        )
      )

      (global.set $g_sp_b (local.get $saved_sp_b))
      (call $bump_cache_epoch)
      (return (i32.const 1))
    )

    ;; Rollback path: restore lctx, remove inserted recs, ctors, and inducts from env, restore sp_b & decl_cnt
    (global.set $g_lctx_sp (local.get $saved_lctx_sp))
    ;; Remove inserted Rec decls
    (local.set $k (i32.const 0))
    (block $rbr_done
      (loop $rbr_lp
        (br_if $rbr_done (i32.ge_u (local.get $k) (local.get $inserted_recs)))
        (call $chk_env_remove
          (i32.load (i32.add (i32.add (local.get $sp_meta) (i32.shl (local.get $k) (i32.const 6))) (i32.const 28))))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $rbr_lp)
      )
    )
    ;; Remove inserted Ctor decls
    (local.set $rb_rem (local.get $inserted_ctors_total))
    (local.set $k (i32.const 0))
    (block $rbc_done
      (loop $rbc_lp
        (br_if $rbc_done (i32.or (i32.eqz (local.get $rb_rem)) (i32.ge_u (local.get $k) (local.get $num_inds))))
        (local.set $ind_rec   (i32.add (local.get $inds_off) (i32.shl (local.get $k) (i32.const 4))))
        (local.set $ctors_off (i32.load (i32.add (local.get $ind_rec) (i32.const 8))))
        (local.set $num_ctors (i32.load (i32.add (local.get $ind_rec) (i32.const 12))))
        (local.set $c (i32.const 0))
        (block $rbc_inner_done
          (loop $rbc_inner_lp
            (br_if $rbc_inner_done (i32.or (i32.eqz (local.get $rb_rem)) (i32.ge_u (local.get $c) (local.get $num_ctors))))
            (call $chk_env_remove (i32.load (i32.add (local.get $ctors_off) (i32.shl (local.get $c) (i32.const 3)))))
            (local.set $rb_rem (i32.sub (local.get $rb_rem) (i32.const 1)))
            (local.set $c (i32.add (local.get $c) (i32.const 1)))
            (br $rbc_inner_lp)
          )
        )
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $rbc_lp)
      )
    )
    ;; Remove inserted Induct decls
    (local.set $k (i32.const 0))
    (block $rbi_done
      (loop $rbi_lp
        (br_if $rbi_done (i32.ge_u (local.get $k) (local.get $inserted_inds)))
        (call $chk_env_remove (i32.load (i32.add (local.get $sp_meta) (i32.shl (local.get $k) (i32.const 6)))))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $rbi_lp)
      )
    )
    (global.set $g_sp_b (local.get $saved_sp_b))
    (global.set $g_decl_cnt (local.get $saved_decl_cnt))
    (call $bump_cache_epoch)
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; $add_inductive(name, lparams_off, lparams_len, num_params, type, ctors_off, num_ctors, is_rec) -> i32
  ;; Backward-compatible wrapper delegating to $add_mutual_inductive with a 1-entry record.
  ;; ---------------------------------------------------------------------------
  (func $add_inductive
    (param $name i32)
    (param $lparams_off i32)
    (param $lparams_len i32)
    (param $num_params i32)
    (param $type i32)
    (param $ctors_off i32)
    (param $num_ctors i32)
    (param $is_rec i32)
    (result i32)

    (local $rec_off i32)
    (local.set $rec_off (call $aux_alloc (i32.const 4)))
    (if (i32.eqz (local.get $rec_off)) (then (return (i32.const 0))))
    (i32.store (local.get $rec_off) (local.get $name))
    (i32.store (i32.add (local.get $rec_off) (i32.const 4))  (local.get $type))
    (i32.store (i32.add (local.get $rec_off) (i32.const 8))  (local.get $ctors_off))
    (i32.store (i32.add (local.get $rec_off) (i32.const 12)) (local.get $num_ctors))
    (call $add_mutual_inductive
      (local.get $lparams_off)
      (local.get $lparams_len)
      (local.get $num_params)
      (local.get $rec_off)
      (i32.const 1)
      (local.get $is_rec))
  )
