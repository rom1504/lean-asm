  ;; ===========================================================================
  ;; 09_par.wat — Parallel Theorem Verification Helpers (Track 2, Wave 10)
  ;; ===========================================================================
  ;; All internal helpers/globals are prefixed $par_ to avoid collisions.
  ;; Exports:
  ;;   par_get_decl_cnt() -> i32
  ;;   par_verify_thm(decl_id: i32, val_ie: i32) -> i32
  ;; ===========================================================================

  (global $g_par_decl_epoch (mut i32) (i32.const 1))

  (func $par_get_decl_cnt (export "par_get_decl_cnt") (result i32)
    (global.get $g_decl_cnt)
  )

  ;; Iterative DAG-memoized check that every Const (tag 3) and Proj (tag 10)
  ;; in $root refers to a declaration with 0 < env_find(name) < $max_decl.
  ;; Prevents circular proofs (thm T : False := T) and forward references
  ;; when verifying deferred theorem proofs against the full pass-1 Env.
  ;; Uses Subst Cache 0x38000000 with sentinel offset 0xFFFFFFFE.
  (func $par_expr_decls_lt (param $root i32) (param $max_decl i32) (result i32)
    (local $sp_base i32)
    (local $epoch i32)
    (local $e i32)
    (local $caddr i32)
    (local $tag i32)
    (local $name i32)
    (local $d i32)
    (if (i32.eqz (local.get $root)) (then (return (i32.const 1))))
    (local.set $sp_base (global.get $g_sp_b))
    (local.set $epoch (i32.add (global.get $g_par_decl_epoch) (i32.const 1)))
    (if (i32.eqz (local.get $epoch)) (then (local.set $epoch (i32.const 1))))
    (global.set $g_par_decl_epoch (local.get $epoch))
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
          ;; DAG memoization in 0x38000000 with sentinel 0xFFFFFFFE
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
                  (i32.eq (i32.load (i32.add (local.get $caddr) (i32.const 4))) (i32.const 0xFFFFFFFE))))
            (then (br $lp))
          )
          (i32.store (local.get $caddr) (local.get $e))
          (i32.store (i32.add (local.get $caddr) (i32.const 4)) (i32.const 0xFFFFFFFE))
          (i32.store (i32.add (local.get $caddr) (i32.const 8)) (i32.const 1))
          (i32.store (i32.add (local.get $caddr) (i32.const 12)) (local.get $epoch))
          (local.set $tag (call $chk_expr_tag (local.get $e)))
          ;; Const (tag 3): a = name
          (if (i32.eq (local.get $tag) (i32.const 3))
            (then
              (local.set $name (call $chk_expr_a (local.get $e)))
              (local.set $d (call $env_find (local.get $name)))
              (if (i32.or (i32.eqz (local.get $d)) (i32.ge_u (local.get $d) (local.get $max_decl)))
                (then
                  (call $set_error (i32.const 2) (local.get $name) (local.get $max_decl))
                  (br $fail)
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
          ;; Proj (tag 10): a = struct_name, c = struct_expr
          (if (i32.eq (local.get $tag) (i32.const 10))
            (then
              (local.set $name (call $chk_expr_a (local.get $e)))
              (local.set $d (call $env_find (local.get $name)))
              (if (i32.or (i32.eqz (local.get $d)) (i32.ge_u (local.get $d) (local.get $max_decl)))
                (then
                  (call $set_error (i32.const 2) (local.get $name) (local.get $max_decl))
                  (br $fail)
                )
              )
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

  ;; Verify a deferred theorem whose type & lparams were registered at $decl_id
  ;; in pass 1 (as an Axiom), with proof expression index $val_ie in Expr map.
  ;; Returns 1 on success, 0 on error (error code recorded via $set_error).
  (func $par_verify_thm (export "par_verify_thm") (param $decl_id i32) (param $val_ie i32) (result i32)
    (local $addr i32)
    (local $lp_off i32)
    (local $lp_len i32)
    (local $type i32)
    (local $val i32)
    (local $mark i32)
    (local $ty_ty i32)
    (local $lvl i32)
    (local $val_ty i32)

    (if (i32.or (i32.eqz (local.get $decl_id)) (i32.ge_u (local.get $decl_id) (global.get $g_decl_cnt)))
      (then
        (call $set_error (i32.const 12) (i32.const 295) (local.get $decl_id))
        (return (i32.const 0))
      )
    )
    (local.set $addr (call $chk_decl_addr (local.get $decl_id)))
    (local.set $lp_off (i32.load (i32.add (local.get $addr) (i32.const 8))))
    (local.set $lp_len (i32.load (i32.add (local.get $addr) (i32.const 12))))
    (local.set $type   (i32.load (i32.add (local.get $addr) (i32.const 16))))

    (local.set $val (call $ndj_expr_get (local.get $val_ie)))
    (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))

    ;; Same structural & scope checks as $add_thm
    (if (i32.eqz (call $chk_is_closed (local.get $val))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_expr_lparams_ok (local.get $val) (local.get $lp_off) (local.get $lp_len)))
      (then (return (i32.const 0)))
    )
    ;; Reject circular self-references and forward references to later decls
    (if (i32.eqz (call $par_expr_decls_lt (local.get $val) (local.get $decl_id)))
      (then (return (i32.const 0)))
    )

    (local.set $mark (call $expr_mark))

    ;; Theorem type must be a Prop (Sort 0)
    (local.set $ty_ty (call $infer_type (local.get $type)))
    (if (i32.eqz (local.get $ty_ty)) (then (return (i32.const 0))))
    (local.set $lvl (call $ensure_sort (local.get $ty_ty)))
    (if (i32.lt_s (local.get $lvl) (i32.const 0)) (then (return (i32.const 0))))
    (if (i32.eqz (call $level_is_zero (local.get $lvl)))
      (then
        (call $set_error (i32.const 3) (local.get $type) (local.get $lvl))
        (return (i32.const 0))
      )
    )

    ;; Proof term must have type def-eq to theorem type
    (local.set $val_ty (call $infer_type (local.get $val)))
    (if (i32.eqz (local.get $val_ty)) (then (return (i32.const 0))))
    (if (i32.eqz (call $is_def_eq (local.get $val_ty) (local.get $type)))
      (then
        (call $set_error (i32.const 3) (local.get $val_ty) (local.get $type))
        (return (i32.const 0))
      )
    )

    ;; Reclaim temporary expressions to keep worker memory & COW footprint small
    (if (i32.or
          (i32.gt_u (i32.sub (global.get $g_expr_cnt) (local.get $mark)) (i32.const 16384))
          (i32.gt_u (global.get $g_expr_cnt) (i32.const 10000000)))
      (then (call $expr_reclaim (local.get $mark)))
    )

    (i32.const 1)
  )
