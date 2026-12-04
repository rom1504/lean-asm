  ;; ===========================================================================
  ;; 02_reduce.wat — Track 2: Reduction Engine & Definitional Equality
  ;; ===========================================================================
  ;; Cache safety:
  ;;   WHNF Cache    (0x02400000): mask 0x7FFF (32,768 entries x 16B = 512 KiB)
  ;;     [expr_id, result_id, epoch, 0]
  ;;   IsDefEq Cache (0x02600000): mask 0x7FFF (32,768 entries x 16B = 512 KiB)
  ;;     [e1, e2, res_plus_1, epoch]
  ;; ===========================================================================

  ;; ---------------------------------------------------------------------------
  ;; Internal Expr & Decl field accessors
  ;; ---------------------------------------------------------------------------
  (func $r2_expr_tag (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x00A00000) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_a (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x00A00004) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_b (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x00A00008) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_c (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x00A0000C) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_d (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x00A00010) (i32.shl (local.get $e) (i32.const 5))))
  )

  (func $r2_decl_kind (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000000) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_lparams_off (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000008) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_lparams_len (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x0200000C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_value (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000014) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_hints (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000018) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra1 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x0200001C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra2 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000020) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra3 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000024) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra4 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000028) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra5 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x0200002C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra6 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x02000030) (i32.shl (local.get $d) (i32.const 6))))
  )

  ;; ---------------------------------------------------------------------------
  ;; Work Stack A push helper (canary at 0x02BFFFFC)
  ;; Returns 1 on success, 0 on overflow (sets ERR_STACK_OVERFLOW = 13)
  ;; ---------------------------------------------------------------------------
  (func $r2_spa_push (param $val i32) (result i32)
    (local $sp i32)
    (local.set $sp (global.get $g_sp_a))
    (if (i32.ge_u (local.get $sp) (i32.const 0x02BFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $sp) (local.get $val))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $sp) (local.get $val))
    (global.set $g_sp_a (i32.add (local.get $sp) (i32.const 4)))
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; String & Name comparison helpers (zero allocation)
  ;; ---------------------------------------------------------------------------
  (func $r2_str_eq (param $off1 i32) (param $off2 i32) (result i32)
    (local $len i32)
    (local $i i32)
    (if (i32.eq (local.get $off1) (local.get $off2))
      (then (return (i32.const 1)))
    )
    (local.set $len (i32.load (local.get $off1)))
    (if (i32.ne (local.get $len) (i32.load (local.get $off2)))
      (then (return (i32.const 0)))
    )
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.ne
              (i32.load8_u (i32.add (i32.add (local.get $off1) (i32.const 4)) (local.get $i)))
              (i32.load8_u (i32.add (i32.add (local.get $off2) (i32.const 4)) (local.get $i))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  ;; Check if string at $off equals a 2-byte ASCII literal (b0, b1)
  (func $r2_str_eq2 (param $off i32) (param $b0 i32) (param $b1 i32) (result i32)
    (if (i32.ne (i32.load (local.get $off)) (i32.const 2))
      (then (return (i32.const 0)))
    )
    (if (i32.ne (i32.load8_u (i32.add (local.get $off) (i32.const 4))) (local.get $b0))
      (then (return (i32.const 0)))
    )
    (i32.eq (i32.load8_u (i32.add (local.get $off) (i32.const 5))) (local.get $b1))
  )

  ;; Check if string at $off equals a 3-byte ASCII literal (b0, b1, b2)
  (func $r2_str_eq3 (param $off i32) (param $b0 i32) (param $b1 i32) (param $b2 i32) (result i32)
    (if (i32.ne (i32.load (local.get $off)) (i32.const 3))
      (then (return (i32.const 0)))
    )
    (if (i32.ne (i32.load8_u (i32.add (local.get $off) (i32.const 4))) (local.get $b0))
      (then (return (i32.const 0)))
    )
    (if (i32.ne (i32.load8_u (i32.add (local.get $off) (i32.const 5))) (local.get $b1))
      (then (return (i32.const 0)))
    )
    (i32.eq (i32.load8_u (i32.add (local.get $off) (i32.const 6))) (local.get $b2))
  )

  ;; Check if string at $off equals a 4-byte ASCII literal packed as little-endian u32
  (func $r2_str_eq4 (param $off i32) (param $word i32) (result i32)
    (if (i32.ne (i32.load (local.get $off)) (i32.const 4))
      (then (return (i32.const 0)))
    )
    (i32.eq (i32.load (i32.add (local.get $off) (i32.const 4))) (local.get $word))
  )

  ;; Check if NameId is top-level "Nat" (Anon.Str("Nat"))
  (func $r2_name_is_nat (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    (call $r2_str_eq3 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 78) (i32.const 97) (i32.const 116))
  )

  ;; Check if NameId is "Nat.zero"
  (func $r2_name_is_nat_zero (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_nat (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "zero" = 0x6F72657A
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x6F72657A))
  )

  ;; Check if NameId is "Nat.succ"
  (func $r2_name_is_nat_succ (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_nat (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "succ" = 0x63637573
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x63637573))
  )

  ;; Check if NameId is top-level "Quot"
  (func $r2_name_is_quot (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    ;; "Quot" = 0x746F7551
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x746F7551))
  )

  ;; Check if NameId is "Quot.lift"
  (func $r2_name_is_quot_lift (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_quot (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "lift" = 0x7466696C
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x7466696C))
  )

  ;; Check if NameId is "Quot.mk"
  (func $r2_name_is_quot_mk (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_quot (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "mk" = 'm'(109), 'k'(107)
    (call $r2_str_eq2 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 109) (i32.const 107))
  )

  ;; ---------------------------------------------------------------------------
  ;; Level list equivalence
  ;; ---------------------------------------------------------------------------
  (func $r2_levels_equiv (param $off1 i32) (param $len1 i32) (param $off2 i32) (param $len2 i32) (result i32)
    (local $i i32)
    (local $l1 i32)
    (local $l2 i32)
    (if (i32.ne (local.get $len1) (local.get $len2))
      (then (return (i32.const 0)))
    )
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len1)))
        (local.set $l1 (i32.load (i32.add (local.get $off1) (i32.shl (local.get $i) (i32.const 2)))))
        (local.set $l2 (i32.load (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 2)))))
        (if (i32.ne (local.get $l1) (local.get $l2))
          (then
            (if (i32.eqz (call $level_is_equiv (local.get $l1) (local.get $l2)))
              (then (return (i32.const 0)))
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Projection reduction helper: returns reduced ExprId, or 0 if stuck
  ;; ---------------------------------------------------------------------------
  (func $r2_reduce_proj (param $sname i32) (param $field_idx i32) (param $struct_e i32) (result i32)
    (local $s i32)
    (local $sp0 i32)
    (local $cur i32)
    (local $tag i32)
    (local $nargs i32)
    (local $decl_id i32)
    (local $num_params i32)
    (local $target_idx i32)
    (local $res i32)

    (local.set $s (call $whnf (local.get $struct_e)))
    (local.set $sp0 (global.get $g_sp_a))
    (local.set $cur (local.get $s))

    ;; Unwind App / MData spine onto Work Stack A
    (block $unwind_done
      (loop $unwind
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (if (i32.eq (local.get $tag) (i32.const 11)) ;; MData
          (then
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $unwind)
          )
        )
        (if (i32.eq (local.get $tag) (i32.const 4)) ;; App
          (then
            (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $cur))))
              (then
                (global.set $g_sp_a (local.get $sp0))
                (return (i32.const 0))
              )
            )
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $unwind)
          )
        )
        (br $unwind_done)
      )
    )

    (local.set $res (i32.const 0))
    (if (i32.eq (call $r2_expr_tag (local.get $cur)) (i32.const 3)) ;; Const
      (then
        (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
        (if (local.get $decl_id)
          (then
            (if (i32.eq (call $r2_decl_kind (local.get $decl_id)) (i32.const 7)) ;; Ctor
              (then
                ;; Verify constructor belongs to struct_name (Decl.value = ind_name)
                (if (i32.eq (call $r2_decl_value (local.get $decl_id)) (local.get $sname))
                  (then
                    (local.set $num_params (call $r2_decl_extra1 (local.get $decl_id)))
                    (local.set $target_idx (i32.add (local.get $num_params) (local.get $field_idx)))
                    (local.set $nargs (i32.shr_u (i32.sub (global.get $g_sp_a) (local.get $sp0)) (i32.const 2)))
                    (if (i32.lt_u (local.get $target_idx) (local.get $nargs))
                      (then
                        (local.set $res
                          (i32.load
                            (i32.sub
                              (global.get $g_sp_a)
                              (i32.shl (i32.add (local.get $target_idx) (i32.const 1)) (i32.const 2)))))
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )

    (global.set $g_sp_a (local.get $sp0))
    (local.get $res)
  )

  ;; ---------------------------------------------------------------------------
  ;; $whnf_core(e: i32) -> i32
  ;; Iterative WHNF without delta unfolding:
  ;;   MData, Beta, Zeta (LetE + lctx let-FVar), Proj, Rec/iota (incl. Nat lit & K-rule), Quot.lift
  ;; ---------------------------------------------------------------------------
  (func $whnf_core (param $e i32) (result i32)
    (local $base_sp i32)
    (local $cur i32)
    (local $tag i32)
    (local $nargs i32)
    (local $reduced i32)
    (local $tmp i32)
    (local $decl_id i32)
    (local $kind i32)

    ;; Recursor / Quot locals
    (local $num_params i32)
    (local $num_indices i32)
    (local $num_motives i32)
    (local $num_minors i32)
    (local $major_idx i32)
    (local $major i32)
    (local $major_whnf i32)
    (local $sp_rec i32)
    (local $sp_major_end i32)
    (local $m_cur i32)
    (local $m_tag i32)
    (local $m_nargs i32)
    (local $rules_off i32)
    (local $num_rules i32)
    (local $r_idx i32)
    (local $r_addr i32)
    (local $r_ctor i32)
    (local $r_nfields i32)
    (local $r_rhs i32)
    (local $matched i32)
    (local $is_nat_lit i32)
    (local $nat_lo i32)
    (local $nat_hi i32)
    (local $nat_pred i32)
    (local $i i32)
    (local $num_pmm i32)
    (local $lvls_off i32)
    (local $lvls_len i32)

    ;; K-rule locals
    (local $major_ty i32)
    (local $ctor_decl i32)
    (local $ctor_lp_len i32)
    (local $ctor_lvls_off i32)
    (local $ctor_app i32)
    (local $ctor_ty i32)
    (local $k_ok i32)

    (if (i32.eqz (local.get $e))
      (then (return (i32.const 0)))
    )

    (local.set $base_sp (global.get $g_sp_a))
    (local.set $cur (local.get $e))
    (local.set $reduced (i32.const 0))

    (block $done
      (loop $main
        ;; 1. Unwind MData and App spine onto Work Stack A
        (block $unwind_done
          (loop $unwind
            (local.set $tag (call $r2_expr_tag (local.get $cur)))
            (if (i32.eq (local.get $tag) (i32.const 11)) ;; MData
              (then
                (local.set $cur (call $r2_expr_a (local.get $cur)))
                (local.set $reduced (i32.const 1))
                (br $unwind)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 4)) ;; App
              (then
                (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $cur))))
                  (then
                    (global.set $g_sp_a (local.get $base_sp))
                    (return (local.get $e))
                  )
                )
                (local.set $cur (call $r2_expr_a (local.get $cur)))
                (br $unwind)
              )
            )
            (br $unwind_done)
          )
        )

        (local.set $nargs (i32.shr_u (i32.sub (global.get $g_sp_a) (local.get $base_sp)) (i32.const 2)))
        (local.set $tag (call $r2_expr_tag (local.get $cur)))

        ;; 2. Beta reduction: Lam applied to at least 1 arg
        (if (i32.eq (local.get $tag) (i32.const 5)) ;; Lam
          (then
            (if (i32.gt_u (local.get $nargs) (i32.const 0))
              (then
                (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                (local.set $tmp (i32.load (global.get $g_sp_a)))
                (local.set $cur (call $expr_instantiate1 (call $r2_expr_c (local.get $cur)) (local.get $tmp)))
                (local.set $reduced (i32.const 1))
                (call $stat_inc (i32.const 0x18))
                (br $main)
              )
            )
            (br $done)
          )
        )

        ;; 3. Zeta reduction: LetE
        (if (i32.eq (local.get $tag) (i32.const 7)) ;; LetE
          (then
            (local.set $cur
              (call $expr_instantiate1
                (call $r2_expr_d (local.get $cur))
                (call $r2_expr_c (local.get $cur))))
            (local.set $reduced (i32.const 1))
            (call $stat_inc (i32.const 0x18))
            (br $main)
          )
        )

        ;; 4. Zeta reduction: local let FVar
        (if (i32.eq (local.get $tag) (i32.const 1)) ;; FVar
          (then
            (local.set $tmp (call $r2_expr_a (local.get $cur)))
            (if (i32.and (i32.ge_u (local.get $tmp) (i32.const 1))
                         (i32.le_u (local.get $tmp) (global.get $g_lctx_sp)))
              (then
                (local.set $tmp (call $lctx_get_val (local.get $tmp)))
                (if (local.get $tmp)
                  (then
                    (local.set $cur (local.get $tmp))
                    (local.set $reduced (i32.const 1))
                    (call $stat_inc (i32.const 0x18))
                    (br $main)
                  )
                )
              )
            )
            (br $done)
          )
        )

        ;; 5. Projection reduction: Proj(sname, field_idx, struct_e)
        (if (i32.eq (local.get $tag) (i32.const 10)) ;; Proj
          (then
            (local.set $tmp
              (call $r2_reduce_proj
                (call $r2_expr_a (local.get $cur))
                (call $r2_expr_b (local.get $cur))
                (call $r2_expr_c (local.get $cur))))
            (if (local.get $tmp)
              (then
                (local.set $cur (local.get $tmp))
                (local.set $reduced (i32.const 1))
                (call $stat_inc (i32.const 0x18))
                (br $main)
              )
            )
            (br $done)
          )
        )

        ;; 6. Const: Rec (iota / K-rule) or Quot.lift
        (if (i32.eq (local.get $tag) (i32.const 3)) ;; Const
          (then
            (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
            (if (i32.eqz (local.get $decl_id))
              (then (br $done))
            )
            (local.set $kind (call $r2_decl_kind (local.get $decl_id)))

            ;; 6a. Recursor / iota reduction (kind == 8)
            (if (i32.eq (local.get $kind) (i32.const 8))
              (then
                (local.set $num_params  (call $r2_decl_hints  (local.get $decl_id)))
                (local.set $num_indices (call $r2_decl_extra1 (local.get $decl_id)))
                (local.set $num_motives (call $r2_decl_extra2 (local.get $decl_id)))
                (local.set $num_minors  (call $r2_decl_extra3 (local.get $decl_id)))
                (local.set $num_pmm
                  (i32.add (i32.add (local.get $num_params) (local.get $num_motives)) (local.get $num_minors)))
                (local.set $major_idx (i32.add (local.get $num_pmm) (local.get $num_indices)))

                (if (i32.le_u (local.get $nargs) (local.get $major_idx))
                  (then (br $done))
                )

                (local.set $sp_rec (global.get $g_sp_a))
                (local.set $major
                  (i32.load
                    (i32.sub (local.get $sp_rec)
                      (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2)))))
                (local.set $major_whnf (call $whnf (local.get $major)))

                (local.set $rules_off (call $r2_decl_extra4 (local.get $decl_id)))
                (local.set $num_rules (call $r2_decl_extra5 (local.get $decl_id)))
                (local.set $lvls_off  (call $r2_expr_b (local.get $cur)))
                (local.set $lvls_len  (call $r2_expr_c (local.get $cur)))

                (local.set $matched (i32.const 0))
                (local.set $is_nat_lit (i32.const 0))
                (local.set $nat_pred (i32.const 0))

                ;; Check if major_whnf is LitNat (tag == 8)
                (if (i32.eq (call $r2_expr_tag (local.get $major_whnf)) (i32.const 8))
                  (then
                    (local.set $is_nat_lit (i32.const 1))
                    (local.set $nat_lo (call $r2_expr_a (local.get $major_whnf)))
                    (local.set $nat_hi (call $r2_expr_b (local.get $major_whnf)))
                    (if (i32.and (i32.eqz (local.get $nat_lo)) (i32.eqz (local.get $nat_hi)))
                      (then
                        ;; 0 -> match Nat.zero rule
                        (local.set $r_idx (i32.const 0))
                        (block $nr0_done
                          (loop $nr0
                            (br_if $nr0_done (i32.ge_u (local.get $r_idx) (local.get $num_rules)))
                            (local.set $r_addr (i32.add (local.get $rules_off) (i32.mul (local.get $r_idx) (i32.const 12))))
                            (local.set $r_ctor (i32.load (local.get $r_addr)))
                            (if (call $r2_name_is_nat_zero (local.get $r_ctor))
                              (then
                                (local.set $r_nfields (i32.load (i32.add (local.get $r_addr) (i32.const 4))))
                                (local.set $r_rhs     (i32.load (i32.add (local.get $r_addr) (i32.const 8))))
                                (local.set $matched (i32.const 1))
                                (br $nr0_done)
                              )
                            )
                            (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                            (br $nr0)
                          )
                        )
                      )
                      (else
                        ;; n > 0 -> match Nat.succ rule with pred = n - 1
                        (local.set $r_idx (i32.const 0))
                        (block $nrs_done
                          (loop $nrs
                            (br_if $nrs_done (i32.ge_u (local.get $r_idx) (local.get $num_rules)))
                            (local.set $r_addr (i32.add (local.get $rules_off) (i32.mul (local.get $r_idx) (i32.const 12))))
                            (local.set $r_ctor (i32.load (local.get $r_addr)))
                            (if (call $r2_name_is_nat_succ (local.get $r_ctor))
                              (then
                                (local.set $r_nfields (i32.load (i32.add (local.get $r_addr) (i32.const 4))))
                                (local.set $r_rhs     (i32.load (i32.add (local.get $r_addr) (i32.const 8))))
                                (local.set $nat_pred
                                  (call $expr_mk_lit_nat
                                    (i32.sub (local.get $nat_lo) (i32.const 1))
                                    (i32.sub (local.get $nat_hi) (i32.eqz (local.get $nat_lo)))))
                                (local.set $matched (i32.const 1))
                                (br $nrs_done)
                              )
                            )
                            (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                            (br $nrs)
                          )
                        )
                      )
                    )
                  )
                  (else
                    ;; Unwind major_whnf App/MData spine above sp_rec
                    (local.set $m_cur (local.get $major_whnf))
                    (block $mu_done
                      (loop $mu
                        (local.set $m_tag (call $r2_expr_tag (local.get $m_cur)))
                        (if (i32.eq (local.get $m_tag) (i32.const 11)) ;; MData
                          (then
                            (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                            (br $mu)
                          )
                        )
                        (if (i32.eq (local.get $m_tag) (i32.const 4)) ;; App
                          (then
                            (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $m_cur))))
                              (then
                                (global.set $g_sp_a (local.get $base_sp))
                                (return (local.get $e))
                              )
                            )
                            (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                            (br $mu)
                          )
                        )
                        (br $mu_done)
                      )
                    )
                    (local.set $sp_major_end (global.get $g_sp_a))
                    (local.set $m_nargs (i32.shr_u (i32.sub (local.get $sp_major_end) (local.get $sp_rec)) (i32.const 2)))

                    (if (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3)) ;; Const
                      (then
                        (local.set $tmp (call $r2_expr_a (local.get $m_cur)))
                        (local.set $r_idx (i32.const 0))
                        (block $mr_done
                          (loop $mr
                            (br_if $mr_done (i32.ge_u (local.get $r_idx) (local.get $num_rules)))
                            (local.set $r_addr (i32.add (local.get $rules_off) (i32.mul (local.get $r_idx) (i32.const 12))))
                            (if (i32.eq (i32.load (local.get $r_addr)) (local.get $tmp))
                              (then
                                (local.set $r_nfields (i32.load (i32.add (local.get $r_addr) (i32.const 4))))
                                (local.set $r_rhs     (i32.load (i32.add (local.get $r_addr) (i32.const 8))))
                                (if (i32.ge_u (local.get $m_nargs) (i32.add (local.get $num_params) (local.get $r_nfields)))
                                  (then (local.set $matched (i32.const 1)))
                                )
                                (br $mr_done)
                              )
                            )
                            (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                            (br $mr)
                          )
                        )
                      )
                    )
                  )
                )

                ;; If matched a recursor rule, build rhs(params, motives, minors, fields) and continue!
                (if (local.get $matched)
                  (then
                    (local.set $cur
                      (call $expr_subst_levels
                        (local.get $r_rhs)
                        (call $r2_decl_lparams_off (local.get $decl_id))
                        (local.get $lvls_off)
                        (local.get $lvls_len)))
                    ;; Apply params, motives, minors: arg[0 .. num_pmm - 1]
                    (local.set $i (i32.const 0))
                    (block $pmm_done
                      (loop $pmm
                        (br_if $pmm_done (i32.ge_u (local.get $i) (local.get $num_pmm)))
                        (local.set $tmp
                          (i32.load
                            (i32.sub (local.get $sp_rec)
                              (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))))
                        (local.set $cur (call $expr_mk_app (local.get $cur) (local.get $tmp)))
                        (local.set $i (i32.add (local.get $i) (i32.const 1)))
                        (br $pmm)
                      )
                    )
                    ;; Apply constructor fields
                    (if (local.get $is_nat_lit)
                      (then
                        (if (local.get $nat_pred)
                          (then
                            (local.set $cur (call $expr_mk_app (local.get $cur) (local.get $nat_pred)))
                          )
                        )
                      )
                      (else
                        (local.set $i (i32.const 0))
                        (block $cf_done
                          (loop $cf
                            (br_if $cf_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                            (local.set $tmp
                              (i32.load
                                (i32.sub (local.get $sp_major_end)
                                  (i32.shl (i32.add (i32.add (local.get $num_params) (local.get $i)) (i32.const 1)) (i32.const 2)))))
                            (local.set $cur (call $expr_mk_app (local.get $cur) (local.get $tmp)))
                            (local.set $i (i32.add (local.get $i) (i32.const 1)))
                            (br $cf)
                          )
                        )
                      )
                    )
                    ;; Pop major_idx + 1 args from Rec's spine, leaving remaining args on stack
                    (global.set $g_sp_a
                      (i32.sub (local.get $sp_rec)
                        (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2))))
                    (local.set $reduced (i32.const 1))
                    (call $stat_inc (i32.const 0x18))
                    (br $main)
                  )
                )

                ;; Restore stack after unsuccessful major unwind
                (global.set $g_sp_a (local.get $sp_rec))

                ;; K-like reduction: Rec.k_rule != 0, 1 rule with 0 fields, 1 minor, major_ty : Prop
                (if (i32.and
                      (i32.ne (call $r2_decl_extra6 (local.get $decl_id)) (i32.const 0)) ;; k_rule != 0
                      (i32.and
                        (i32.eq (local.get $num_rules) (i32.const 1))
                        (i32.eq (local.get $num_minors) (i32.const 1))))
                  (then
                    (local.set $r_ctor    (i32.load (local.get $rules_off)))
                    (local.set $r_nfields (i32.load (i32.add (local.get $rules_off) (i32.const 4))))
                    (if (i32.eqz (local.get $r_nfields))
                      (then
                        (local.set $major_ty (call $infer_type (local.get $major)))
                        (if (local.get $major_ty)
                          (then
                            (if (call $is_prop (local.get $major_ty))
                              (then
                                (local.set $k_ok (i32.const 1))
                                (if (i32.gt_u (local.get $num_indices) (i32.const 0))
                                  (then
                                    ;; Verify ctor(params) has type def-eq to major_ty
                                    (local.set $k_ok (i32.const 0))
                                    (local.set $ctor_decl (call $env_find (local.get $r_ctor)))
                                    (if (local.get $ctor_decl)
                                      (then
                                        (local.set $ctor_lp_len (call $r2_decl_lparams_len (local.get $ctor_decl)))
                                        (if (i32.or
                                              (i32.eq (local.get $lvls_len) (local.get $ctor_lp_len))
                                              (i32.eq (local.get $lvls_len) (i32.add (local.get $ctor_lp_len) (i32.const 1))))
                                          (then
                                            (local.set $ctor_lvls_off
                                              (select
                                                (local.get $lvls_off)
                                                (i32.add (local.get $lvls_off) (i32.const 4))
                                                (i32.eq (local.get $lvls_len) (local.get $ctor_lp_len))))
                                            (local.set $ctor_app
                                              (call $expr_mk_const (local.get $r_ctor) (local.get $ctor_lvls_off) (local.get $ctor_lp_len)))
                                            (local.set $i (i32.const 0))
                                            (block $kp_done
                                              (loop $kp
                                                (br_if $kp_done (i32.ge_u (local.get $i) (local.get $num_params)))
                                                (local.set $tmp
                                                  (i32.load
                                                    (i32.sub (local.get $sp_rec)
                                                      (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))))
                                                (local.set $ctor_app (call $expr_mk_app (local.get $ctor_app) (local.get $tmp)))
                                                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                                (br $kp)
                                              )
                                            )
                                            (local.set $ctor_ty (call $infer_type (local.get $ctor_app)))
                                            (if (local.get $ctor_ty)
                                              (then
                                                (local.set $k_ok (call $is_def_eq (local.get $ctor_ty) (local.get $major_ty)))
                                              )
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                                (if (local.get $k_ok)
                                  (then
                                    ;; Reduce directly to the single minor premise arg[num_params + num_motives]
                                    (local.set $cur
                                      (i32.load
                                        (i32.sub (local.get $sp_rec)
                                          (i32.shl (i32.add (i32.add (local.get $num_params) (local.get $num_motives)) (i32.const 1)) (i32.const 2)))))
                                    (global.set $g_sp_a
                                      (i32.sub (local.get $sp_rec)
                                        (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2))))
                                    (local.set $reduced (i32.const 1))
                                    (call $stat_inc (i32.const 0x18))
                                    (br $main)
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )

                (br $done)
              )
            )

            ;; 6b. Quotient reduction: Quot.lift α r β f h (Quot.mk _ _ a) -> f a
            (if (i32.eq (local.get $kind) (i32.const 5)) ;; Quot
              (then
                (if (i32.and
                      (i32.ge_u (local.get $nargs) (i32.const 6))
                      (call $r2_name_is_quot_lift (call $r2_expr_a (local.get $cur))))
                  (then
                    (local.set $sp_rec (global.get $g_sp_a))
                    ;; q = arg[5]
                    (local.set $major (i32.load (i32.sub (local.get $sp_rec) (i32.const 24))))
                    (local.set $major_whnf (call $whnf (local.get $major)))

                    ;; Unwind major_whnf above sp_rec
                    (local.set $m_cur (local.get $major_whnf))
                    (block $qu_done
                      (loop $qu
                        (local.set $m_tag (call $r2_expr_tag (local.get $m_cur)))
                        (if (i32.eq (local.get $m_tag) (i32.const 11)) ;; MData
                          (then
                            (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                            (br $qu)
                          )
                        )
                        (if (i32.eq (local.get $m_tag) (i32.const 4)) ;; App
                          (then
                            (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $m_cur))))
                              (then
                                (global.set $g_sp_a (local.get $base_sp))
                                (return (local.get $e))
                              )
                            )
                            (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                            (br $qu)
                          )
                        )
                        (br $qu_done)
                      )
                    )
                    (local.set $sp_major_end (global.get $g_sp_a))
                    (local.set $m_nargs (i32.shr_u (i32.sub (local.get $sp_major_end) (local.get $sp_rec)) (i32.const 2)))

                    (if (i32.and
                          (i32.eq (local.get $m_nargs) (i32.const 3))
                          (i32.and
                            (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3))
                            (call $r2_name_is_quot_mk (call $r2_expr_a (local.get $m_cur)))))
                      (then
                        ;; f = arg[3] at sp_rec - 16; a = q_arg[2] at sp_major_end - 12
                        (local.set $cur
                          (call $expr_mk_app
                            (i32.load (i32.sub (local.get $sp_rec) (i32.const 16)))
                            (i32.load (i32.sub (local.get $sp_major_end) (i32.const 12)))))
                        ;; Pop 6 args from Quot.lift spine
                        (global.set $g_sp_a (i32.sub (local.get $sp_rec) (i32.const 24)))
                        (local.set $reduced (i32.const 1))
                        (call $stat_inc (i32.const 0x18))
                        (br $main)
                      )
                    )
                    (global.set $g_sp_a (local.get $sp_rec))
                  )
                )
              )
            )
          )
        )

        (br $done)
      )
    )

    ;; If nothing reduced at all, return original e without rebuilding Apps
    (if (i32.eqz (local.get $reduced))
      (then
        (global.set $g_sp_a (local.get $base_sp))
        (return (local.get $e))
      )
    )

    ;; Rebuild App spine from remaining args on Work Stack A
    (block $reb_done
      (loop $reb
        (br_if $reb_done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
        (local.set $cur (call $expr_mk_app (local.get $cur) (i32.load (global.get $g_sp_a))))
        (br $reb)
      )
    )
    (local.get $cur)
  )

  ;; ---------------------------------------------------------------------------
  ;; Delta unfolding helpers
  ;; ---------------------------------------------------------------------------
  ;; Returns DeclId if head of e (walking App/MData) is a reducible Def (kind==2, hints!=0), else 0
  (func $r2_get_def_decl (param $e i32) (result i32)
    (local $cur i32)
    (local $tag i32)
    (local $decl_id i32)
    (local.set $cur (local.get $e))
    (block $done
      (loop $lp
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (if (i32.or (i32.eq (local.get $tag) (i32.const 4))
                    (i32.eq (local.get $tag) (i32.const 11)))
          (then
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $lp)
          )
        )
        (br $done)
      )
    )
    (if (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 3)) ;; Const
      (then (return (i32.const 0)))
    )
    (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
    (if (i32.eqz (local.get $decl_id))
      (then (return (i32.const 0)))
    )
    (if (i32.ne (call $r2_decl_kind (local.get $decl_id)) (i32.const 2)) ;; Def
      (then (return (i32.const 0)))
    )
    (if (i32.eqz (call $r2_decl_hints (local.get $decl_id))) ;; opaque hint == 0
      (then (return (i32.const 0)))
    )
    (local.get $decl_id)
  )

  ;; Unfolds head Def of e by one step and re-applies its App spine. Returns 0 if not reducible Def.
  (func $r2_unfold_def_step (param $e i32) (result i32)
    (local $base_sp i32)
    (local $cur i32)
    (local $tag i32)
    (local $decl_id i32)
    (local $val i32)

    (local.set $base_sp (global.get $g_sp_a))
    (local.set $cur (local.get $e))

    (block $uw_done
      (loop $uw
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (if (i32.eq (local.get $tag) (i32.const 11)) ;; MData
          (then
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $uw)
          )
        )
        (if (i32.eq (local.get $tag) (i32.const 4)) ;; App
          (then
            (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $cur))))
              (then
                (global.set $g_sp_a (local.get $base_sp))
                (return (i32.const 0))
              )
            )
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $uw)
          )
        )
        (br $uw_done)
      )
    )

    (if (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 3))
      (then
        (global.set $g_sp_a (local.get $base_sp))
        (return (i32.const 0))
      )
    )
    (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
    (if (i32.eqz (local.get $decl_id))
      (then
        (global.set $g_sp_a (local.get $base_sp))
        (return (i32.const 0))
      )
    )
    (if (i32.or
          (i32.ne (call $r2_decl_kind (local.get $decl_id)) (i32.const 2))
          (i32.eqz (call $r2_decl_hints (local.get $decl_id))))
      (then
        (global.set $g_sp_a (local.get $base_sp))
        (return (i32.const 0))
      )
    )

    (local.set $val
      (call $expr_subst_levels
        (call $r2_decl_value (local.get $decl_id))
        (call $r2_decl_lparams_off (local.get $decl_id))
        (call $r2_expr_b (local.get $cur))
        (call $r2_expr_c (local.get $cur))))

    (block $reb_done
      (loop $reb
        (br_if $reb_done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
        (local.set $val (call $expr_mk_app (local.get $val) (i32.load (global.get $g_sp_a))))
        (br $reb)
      )
    )
    (call $stat_inc (i32.const 0x18))
    (local.get $val)
  )

  ;; ---------------------------------------------------------------------------
  ;; $whnf(e: i32) -> i32
  ;; Full WHNF with WHNF Cache (0x02400000, mask 0x7FFF)
  ;; ---------------------------------------------------------------------------
  (func $whnf (param $e i32) (result i32)
    (local $slot i32)
    (local $cur i32)
    (local $next i32)
    (local $use_cache i32)

    (if (i32.eqz (local.get $e))
      (then (return (i32.const 0)))
    )

    (local.set $use_cache (i32.eqz (global.get $g_lctx_sp)))
    (if (local.get $use_cache)
      (then
        (local.set $slot
          (i32.add
            (i32.const 0x02400000)
            (i32.shl
              (i32.and
                (i32.shr_u (i32.mul (local.get $e) (i32.const 0x9E3779B1)) (i32.const 16))
                (i32.const 0x7FFF))
              (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $slot)) (local.get $e))
              (i32.eq (i32.load (i32.add (local.get $slot) (i32.const 8))) (global.get $g_cache_epoch)))
          (then
            (return (i32.load (i32.add (local.get $slot) (i32.const 4))))
          )
        )
      )
    )

    (local.set $cur (local.get $e))
    (block $done
      (loop $lp
        (local.set $cur (call $whnf_core (local.get $cur)))
        (local.set $next (call $r2_unfold_def_step (local.get $cur)))
        (if (local.get $next)
          (then
            (local.set $cur (local.get $next))
            (br $lp)
          )
        )
        (br $done)
      )
    )

    (if (local.get $use_cache)
      (then
        (i32.store (local.get $slot) (local.get $e))
        (i32.store (i32.add (local.get $slot) (i32.const 4)) (local.get $cur))
        (i32.store (i32.add (local.get $slot) (i32.const 8)) (global.get $g_cache_epoch))
        (i32.store (i32.add (local.get $slot) (i32.const 12)) (i32.const 0))
      )
    )

    (local.get $cur)
  )

  ;; ---------------------------------------------------------------------------
  ;; $is_prop(e: i32) -> i32
  ;; Returns 1 if type_of(e) reduces to Sort(0), else 0
  ;; ---------------------------------------------------------------------------
  (func $is_prop (param $e i32) (result i32)
    (local $ty i32)
    (if (i32.eqz (local.get $e))
      (then (return (i32.const 0)))
    )
    (local.set $ty (call $infer_type (local.get $e)))
    (if (i32.eqz (local.get $ty))
      (then (return (i32.const 0)))
    )
    (local.set $ty (call $whnf (local.get $ty)))
    (if (i32.eq (call $r2_expr_tag (local.get $ty)) (i32.const 2)) ;; Sort
      (then
        (return (call $level_is_zero (call $r2_expr_a (local.get $ty))))
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Optimistic structural comparison of two Const/App spines without unfolding
  ;; ---------------------------------------------------------------------------
  (func $r2_is_def_eq_args (param $e1 i32) (param $e2 i32) (result i32)
    (local $t1 i32)
    (local $t2 i32)
    (if (i32.eq (local.get $e1) (local.get $e2))
      (then (return (i32.const 1)))
    )
    (local.set $t1 (call $r2_expr_tag (local.get $e1)))
    (local.set $t2 (call $r2_expr_tag (local.get $e2)))
    (if (i32.ne (local.get $t1) (local.get $t2))
      (then (return (i32.const 0)))
    )
    (if (i32.eq (local.get $t1) (i32.const 4)) ;; App
      (then
        (if (i32.eqz (call $r2_is_def_eq_args (call $r2_expr_a (local.get $e1)) (call $r2_expr_a (local.get $e2))))
          (then (return (i32.const 0)))
        )
        (return (call $is_def_eq (call $r2_expr_b (local.get $e1)) (call $r2_expr_b (local.get $e2))))
      )
    )
    (if (i32.eq (local.get $t1) (i32.const 3)) ;; Const
      (then
        (if (i32.ne (call $r2_expr_a (local.get $e1)) (call $r2_expr_a (local.get $e2)))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_levels_equiv
            (call $r2_expr_b (local.get $e1)) (call $r2_expr_c (local.get $e1))
            (call $r2_expr_b (local.get $e2)) (call $r2_expr_c (local.get $e2))))
      )
    )
    (i32.const 0)
  )

  ;; Compare a LitNat expr against a non-LitNat expr (Nat.zero / Nat.succ x)
  (func $r2_def_eq_lit_nat (param $lit i32) (param $other i32) (result i32)
    (local $lo i32)
    (local $hi i32)
    (local $fn i32)
    (local $pred i32)
    (local.set $lo (call $r2_expr_a (local.get $lit)))
    (local.set $hi (call $r2_expr_b (local.get $lit)))
    (if (i32.and (i32.eqz (local.get $lo)) (i32.eqz (local.get $hi)))
      (then
        (if (i32.eq (call $r2_expr_tag (local.get $other)) (i32.const 3)) ;; Const
          (then
            (if (i32.and
                  (i32.eqz (call $r2_expr_c (local.get $other)))
                  (call $r2_name_is_nat_zero (call $r2_expr_a (local.get $other))))
              (then (return (i32.const 1)))
            )
          )
        )
        (return (i32.const 0))
      )
    )
    ;; Non-zero: must be App(Const(Nat.succ, []), arg)
    (if (i32.eq (call $r2_expr_tag (local.get $other)) (i32.const 4)) ;; App
      (then
        (local.set $fn (call $r2_expr_a (local.get $other)))
        (if (i32.and
              (i32.eq (call $r2_expr_tag (local.get $fn)) (i32.const 3))
              (i32.and
                (i32.eqz (call $r2_expr_c (local.get $fn)))
                (call $r2_name_is_nat_succ (call $r2_expr_a (local.get $fn)))))
          (then
            (local.set $pred
              (call $expr_mk_lit_nat
                (i32.sub (local.get $lo) (i32.const 1))
                (i32.sub (local.get $hi) (i32.eqz (local.get $lo)))))
            (return (call $is_def_eq (local.get $pred) (call $r2_expr_b (local.get $other))))
          )
        )
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Core definitional equality (without cache wrapper)
  ;; ---------------------------------------------------------------------------
  (func $r2_is_def_eq_core (param $e1 i32) (param $e2 i32) (result i32)
    (local $a i32)
    (local $b i32)
    (local $ta i32)
    (local $tb i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $da i32)
    (local $db i32)
    (local $ha i32)
    (local $hb i32)
    (local $fvar i32)
    (local $fv_e i32)
    (local $res i32)

    ;; 1. Reduce both with whnf_core
    (local.set $a (call $whnf_core (local.get $e1)))
    (local.set $b (call $whnf_core (local.get $e2)))
    (if (i32.eq (local.get $a) (local.get $b))
      (then (return (i32.const 1)))
    )

    ;; 2. Proof irrelevance: if e1 : P, e2 : Q, P : Prop, and P =def= Q -> 1
    ;;    Skip for Sort (2) and ForallE (6) since they are types, never proofs of a Prop
    (local.set $ta (call $r2_expr_tag (local.get $a)))
    (local.set $tb (call $r2_expr_tag (local.get $b)))
    (if (i32.and
          (i32.and (i32.ne (local.get $ta) (i32.const 2)) (i32.ne (local.get $ta) (i32.const 6)))
          (i32.and (i32.ne (local.get $tb) (i32.const 2)) (i32.ne (local.get $tb) (i32.const 6))))
      (then
        (local.set $t1 (call $infer_type (local.get $a)))
        (if (local.get $t1)
          (then
            (if (call $is_prop (local.get $t1))
              (then
                (local.set $t2 (call $infer_type (local.get $b)))
                (if (local.get $t2)
                  (then
                    (if (call $is_def_eq (local.get $t1) (local.get $t2))
                      (then (return (i32.const 1)))
                    )
                  )
                )
              )
            )
          )
        )
      )
    )

    ;; 3. Lazy delta unfolding loop (unfold higher reducibility height first)
    (block $delta_done
      (loop $delta_lp
        (if (i32.eq (local.get $a) (local.get $b))
          (then (return (i32.const 1)))
        )
        (local.set $da (call $r2_get_def_decl (local.get $a)))
        (local.set $db (call $r2_get_def_decl (local.get $b)))

        ;; Neither is a reducible Def -> both are in full WHNF
        (if (i32.and (i32.eqz (local.get $da)) (i32.eqz (local.get $db)))
          (then (br $delta_done))
        )

        ;; Both are reducible Defs
        (if (i32.and (i32.ne (local.get $da) (i32.const 0)) (i32.ne (local.get $db) (i32.const 0)))
          (then
            (if (i32.eq (local.get $da) (local.get $db))
              (then
                ;; Same Def: try optimistic structural arg comparison first
                (if (call $r2_is_def_eq_args (local.get $a) (local.get $b))
                  (then (return (i32.const 1)))
                )
                ;; Fallback: unfold both one step
                (local.set $a (call $whnf_core (call $r2_unfold_def_step (local.get $a))))
                (local.set $b (call $whnf_core (call $r2_unfold_def_step (local.get $b))))
                (br $delta_lp)
              )
            )
            (local.set $ha (call $r2_decl_hints (local.get $da)))
            (local.set $hb (call $r2_decl_hints (local.get $db)))
            (if (i32.gt_u (local.get $ha) (local.get $hb))
              (then
                (local.set $a (call $whnf_core (call $r2_unfold_def_step (local.get $a))))
                (br $delta_lp)
              )
            )
            (if (i32.gt_u (local.get $hb) (local.get $ha))
              (then
                (local.set $b (call $whnf_core (call $r2_unfold_def_step (local.get $b))))
                (br $delta_lp)
              )
            )
            ;; Equal heights: unfold both
            (local.set $a (call $whnf_core (call $r2_unfold_def_step (local.get $a))))
            (local.set $b (call $whnf_core (call $r2_unfold_def_step (local.get $b))))
            (br $delta_lp)
          )
        )

        ;; Only a is a reducible Def
        (if (local.get $da)
          (then
            (local.set $a (call $whnf_core (call $r2_unfold_def_step (local.get $a))))
            (br $delta_lp)
          )
        )

        ;; Only b is a reducible Def
        (local.set $b (call $whnf_core (call $r2_unfold_def_step (local.get $b))))
        (br $delta_lp)
      )
    )

    ;; 4. Structural comparison & Eta expansion (a and b are now in full WHNF)
    (if (i32.eq (local.get $a) (local.get $b))
      (then (return (i32.const 1)))
    )
    (local.set $ta (call $r2_expr_tag (local.get $a)))
    (local.set $tb (call $r2_expr_tag (local.get $b)))

    ;; 4a. Eta expansion: Lam vs non-Lam
    (if (i32.and (i32.eq (local.get $ta) (i32.const 5)) (i32.ne (local.get $tb) (i32.const 5)))
      (then
        (local.set $fvar
          (call $lctx_push
            (call $r2_expr_a (local.get $a))
            (call $r2_expr_b (local.get $a))
            (i32.const 0)
            (call $r2_expr_d (local.get $a))))
        (if (i32.eqz (local.get $fvar)) (then (return (i32.const 0))))
        (local.set $fv_e (call $expr_mk_fvar (local.get $fvar)))
        (local.set $res
          (call $is_def_eq
            (call $expr_instantiate1 (call $r2_expr_c (local.get $a)) (local.get $fv_e))
            (call $expr_mk_app (local.get $b) (local.get $fv_e))))
        (call $lctx_pop)
        (return (local.get $res))
      )
    )
    ;; Symmetric Eta: non-Lam vs Lam
    (if (i32.and (i32.ne (local.get $ta) (i32.const 5)) (i32.eq (local.get $tb) (i32.const 5)))
      (then
        (local.set $fvar
          (call $lctx_push
            (call $r2_expr_a (local.get $b))
            (call $r2_expr_b (local.get $b))
            (i32.const 0)
            (call $r2_expr_d (local.get $b))))
        (if (i32.eqz (local.get $fvar)) (then (return (i32.const 0))))
        (local.set $fv_e (call $expr_mk_fvar (local.get $fvar)))
        (local.set $res
          (call $is_def_eq
            (call $expr_mk_app (local.get $a) (local.get $fv_e))
            (call $expr_instantiate1 (call $r2_expr_c (local.get $b)) (local.get $fv_e))))
        (call $lctx_pop)
        (return (local.get $res))
      )
    )

    ;; 4b. LitNat vs Nat.zero / Nat.succ
    (if (i32.and (i32.eq (local.get $ta) (i32.const 8)) (i32.ne (local.get $tb) (i32.const 8)))
      (then (return (call $r2_def_eq_lit_nat (local.get $a) (local.get $b))))
    )
    (if (i32.and (i32.ne (local.get $ta) (i32.const 8)) (i32.eq (local.get $tb) (i32.const 8)))
      (then (return (call $r2_def_eq_lit_nat (local.get $b) (local.get $a))))
    )

    ;; 4c. Different tags -> not def-eq
    (if (i32.ne (local.get $ta) (local.get $tb))
      (then (return (i32.const 0)))
    )

    ;; 4d. Same tag structural comparison
    ;; BVar (0) or FVar (1)
    (if (i32.or (i32.eq (local.get $ta) (i32.const 0)) (i32.eq (local.get $ta) (i32.const 1)))
      (then (return (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
    )

    ;; Sort (2)
    (if (i32.eq (local.get $ta) (i32.const 2))
      (then (return (call $level_is_equiv (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
    )

    ;; Const (3)
    (if (i32.eq (local.get $ta) (i32.const 3))
      (then
        (if (i32.ne (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_levels_equiv
            (call $r2_expr_b (local.get $a)) (call $r2_expr_c (local.get $a))
            (call $r2_expr_b (local.get $b)) (call $r2_expr_c (local.get $b))))
      )
    )

    ;; App (4)
    (if (i32.eq (local.get $ta) (i32.const 4))
      (then
        (if (i32.eqz (call $is_def_eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b))))
          (then (return (i32.const 0)))
        )
        (return (call $is_def_eq (call $r2_expr_b (local.get $a)) (call $r2_expr_b (local.get $b))))
      )
    )

    ;; Lam (5) or ForallE (6)
    (if (i32.or (i32.eq (local.get $ta) (i32.const 5)) (i32.eq (local.get $ta) (i32.const 6)))
      (then
        ;; Check domain equality
        (if (i32.eqz (call $is_def_eq (call $r2_expr_b (local.get $a)) (call $r2_expr_b (local.get $b))))
          (then (return (i32.const 0)))
        )
        (local.set $fvar
          (call $lctx_push
            (call $r2_expr_a (local.get $a))
            (call $r2_expr_b (local.get $a))
            (i32.const 0)
            (call $r2_expr_d (local.get $a))))
        (if (i32.eqz (local.get $fvar)) (then (return (i32.const 0))))
        (local.set $fv_e (call $expr_mk_fvar (local.get $fvar)))
        (local.set $res
          (call $is_def_eq
            (call $expr_instantiate1 (call $r2_expr_c (local.get $a)) (local.get $fv_e))
            (call $expr_instantiate1 (call $r2_expr_c (local.get $b)) (local.get $fv_e))))
        (call $lctx_pop)
        (return (local.get $res))
      )
    )

    ;; LitNat (8)
    (if (i32.eq (local.get $ta) (i32.const 8))
      (then
        (return
          (i32.and
            (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
            (i32.eq (call $r2_expr_b (local.get $a)) (call $r2_expr_b (local.get $b)))))
      )
    )

    ;; LitStr (9)
    (if (i32.eq (local.get $ta) (i32.const 9))
      (then (return (call $r2_str_eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
    )

    ;; Proj (10)
    (if (i32.eq (local.get $ta) (i32.const 10))
      (then
        (if (i32.ne (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
          (then (return (i32.const 0)))
        )
        (if (i32.ne (call $r2_expr_b (local.get $a)) (call $r2_expr_b (local.get $b)))
          (then (return (i32.const 0)))
        )
        (return (call $is_def_eq (call $r2_expr_c (local.get $a)) (call $r2_expr_c (local.get $b))))
      )
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; $is_def_eq(e1: i32, e2: i32) -> i32
  ;; Memoized definitional equality (IsDefEq Cache at 0x02600000, mask 0x7FFF)
  ;; ---------------------------------------------------------------------------
  (func $is_def_eq (param $e1 i32) (param $e2 i32) (result i32)
    (local $h i32)
    (local $slot i32)
    (local $cached i32)
    (local $use_cache i32)
    (local $res i32)

    (call $stat_inc (i32.const 0x1C)) ;; defeq_calls

    (if (i32.eq (local.get $e1) (local.get $e2))
      (then (return (i32.const 1)))
    )
    (if (i32.or (i32.eqz (local.get $e1)) (i32.eqz (local.get $e2)))
      (then (return (i32.const 0)))
    )

    (local.set $use_cache (i32.eqz (global.get $g_lctx_sp)))
    (if (local.get $use_cache)
      (then
        (local.set $h
          (i32.xor
            (i32.mul (local.get $e1) (i32.const 0x9E3779B1))
            (i32.mul (local.get $e2) (i32.const 0x85EBCA6B))))
        (local.set $slot
          (i32.add
            (i32.const 0x02600000)
            (i32.shl
              (i32.and (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16))) (i32.const 0x7FFF))
              (i32.const 4))))
        (local.set $cached (i32.load (i32.add (local.get $slot) (i32.const 8))))
        (if (i32.and
              (i32.ne (local.get $cached) (i32.const 0))
              (i32.and
                (i32.eq (i32.load (local.get $slot)) (local.get $e1))
                (i32.and
                  (i32.eq (i32.load (i32.add (local.get $slot) (i32.const 4))) (local.get $e2))
                  (i32.eq (i32.load (i32.add (local.get $slot) (i32.const 12))) (global.get $g_cache_epoch)))))
          (then
            (call $stat_inc (i32.const 0x20)) ;; defeq_hits
            (return (i32.sub (local.get $cached) (i32.const 1)))
          )
        )
      )
    )

    (local.set $res (call $r2_is_def_eq_core (local.get $e1) (local.get $e2)))

    (if (local.get $use_cache)
      (then
        (i32.store (local.get $slot) (local.get $e1))
        (i32.store (i32.add (local.get $slot) (i32.const 4)) (local.get $e2))
        (i32.store (i32.add (local.get $slot) (i32.const 8)) (i32.add (local.get $res) (i32.const 1)))
        (i32.store (i32.add (local.get $slot) (i32.const 12)) (global.get $g_cache_epoch))
      )
    )

    (local.get $res)
  )
