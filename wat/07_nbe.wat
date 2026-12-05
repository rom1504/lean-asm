  ;; ===========================================================================
  ;; 07_nbe.wat — Track 4 (Wave 7 Approach A): Closure-Machine / NbE Evaluator
  ;; ===========================================================================
  ;; Zero-transient-Expr reduction via closures & semantic values in the upper
  ;; half of Work Stack A (0x3A800000 .. 0x3AFFFFF0, 8 MiB; canary 0x3AFFFFFC).
  ;;
  ;; Value node (16 bytes): [+0 tag, +4 a, +8 b, +12 c]
  ;;   0 = VSort(lvl)
  ;;   1 = VClos(lam_expr_id, env_ptr)
  ;;   2 = VPi(forall_expr_id, env_ptr)
  ;;   3 = VNeutralVar(idx, kind)      ;; kind: 0=deBruijn level, 1=FVar, 2=unbound BVar
  ;;   4 = VNeutralConst(name_id, lvls_off, lvls_len)
  ;;   5 = VNeutralApp(head_val, arg_val)
  ;;   6 = VNat(expr_id_or_0, lo, hi)  ;; inline 64-bit unless expr_id!=0 && expr_c>0
  ;;   7 = VCtor(decl_id, args_ptr, nargs)
  ;;       args_ptr == 0 => lvls_len=0, nargs=0
  ;;       args_ptr != 0 => [+0 lvls_off, +4 lvls_len, +8 arg0, +12 arg1, ...]
  ;;   8 = VNeutralProj(sname, idx, struct_val)
  ;;   9 = VLitStr(expr_id)
  ;;
  ;; Env node (12 bytes): [+0 prev_env, +4 val_ptr, +8 depth]
  ;; ===========================================================================

  ;; Register $nbe_try_def_eq (slot 0) and $vm_try_eval_nat_rec (slot 1) into 02_reduce.wat's hook table
  (elem (table $t_r2_hooks) (i32.const 0) func $nbe_try_def_eq $vm_try_eval_nat_rec)

  (global $g_nbe_ptr      (mut i32) (i32.const 0x3A800000))
  (global $g_nbe_budgeted (mut i32) (i32.const 0))
  (global $g_nbe_steps    (mut i32) (i32.const 0))
  (global $g_nbe_depth    (mut i32) (i32.const 0))
  (global $g_nbe_abort    (mut i32) (i32.const 0))

  ;; ---------------------------------------------------------------------------
  ;; Arena & Node Allocators
  ;; ---------------------------------------------------------------------------
  (func $nbe_tick (result i32)
    (local $s i32)
    (if (global.get $g_nbe_abort) (then (return (i32.const 0))))
    (if (global.get $g_nbe_budgeted)
      (then
        (local.set $s (global.get $g_nbe_steps))
        (if (i32.eqz (local.get $s))
          (then
            (global.set $g_nbe_abort (i32.const 1))
            (return (i32.const 0))
          )
        )
        (global.set $g_nbe_steps (i32.sub (local.get $s) (i32.const 1)))
      )
    )
    (i32.const 1)
  )

  (func $nbe_alloc (param $bytes i32) (result i32)
    (local $ptr i32)
    (local $next i32)
    (if (global.get $g_nbe_abort) (then (return (i32.const 0))))
    (local.set $ptr (global.get $g_nbe_ptr))
    (local.set $next (i32.add (local.get $ptr) (local.get $bytes)))
    (if (global.get $g_nbe_budgeted)
      (then
        ;; 1 MiB arena budget for budgeted fast-path (no $set_error)
        (if (i32.gt_u (local.get $next) (i32.const 0x3A900000))
          (then
            (global.set $g_nbe_abort (i32.const 1))
            (return (i32.const 0))
          )
        )
      )
      (else
        (if (i32.gt_u (local.get $next) (i32.const 0x3AFFFFF0))
          (then
            (call $set_error (i32.const 1) (local.get $ptr) (local.get $bytes))
            (return (i32.const 0))
          )
        )
      )
    )
    (global.set $g_nbe_ptr (local.get $next))
    (local.get $ptr)
  )

  (func $nbe_mk_val (param $tag i32) (param $a i32) (param $b i32) (param $c i32) (result i32)
    (local $p i32)
    (local.set $p (call $nbe_alloc (i32.const 16)))
    (if (i32.eqz (local.get $p)) (then (return (i32.const 0))))
    (i32.store (local.get $p) (local.get $tag))
    (i32.store (i32.add (local.get $p) (i32.const 4)) (local.get $a))
    (i32.store (i32.add (local.get $p) (i32.const 8)) (local.get $b))
    (i32.store (i32.add (local.get $p) (i32.const 12)) (local.get $c))
    (local.get $p)
  )

  (func $nbe_env_push (param $prev i32) (param $val i32) (result i32)
    (local $p i32)
    (local $depth i32)
    (local.set $p (call $nbe_alloc (i32.const 12)))
    (if (i32.eqz (local.get $p)) (then (return (i32.const 0))))
    (if (local.get $prev)
      (then (local.set $depth (i32.add (i32.load (i32.add (local.get $prev) (i32.const 8))) (i32.const 1))))
      (else (local.set $depth (i32.const 1)))
    )
    (i32.store (local.get $p) (local.get $prev))
    (i32.store (i32.add (local.get $p) (i32.const 4)) (local.get $val))
    (i32.store (i32.add (local.get $p) (i32.const 8)) (local.get $depth))
    (local.get $p)
  )

  (func $nbe_env_lookup (param $env i32) (param $idx i32) (result i32)
    ;; Fast path for BVar(0)
    (if (i32.and (i32.eqz (local.get $idx)) (i32.ne (local.get $env) (i32.const 0)))
      (then (return (i32.load (i32.add (local.get $env) (i32.const 4)))))
    )
    (block $done
      (loop $lp
        (br_if $done (i32.eqz (local.get $env)))
        (if (i32.eqz (local.get $idx))
          (then (return (i32.load (i32.add (local.get $env) (i32.const 4)))))
        )
        (local.set $env (i32.load (local.get $env)))
        (local.set $idx (i32.sub (local.get $idx) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Low-level Expr / Decl / VNat / Bool helpers
  ;; ---------------------------------------------------------------------------
  (func $nbe_decl_name (param $did i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800004) (i32.shl (local.get $did) (i32.const 6))))
  )

  (func $nbe_vnat_is_big (param $v i32) (result i32)
    (local $eid i32)
    (local.set $eid (i32.load (i32.add (local.get $v) (i32.const 4))))
    (if (i32.eqz (local.get $eid)) (then (return (i32.const 0))))
    (i32.gt_u (call $r2_expr_c (local.get $eid)) (i32.const 0))
  )

  (func $nbe_vnat_to_u64 (param $v i32) (result i64)
    (i64.or
      (i64.extend_i32_u (i32.load (i32.add (local.get $v) (i32.const 8))))
      (i64.shl (i64.extend_i32_u (i32.load (i32.add (local.get $v) (i32.const 12)))) (i64.const 32)))
  )

  (func $nbe_vnat_from_u64 (param $u i64) (result i32)
    (call $nbe_mk_val
      (i32.const 6)
      (i32.const 0)
      (i32.wrap_i64 (local.get $u))
      (i32.wrap_i64 (i64.shr_u (local.get $u) (i64.const 32))))
  )

  (func $nbe_vnat_from_expr (param $e i32) (result i32)
    (if (i32.eqz (call $r2_expr_c (local.get $e)))
      (then
        (return (call $nbe_mk_val
          (i32.const 6)
          (local.get $e)
          (call $r2_expr_a (local.get $e))
          (call $r2_expr_b (local.get $e))))
      )
    )
    (call $nbe_mk_val (i32.const 6) (local.get $e) (i32.const 0) (i32.const -1))
  )

  (func $nbe_vnat_to_expr (param $v i32) (result i32)
    (local $eid i32)
    (local.set $eid (i32.load (i32.add (local.get $v) (i32.const 4))))
    (if (local.get $eid) (then (return (local.get $eid))))
    (call $expr_mk_lit_nat
      (i32.load (i32.add (local.get $v) (i32.const 8)))
      (i32.load (i32.add (local.get $v) (i32.const 12))))
  )

  (func $nbe_vnat_succ (param $v i32) (result i32)
    (local $u i64)
    (if (i32.eqz (call $nbe_vnat_is_big (local.get $v)))
      (then
        (local.set $u (call $nbe_vnat_to_u64 (local.get $v)))
        (if (i64.ne (local.get $u) (i64.const -1))
          (then (return (call $nbe_vnat_from_u64 (i64.add (local.get $u) (i64.const 1)))))
        )
      )
    )
    (call $nbe_vnat_from_expr (call $nat_succ (call $nbe_vnat_to_expr (local.get $v))))
  )

  (func $nbe_vnat_pred (param $v i32) (result i32)
    (local $u i64)
    (if (i32.eqz (call $nbe_vnat_is_big (local.get $v)))
      (then
        (local.set $u (call $nbe_vnat_to_u64 (local.get $v)))
        (if (i64.eqz (local.get $u)) (then (return (local.get $v))))
        (return (call $nbe_vnat_from_u64 (i64.sub (local.get $u) (i64.const 1))))
      )
    )
    (call $nbe_vnat_from_expr (call $nat_pred (call $nbe_vnat_to_expr (local.get $v))))
  )

  (func $nbe_mk_bool (param $is_true i32) (result i32)
    (local $nid i32)
    (local $did i32)
    (local.set $nid (call $r2_get_bool_name (local.get $is_true)))
    (local.set $did (call $env_find (local.get $nid)))
    (if (i32.and (i32.ne (local.get $did) (i32.const 0))
                 (i32.eq (call $r2_decl_kind (local.get $did)) (i32.const 7)))
      (then (return (call $nbe_mk_val (i32.const 7) (local.get $did) (i32.const 0) (i32.const 0))))
    )
    (call $nbe_mk_val (i32.const 4) (local.get $nid) (i32.const 0) (i32.const 0))
  )

  (func $nbe_apply_nat_bin (param $op i32) (param $v1 i32) (param $v2 i32) (result i32)
    (local $u1 i64)
    (local $u2 i64)
    (local $res i64)
    (local $e1 i32)
    (local $e2 i32)
    ;; Fast 64-bit inline path (ZERO Expr allocations!)
    (if (i32.and (i32.eqz (call $nbe_vnat_is_big (local.get $v1)))
                 (i32.eqz (call $nbe_vnat_is_big (local.get $v2))))
      (then
        (local.set $u1 (call $nbe_vnat_to_u64 (local.get $v1)))
        (local.set $u2 (call $nbe_vnat_to_u64 (local.get $v2)))
        ;; 3 = add
        (if (i32.eq (local.get $op) (i32.const 3))
          (then
            (local.set $res (i64.add (local.get $u1) (local.get $u2)))
            (if (i64.ge_u (local.get $res) (local.get $u1))
              (then (return (call $nbe_vnat_from_u64 (local.get $res))))
            )
          )
        )
        ;; 4 = sub (saturating)
        (if (i32.eq (local.get $op) (i32.const 4))
          (then
            (if (i64.gt_u (local.get $u1) (local.get $u2))
              (then (return (call $nbe_vnat_from_u64 (i64.sub (local.get $u1) (local.get $u2)))))
              (else (return (call $nbe_vnat_from_u64 (i64.const 0))))
            )
          )
        )
        ;; 5 = mul
        (if (i32.eq (local.get $op) (i32.const 5))
          (then
            (if (i64.eqz (local.get $u2))
              (then (return (call $nbe_vnat_from_u64 (i64.const 0))))
            )
            (local.set $res (i64.mul (local.get $u1) (local.get $u2)))
            (if (i64.eq (i64.div_u (local.get $res) (local.get $u2)) (local.get $u1))
              (then (return (call $nbe_vnat_from_u64 (local.get $res))))
            )
          )
        )
        ;; 10 = beq
        (if (i32.eq (local.get $op) (i32.const 10))
          (then (return (call $nbe_mk_bool (i64.eq (local.get $u1) (local.get $u2)))))
        )
        ;; 11 = ble
        (if (i32.eq (local.get $op) (i32.const 11))
          (then (return (call $nbe_mk_bool (i64.le_u (local.get $u1) (local.get $u2)))))
        )
      )
    )
    ;; Bignum / overflow fallback
    (local.set $e1 (call $nbe_vnat_to_expr (local.get $v1)))
    (local.set $e2 (call $nbe_vnat_to_expr (local.get $v2)))
    (if (i32.eq (local.get $op) (i32.const 3))  (then (return (call $nbe_vnat_from_expr (call $nat_add (local.get $e1) (local.get $e2))))))
    (if (i32.eq (local.get $op) (i32.const 4))  (then (return (call $nbe_vnat_from_expr (call $nat_sub (local.get $e1) (local.get $e2))))))
    (if (i32.eq (local.get $op) (i32.const 5))  (then (return (call $nbe_vnat_from_expr (call $nat_mul (local.get $e1) (local.get $e2))))))
    (if (i32.eq (local.get $op) (i32.const 10)) (then (return (call $nbe_mk_bool (call $nat_beq (local.get $e1) (local.get $e2))))))
    (if (i32.eq (local.get $op) (i32.const 11)) (then (return (call $nbe_mk_bool (call $nat_ble (local.get $e1) (local.get $e2))))))
    (i32.const 0)
  )

  ;; Append an evaluated argument to a VCtor node
  (func $nbe_ctor_append (param $vc i32) (param $vx i32) (result i32)
    (local $did i32)
    (local $old_ptr i32)
    (local $nargs i32)
    (local $new_ptr i32)
    (local $copy_bytes i32)
    (local.set $did     (i32.load (i32.add (local.get $vc) (i32.const 4))))
    (local.set $old_ptr (i32.load (i32.add (local.get $vc) (i32.const 8))))
    (local.set $nargs   (i32.load (i32.add (local.get $vc) (i32.const 12))))
    ;; Layout: [lvls_off, lvls_len, arg0..arg_{nargs-1}, vx]
    (local.set $new_ptr (call $nbe_alloc (i32.shl (i32.add (local.get $nargs) (i32.const 3)) (i32.const 2))))
    (if (i32.eqz (local.get $new_ptr)) (then (return (i32.const 0))))
    (if (local.get $old_ptr)
      (then
        (local.set $copy_bytes (i32.shl (i32.add (local.get $nargs) (i32.const 2)) (i32.const 2)))
        (memory.copy (local.get $new_ptr) (local.get $old_ptr) (local.get $copy_bytes))
      )
      (else
        (i32.store (local.get $new_ptr) (i32.const 0))
        (i32.store (i32.add (local.get $new_ptr) (i32.const 4)) (i32.const 0))
      )
    )
    (i32.store
      (i32.add (local.get $new_ptr) (i32.shl (i32.add (local.get $nargs) (i32.const 2)) (i32.const 2)))
      (local.get $vx))
    (call $nbe_mk_val (i32.const 7) (local.get $did) (local.get $new_ptr) (i32.add (local.get $nargs) (i32.const 1)))
  )

  ;; ---------------------------------------------------------------------------
  ;; Recursor / Iota reduction (Nat.rec iterative fast-path + general Rec)
  ;; Returns reduced value ptr, or 0 if not reducible (stuck / under-applied).
  ;; ---------------------------------------------------------------------------
  (func $nbe_try_rec (param $vf i32) (param $vx i32) (result i32)
    (local $cur i32)
    (local $depth i32)
    (local $did i32)
    (local $num_params i32)
    (local $num_indices i32)
    (local $num_motives i32)
    (local $num_minors i32)
    (local $num_pmm i32)
    (local $major_idx i32)
    (local $rules_off i32)
    (local $num_rules i32)
    (local $saved_ptr i32)
    (local $args_buf i32)
    (local $i i32)
    (local $vtag i32)
    ;; Nat.rec iterative locals
    (local $n i64)
    (local $k i64)
    (local $acc i32)
    (local $succ_fn i32)
    ;; General Rec locals
    (local $ctor_did i32)
    (local $ctor_name i32)
    (local $ctor_params i32)
    (local $ctor_args i32)
    (local $r_addr i32)
    (local $r_nfields i32)
    (local $r_rhs i32)
    (local $lvls_off i32)
    (local $lvls_len i32)

    ;; Walk neutral spine to head (zero allocations)
    (local.set $cur (local.get $vf))
    (local.set $depth (i32.const 0))
    (block $walk_done
      (loop $walk
        (br_if $walk_done (i32.ne (i32.load (local.get $cur)) (i32.const 5))) ;; VNeutralApp
        (local.set $cur (i32.load (i32.add (local.get $cur) (i32.const 4))))
        (local.set $depth (i32.add (local.get $depth) (i32.const 1)))
        (br $walk)
      )
    )
    ;; Head must be VNeutralConst (4) pointing to a Rec decl (kind == 8)
    (if (i32.ne (i32.load (local.get $cur)) (i32.const 4)) (then (return (i32.const 0))))
    (local.set $did (call $env_find (i32.load (i32.add (local.get $cur) (i32.const 4)))))
    (if (i32.eqz (local.get $did)) (then (return (i32.const 0))))
    (if (i32.ne (call $r2_decl_kind (local.get $did)) (i32.const 8)) (then (return (i32.const 0))))

    (local.set $num_params  (call $r2_decl_hints  (local.get $did)))
    (local.set $num_indices (call $r2_decl_extra1 (local.get $did)))
    (local.set $num_motives (call $r2_decl_extra2 (local.get $did)))
    (local.set $num_minors  (call $r2_decl_extra3 (local.get $did)))
    (local.set $num_pmm
      (i32.add (i32.add (local.get $num_params) (local.get $num_motives)) (local.get $num_minors)))
    (local.set $major_idx (i32.add (local.get $num_pmm) (local.get $num_indices)))

    ;; Fire only when vx is exactly the major premise (depth == major_idx)
    (if (i32.ne (local.get $depth) (local.get $major_idx)) (then (return (i32.const 0))))

    (local.set $vtag (i32.load (local.get $vx)))
    (if (i32.and (i32.ne (local.get $vtag) (i32.const 6)) (i32.ne (local.get $vtag) (i32.const 7)))
      (then (return (i32.const 0)))
    )

    ;; Collect args[0..major_idx-1] from spine into transient buffer
    (local.set $saved_ptr (global.get $g_nbe_ptr))
    (local.set $args_buf (call $nbe_alloc (i32.shl (local.get $major_idx) (i32.const 2))))
    (if (i32.eqz (local.get $args_buf)) (then (return (i32.const 0))))
    (local.set $cur (local.get $vf))
    (local.set $i (local.get $major_idx))
    (block $col_done
      (loop $col
        (br_if $col_done (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (i32.store
          (i32.add (local.get $args_buf) (i32.shl (local.get $i) (i32.const 2)))
          (i32.load (i32.add (local.get $cur) (i32.const 8))))
        (local.set $cur (i32.load (i32.add (local.get $cur) (i32.const 4))))
        (br $col)
      )
    )
    ;; $cur is now the VNeutralConst head again
    (local.set $lvls_off  (i32.load (i32.add (local.get $cur) (i32.const 8))))
    (local.set $lvls_len  (i32.load (i32.add (local.get $cur) (i32.const 12))))
    ;; Verify universe level arity matches Rec decl
    (if (i32.ne (local.get $lvls_len) (call $r2_decl_lparams_len (local.get $did)))
      (then
        (if (global.get $g_nbe_budgeted) (then (global.set $g_nbe_abort (i32.const 1))))
        (global.set $g_nbe_ptr (local.get $saved_ptr))
        (return (i32.const 0))
      )
    )
    (local.set $rules_off (call $r2_decl_extra4 (local.get $did)))
    (local.set $num_rules (call $r2_decl_extra5 (local.get $did)))

    ;; --- Fast Iterative Nat.rec on inline 64-bit VNat (O(1) Wasm stack, 0 Expr allocs) ---
    (if (i32.eq (local.get $vtag) (i32.const 6)) ;; VNat
      (then
        (if (i32.and
              (i32.eqz (call $nbe_vnat_is_big (local.get $vx)))
              (i32.and
                (i32.and (i32.eqz (local.get $num_params)) (i32.eq (local.get $num_motives) (i32.const 1)))
                (i32.and (i32.eq (local.get $num_minors) (i32.const 2))
                         (i32.and (i32.eqz (local.get $num_indices)) (i32.eq (local.get $num_rules) (i32.const 2))))))
          (then
            (if (i32.and
                  (call $r2_name_is_nat_zero (i32.load (local.get $rules_off)))
                  (call $r2_name_is_nat_succ (i32.load (i32.add (local.get $rules_off) (i32.const 12)))))
              (then
                (local.set $n (call $nbe_vnat_to_u64 (local.get $vx)))
                (if (i32.and (global.get $g_nbe_budgeted)
                             (i64.gt_u (local.get $n) (i64.extend_i32_u (global.get $g_nbe_steps))))
                  (then
                    (global.set $g_nbe_abort (i32.const 1))
                    (global.set $g_nbe_ptr (local.get $saved_ptr))
                    (return (i32.const 0))
                  )
                )
                (local.set $acc (i32.load (i32.add (local.get $args_buf) (i32.const 4))))     ;; zero minor
                (local.set $succ_fn (i32.load (i32.add (local.get $args_buf) (i32.const 8)))) ;; succ minor
                (local.set $k (i64.const 0))
                (block $nrec_done
                  (loop $nrec
                    (br_if $nrec_done (i64.ge_u (local.get $k) (local.get $n)))
                    (if (i32.eqz (call $nbe_tick)) (then (return (i32.const 0))))
                    (local.set $acc
                      (call $nbe_apply
                        (call $nbe_apply (local.get $succ_fn) (call $nbe_vnat_from_u64 (local.get $k)))
                        (local.get $acc)))
                    (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $acc)))
                      (then (return (i32.const 0)))
                    )
                    (local.set $k (i64.add (local.get $k) (i64.const 1)))
                    (br $nrec)
                  )
                )
                (return (local.get $acc))
              )
            )
          )
        )
        (if (global.get $g_nbe_budgeted) (then (global.set $g_nbe_abort (i32.const 1))))
        (global.set $g_nbe_ptr (local.get $saved_ptr))
        (return (i32.const 0))
      )
    )

    ;; --- General VCtor iota (Bool.rec, Prod.rec, List.rec, etc.) ---
    (local.set $ctor_did  (i32.load (i32.add (local.get $vx) (i32.const 4))))
    (local.set $ctor_name (call $nbe_decl_name (local.get $ctor_did)))
    (local.set $i (i32.const 0))
    (block $rsearch_done
      (loop $rsearch
        (br_if $rsearch_done (i32.ge_u (local.get $i) (local.get $num_rules)))
        (local.set $r_addr (i32.add (local.get $rules_off) (i32.mul (local.get $i) (i32.const 12))))
        (if (i32.eq (i32.load (local.get $r_addr)) (local.get $ctor_name))
          (then
            (local.set $r_nfields (i32.load (i32.add (local.get $r_addr) (i32.const 4))))
            (local.set $r_rhs     (i32.load (i32.add (local.get $r_addr) (i32.const 8))))
            (local.set $ctor_params (call $r2_decl_extra1 (local.get $ctor_did)))
            ;; Bounds check: VCtor must have at least ctor_params + r_nfields args
            (if (i32.lt_u (i32.load (i32.add (local.get $vx) (i32.const 12)))
                          (i32.add (local.get $ctor_params) (local.get $r_nfields)))
              (then
                (global.set $g_nbe_ptr (local.get $saved_ptr))
                (return (i32.const 0))
              )
            )
            ;; Peel outer Lam binders directly into NbE env (avoids level-subst on Lam domains -> 0 Expr allocs!)
            (local.set $acc (i32.const 0)) ;; reuse $acc as env while peeling Lams
            (local.set $i (i32.const 0))
            (block $pmm_peel_done
              (loop $pmm_peel
                (br_if $pmm_peel_done (i32.ge_u (local.get $i) (local.get $num_pmm)))
                (br_if $pmm_peel_done (i32.ne (call $r2_expr_tag (local.get $r_rhs)) (i32.const 5)))
                (local.set $acc
                  (call $nbe_env_push
                    (local.get $acc)
                    (i32.load (i32.add (local.get $args_buf) (i32.shl (local.get $i) (i32.const 2))))))
                (local.set $r_rhs (call $r2_expr_c (local.get $r_rhs)))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $pmm_peel)
              )
            )
            (local.set $ctor_args   (i32.load (i32.add (local.get $vx) (i32.const 8))))
            (if (i32.eq (local.get $i) (local.get $num_pmm))
              (then
                ;; All pmm args peeled; now peel r_nfields ctor fields
                (local.set $i (i32.const 0))
                (block $cf_peel_done
                  (loop $cf_peel
                    (br_if $cf_peel_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                    (br_if $cf_peel_done (i32.ne (call $r2_expr_tag (local.get $r_rhs)) (i32.const 5)))
                    (local.set $acc
                      (call $nbe_env_push
                        (local.get $acc)
                        (i32.load
                          (i32.add
                            (local.get $ctor_args)
                            (i32.shl (i32.add (i32.add (local.get $ctor_params) (local.get $i)) (i32.const 2)) (i32.const 2))))))
                    (local.set $r_rhs (call $r2_expr_c (local.get $r_rhs)))
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br $cf_peel)
                  )
                )
                (if (local.get $lvls_len)
                  (then
                    (local.set $r_rhs
                      (call $r2_subst_levels
                        (local.get $r_rhs)
                        (call $r2_decl_lparams_off (local.get $did))
                        (local.get $lvls_off)
                        (local.get $lvls_len)))
                  )
                )
                (local.set $acc (call $nbe_eval_rec (local.get $r_rhs) (local.get $acc)))
                ;; Apply any remaining unpeeled ctor fields
                (block $cf_rem_done
                  (loop $cf_rem
                    (br_if $cf_rem_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                    (local.set $acc
                      (call $nbe_apply
                        (local.get $acc)
                        (i32.load
                          (i32.add
                            (local.get $ctor_args)
                            (i32.shl (i32.add (i32.add (local.get $ctor_params) (local.get $i)) (i32.const 2)) (i32.const 2))))))
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br $cf_rem)
                  )
                )
                (return (local.get $acc))
              )
            )
            ;; Fallback if fewer than num_pmm Lams in rhs
            (if (local.get $lvls_len)
              (then
                (local.set $r_rhs
                  (call $r2_subst_levels
                    (local.get $r_rhs)
                    (call $r2_decl_lparams_off (local.get $did))
                    (local.get $lvls_off)
                    (local.get $lvls_len)))
              )
            )
            (local.set $acc (call $nbe_eval_rec (local.get $r_rhs) (local.get $acc)))
            (block $pmm_done
              (loop $pmm
                (br_if $pmm_done (i32.ge_u (local.get $i) (local.get $num_pmm)))
                (local.set $acc
                  (call $nbe_apply
                    (local.get $acc)
                    (i32.load (i32.add (local.get $args_buf) (i32.shl (local.get $i) (i32.const 2))))))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $pmm)
              )
            )
            (local.set $i (i32.const 0))
            (block $cf_done
              (loop $cf
                (br_if $cf_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                (local.set $acc
                  (call $nbe_apply
                    (local.get $acc)
                    (i32.load
                      (i32.add
                        (local.get $ctor_args)
                        (i32.shl (i32.add (i32.add (local.get $ctor_params) (local.get $i)) (i32.const 2)) (i32.const 2))))))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $cf)
              )
            )
            (return (local.get $acc))
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $rsearch)
      )
    )

    (global.set $g_nbe_ptr (local.get $saved_ptr))
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Semantic Application: $nbe_apply(vf, vx) -> val_ptr
  ;; ---------------------------------------------------------------------------
  (func $nbe_apply (param $vf i32) (param $vx i32) (result i32)
    (local $tag i32)
    (local $h i32)
    (local $op i32)
    (local $v1 i32)
    (local $did i32)
    (local $res i32)

    (if (i32.or (i32.eqz (local.get $vf)) (i32.eqz (local.get $vx)))
      (then (return (i32.const 0)))
    )
    (local.set $tag (i32.load (local.get $vf)))

    ;; 1 = VClos(lam_e, env): O(1) closure beta reduction — ZERO Expr allocations!
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (return
          (call $nbe_eval_rec
            (call $r2_expr_c (i32.load (i32.add (local.get $vf) (i32.const 4))))
            (call $nbe_env_push (i32.load (i32.add (local.get $vf) (i32.const 8))) (local.get $vx))))
      )
    )

    ;; 7 = VCtor(did, args_ptr, nargs)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        ;; Fast-path: Nat.succ on VNat
        (if (i32.and
              (i32.eqz (i32.load (i32.add (local.get $vf) (i32.const 12))))
              (i32.eq (i32.load (local.get $vx)) (i32.const 6)))
          (then
            (if (call $r2_name_is_nat_succ (call $nbe_decl_name (i32.load (i32.add (local.get $vf) (i32.const 4)))))
              (then (return (call $nbe_vnat_succ (local.get $vx))))
            )
          )
        )
        (return (call $nbe_ctor_append (local.get $vf) (local.get $vx)))
      )
    )

    ;; 4 = VNeutralConst(name, lvls_off, lvls_len)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (if (i32.and
              (i32.eqz (i32.load (i32.add (local.get $vf) (i32.const 12))))
              (i32.eq (i32.load (local.get $vx)) (i32.const 6)))
          (then
            (local.set $op (call $red_match_nat_op (i32.load (i32.add (local.get $vf) (i32.const 4)))))
            (if (i32.eq (local.get $op) (i32.const 1)) (then (return (call $nbe_vnat_succ (local.get $vx)))))
            (if (i32.eq (local.get $op) (i32.const 2)) (then (return (call $nbe_vnat_pred (local.get $vx)))))
          )
        )
        (return (call $nbe_mk_val (i32.const 5) (local.get $vf) (local.get $vx) (i32.const 0)))
      )
    )

    ;; 5 = VNeutralApp(head, arg)
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then
        ;; Check binary Nat fast-paths (add=3, sub=4, mul=5, beq=10, ble=11)
        (local.set $h (i32.load (i32.add (local.get $vf) (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $h)) (i32.const 4))
              (i32.eqz (i32.load (i32.add (local.get $h) (i32.const 12)))))
          (then
            (local.set $op (call $red_match_nat_op (i32.load (i32.add (local.get $h) (i32.const 4)))))
            (if (i32.or
                  (i32.and (i32.ge_u (local.get $op) (i32.const 3)) (i32.le_u (local.get $op) (i32.const 5)))
                  (i32.or (i32.eq (local.get $op) (i32.const 10)) (i32.eq (local.get $op) (i32.const 11))))
              (then
                (local.set $v1 (i32.load (i32.add (local.get $vf) (i32.const 8))))
                (if (i32.and (i32.eq (i32.load (local.get $v1)) (i32.const 6))
                             (i32.eq (i32.load (local.get $vx)) (i32.const 6)))
                  (then (return (call $nbe_apply_nat_bin (local.get $op) (local.get $v1) (local.get $vx))))
                )
                ;; Symbolic fallback: if Nat.* is registered as a Def, unfold it
                (local.set $did (call $env_find (i32.load (i32.add (local.get $h) (i32.const 4)))))
                (if (i32.and (i32.ne (local.get $did) (i32.const 0))
                             (i32.eq (call $r2_decl_kind (local.get $did)) (i32.const 2)))
                  (then
                    (return
                      (call $nbe_apply
                        (call $nbe_apply (call $nbe_eval_rec (call $r2_decl_value (local.get $did)) (i32.const 0)) (local.get $v1))
                        (local.get $vx)))
                  )
                )
              )
            )
          )
        )
        ;; Check Recursor / iota reduction
        (local.set $res (call $nbe_try_rec (local.get $vf) (local.get $vx)))
        (if (local.get $res) (then (return (local.get $res))))
      )
    )

    (call $nbe_mk_val (i32.const 5) (local.get $vf) (local.get $vx) (i32.const 0))
  )

  ;; ---------------------------------------------------------------------------
  ;; Internal Recursive Evaluator (tail-loops on LetE, MData, Def unfolding)
  ;; ---------------------------------------------------------------------------
  (func $nbe_eval_rec (param $e i32) (param $env i32) (result i32)
    (local $res i32)
    (if (global.get $g_nbe_budgeted)
      (then
        (if (i32.or (global.get $g_nbe_abort)
                    (i32.ge_u (global.get $g_nbe_depth) (i32.const 1024)))
          (then
            (global.set $g_nbe_abort (i32.const 1))
            (return (i32.const 0))
          )
        )
        (global.set $g_nbe_depth (i32.add (global.get $g_nbe_depth) (i32.const 1)))
        (local.set $res (call $nbe_eval_inner (local.get $e) (local.get $env)))
        (global.set $g_nbe_depth (i32.sub (global.get $g_nbe_depth) (i32.const 1)))
        (return (local.get $res))
      )
    )
    (call $nbe_eval_inner (local.get $e) (local.get $env))
  )

  (func $nbe_eval_inner (param $e i32) (param $env i32) (result i32)
    (local $eaddr i32)
    (local $tag i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $did i32)
    (local $kind i32)
    (local $val i32)
    (local $vf i32)
    (local $vx i32)
    (local $op i32)

    (loop $eval_lp
      (if (i32.eqz (call $nbe_tick)) (then (return (i32.const 0))))
      (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
      (local.set $tag (i32.load (local.get $eaddr)))

      ;; 0 = BVar (O(1) inline fast-path for BVar 0, walk env otherwise)
      (if (i32.eq (local.get $tag) (i32.const 0))
        (then
          (local.set $a (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
          (if (i32.and (i32.eqz (local.get $a)) (i32.ne (local.get $env) (i32.const 0)))
            (then (return (i32.load (i32.add (local.get $env) (i32.const 4)))))
          )
          (local.set $val (call $nbe_env_lookup (local.get $env) (local.get $a)))
          (if (local.get $val) (then (return (local.get $val))))
          (if (global.get $g_nbe_budgeted)
            (then
              (global.set $g_nbe_abort (i32.const 1))
              (return (i32.const 0))
            )
          )
          (return (call $nbe_mk_val (i32.const 3) (local.get $a) (i32.const 2) (i32.const 0)))
        )
      )

      ;; 4 = App (tail-call beta-reduction when vf is VClos!)
      (if (i32.eq (local.get $tag) (i32.const 4))
        (then
          (local.set $vf (call $nbe_eval_rec (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $env)))
          (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $vf))) (then (return (i32.const 0))))
          (local.set $vx (call $nbe_eval_rec (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $env)))
          (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $vx))) (then (return (i32.const 0))))
          (if (i32.eq (i32.load (local.get $vf)) (i32.const 1)) ;; VClos
            (then
              (local.set $env (call $nbe_env_push (i32.load (i32.add (local.get $vf) (i32.const 8))) (local.get $vx)))
              (if (i32.eqz (local.get $env)) (then (return (i32.const 0))))
              (local.set $e (call $r2_expr_c (i32.load (i32.add (local.get $vf) (i32.const 4)))))
              (br $eval_lp)
            )
          )
          (return (call $nbe_apply (local.get $vf) (local.get $vx)))
        )
      )

      ;; 5 = Lam -> VClos(e, env) (O(1), NO tree substitution!)
      (if (i32.eq (local.get $tag) (i32.const 5))
        (then (return (call $nbe_mk_val (i32.const 1) (local.get $e) (local.get $env) (i32.const 0))))
      )

      ;; 7 = LetE -> zeta via env extension (tail-loop!)
      (if (i32.eq (local.get $tag) (i32.const 7))
        (then
          (local.set $val (call $nbe_eval_rec (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $env)))
          (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $val))) (then (return (i32.const 0))))
          (local.set $env (call $nbe_env_push (local.get $env) (local.get $val)))
          (if (i32.eqz (local.get $env)) (then (return (i32.const 0))))
          (local.set $e (i32.load (i32.add (local.get $eaddr) (i32.const 16))))
          (br $eval_lp)
        )
      )

      ;; 3 = Const (delta unfolding for reducible Defs, Nat.zero, Ctor, NeutralConst)
      (if (i32.eq (local.get $tag) (i32.const 3))
        (then
          (local.set $a (i32.load (i32.add (local.get $eaddr) (i32.const 4))))  ;; name
          (local.set $b (i32.load (i32.add (local.get $eaddr) (i32.const 8))))  ;; lvls_off
          (local.set $c (i32.load (i32.add (local.get $eaddr) (i32.const 12)))) ;; lvls_len

          (if (i32.eqz (local.get $c))
            (then
              (if (call $r2_name_is_nat_zero (local.get $a))
                (then (return (call $nbe_mk_val (i32.const 6) (i32.const 0) (i32.const 0) (i32.const 0))))
              )
              ;; Intercept Nat.* fast-path ops before delta unfolding
              (local.set $op (call $red_match_nat_op (local.get $a)))
              (if (i32.or
                    (i32.and (i32.ge_u (local.get $op) (i32.const 2)) (i32.le_u (local.get $op) (i32.const 5)))
                    (i32.or (i32.eq (local.get $op) (i32.const 10)) (i32.eq (local.get $op) (i32.const 11))))
                (then (return (call $nbe_mk_val (i32.const 4) (local.get $a) (i32.const 0) (i32.const 0))))
              )
            )
          )

          (local.set $did (call $env_find (local.get $a)))
          (if (local.get $did)
            (then
              (local.set $kind (call $r2_decl_kind (local.get $did)))
              ;; kind == 9 (Quot): abort in budgeted mode so syntactic handles Quot.lift
              (if (i32.and (global.get $g_nbe_budgeted) (i32.eq (local.get $kind) (i32.const 9)))
                (then
                  (global.set $g_nbe_abort (i32.const 1))
                  (return (i32.const 0))
                )
              )
              ;; kind == 2 (Def) with hints != 0 (reducible): delta unfold (tail-loop!)
              (if (i32.and (i32.eq (local.get $kind) (i32.const 2))
                           (i32.ne (call $r2_decl_hints (local.get $did)) (i32.const 0)))
                (then
                  (if (i32.ne (local.get $c) (call $r2_decl_lparams_len (local.get $did)))
                    (then
                      (if (global.get $g_nbe_budgeted)
                        (then
                          (global.set $g_nbe_abort (i32.const 1))
                          (return (i32.const 0))
                        )
                      )
                      (return (call $nbe_mk_val (i32.const 4) (local.get $a) (local.get $b) (local.get $c)))
                    )
                  )
                  (local.set $val (call $r2_decl_value (local.get $did)))
                  (if (i32.eqz (local.get $val))
                    (then
                      (if (global.get $g_nbe_budgeted) (then (global.set $g_nbe_abort (i32.const 1))))
                      (return (i32.const 0))
                    )
                  )
                  (if (local.get $c)
                    (then
                      (local.set $val
                        (call $r2_subst_levels
                          (local.get $val)
                          (call $r2_decl_lparams_off (local.get $did))
                          (local.get $b)
                          (local.get $c)))
                    )
                  )
                  (local.set $e (local.get $val))
                  (local.set $env (i32.const 0))
                  (br $eval_lp)
                )
              )
              ;; kind == 7 (Ctor): return VCtor
              (if (i32.eq (local.get $kind) (i32.const 7))
                (then
                  (if (local.get $c)
                    (then
                      (local.set $val (call $nbe_alloc (i32.const 8)))
                      (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))
                      (i32.store (local.get $val) (local.get $b))
                      (i32.store (i32.add (local.get $val) (i32.const 4)) (local.get $c))
                      (return (call $nbe_mk_val (i32.const 7) (local.get $did) (local.get $val) (i32.const 0)))
                    )
                    (else
                      (return (call $nbe_mk_val (i32.const 7) (local.get $did) (i32.const 0) (i32.const 0)))
                    )
                  )
                )
              )
            )
          )
          (return (call $nbe_mk_val (i32.const 4) (local.get $a) (local.get $b) (local.get $c)))
        )
      )

      ;; 8 = LitNat -> VNat
      (if (i32.eq (local.get $tag) (i32.const 8))
        (then (return (call $nbe_vnat_from_expr (local.get $e))))
      )

      ;; 2 = Sort -> VSort
      (if (i32.eq (local.get $tag) (i32.const 2))
        (then (return (call $nbe_mk_val (i32.const 0) (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (i32.const 0) (i32.const 0))))
      )

      ;; 6 = ForallE -> VPi(e, env)
      (if (i32.eq (local.get $tag) (i32.const 6))
        (then (return (call $nbe_mk_val (i32.const 2) (local.get $e) (local.get $env) (i32.const 0))))
      )

      ;; 10 = Proj -> fast field extraction on matching VCtor
      (if (i32.eq (local.get $tag) (i32.const 10))
        (then
          (local.set $a (i32.load (i32.add (local.get $eaddr) (i32.const 4))))  ;; sname
          (local.set $b (i32.load (i32.add (local.get $eaddr) (i32.const 8))))  ;; idx
          (local.set $val (call $nbe_eval_rec (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $env)))
          (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $val))) (then (return (i32.const 0))))
          (if (i32.eq (i32.load (local.get $val)) (i32.const 7)) ;; VCtor
            (then
              (local.set $did (i32.load (i32.add (local.get $val) (i32.const 4))))
              (if (i32.eq (call $r2_decl_value (local.get $did)) (local.get $a))
                (then
                  (local.set $c (i32.add (call $r2_decl_extra1 (local.get $did)) (local.get $b)))
                  (if (i32.lt_u (local.get $c) (i32.load (i32.add (local.get $val) (i32.const 12))))
                    (then
                      (return
                        (i32.load
                          (i32.add
                            (i32.load (i32.add (local.get $val) (i32.const 8)))
                            (i32.shl (i32.add (local.get $c) (i32.const 2)) (i32.const 2)))))
                    )
                  )
                )
              )
            )
          )
          (if (global.get $g_nbe_budgeted)
            (then
              (global.set $g_nbe_abort (i32.const 1))
              (return (i32.const 0))
            )
          )
          (return (call $nbe_mk_val (i32.const 8) (local.get $a) (local.get $b) (local.get $val)))
        )
      )

      ;; 1 = FVar
      (if (i32.eq (local.get $tag) (i32.const 1))
        (then
          (if (global.get $g_nbe_budgeted)
            (then
              (global.set $g_nbe_abort (i32.const 1))
              (return (i32.const 0))
            )
          )
          (local.set $a (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
          (local.set $val (call $lctx_get_val (local.get $a)))
          (if (local.get $val)
            (then
              (local.set $e (local.get $val))
              (local.set $env (i32.const 0))
              (br $eval_lp)
            )
          )
          (return (call $nbe_mk_val (i32.const 3) (local.get $a) (i32.const 1) (i32.const 0)))
        )
      )

      ;; 11 = MData -> strip (tail-loop!)
      (if (i32.eq (local.get $tag) (i32.const 11))
        (then
          (local.set $e (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
          (br $eval_lp)
        )
      )

      ;; 9 = LitStr
      (if (i32.eq (local.get $tag) (i32.const 9))
        (then (return (call $nbe_mk_val (i32.const 9) (local.get $e) (i32.const 0) (i32.const 0))))
      )

      (return (i32.const 0))
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Exported: $nbe_eval(e, env) -> val_ptr
  ;; Resets NbE arena when called top-level with env == 0.
  ;; ---------------------------------------------------------------------------
  (func $nbe_eval (export "nbe_eval") (param $e i32) (param $env i32) (result i32)
    (if (i32.eqz (local.get $env))
      (then
        (global.set $g_nbe_ptr (i32.const 0x3A800000))
        (global.set $g_nbe_budgeted (i32.const 0))
        (global.set $g_nbe_abort (i32.const 0))
      )
    )
    (call $nbe_eval_rec (local.get $e) (local.get $env))
  )

  ;; ---------------------------------------------------------------------------
  ;; Exported: $nbe_quote(val, depth) -> ExprId
  ;; ---------------------------------------------------------------------------
  (func $nbe_quote (export "nbe_quote") (param $val i32) (param $depth i32) (result i32)
    (local $tag i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $dom_q i32)
    (local $body_q i32)
    (local $var_val i32)
    (local $res i32)
    (local $i i32)
    (local $lvls_off i32)
    (local $lvls_len i32)

    (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))
    (local.set $tag (i32.load (local.get $val)))
    (local.set $a   (i32.load (i32.add (local.get $val) (i32.const 4))))
    (local.set $b   (i32.load (i32.add (local.get $val) (i32.const 8))))
    (local.set $c   (i32.load (i32.add (local.get $val) (i32.const 12))))

    ;; 0 = VSort(lvl)
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then (return (call $expr_mk_sort (local.get $a))))
    )

    ;; 1 = VClos(lam_e, env) or 2 = VPi(forall_e, env)
    (if (i32.or (i32.eq (local.get $tag) (i32.const 1)) (i32.eq (local.get $tag) (i32.const 2)))
      (then
        (local.set $dom_q
          (call $nbe_quote
            (call $nbe_eval_rec (call $r2_expr_b (local.get $a)) (local.get $b))
            (local.get $depth)))
        (local.set $var_val (call $nbe_mk_val (i32.const 3) (local.get $depth) (i32.const 0) (i32.const 0)))
        (local.set $body_q
          (call $nbe_quote
            (call $nbe_eval_rec
              (call $r2_expr_c (local.get $a))
              (call $nbe_env_push (local.get $b) (local.get $var_val)))
            (i32.add (local.get $depth) (i32.const 1))))
        (if (i32.eq (local.get $tag) (i32.const 1))
          (then
            (return (call $expr_mk_lam
              (call $r2_expr_a (local.get $a))
              (local.get $dom_q)
              (local.get $body_q)
              (call $r2_expr_d (local.get $a))))
          )
          (else
            (return (call $expr_mk_forall
              (call $r2_expr_a (local.get $a))
              (local.get $dom_q)
              (local.get $body_q)
              (call $r2_expr_d (local.get $a))))
          )
        )
      )
    )

    ;; 3 = VNeutralVar(idx, kind)
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (if (i32.eqz (local.get $b))
          (then (return (call $expr_mk_bvar (i32.sub (i32.sub (local.get $depth) (i32.const 1)) (local.get $a)))))
        )
        (if (i32.eq (local.get $b) (i32.const 1))
          (then (return (call $expr_mk_fvar (local.get $a))))
        )
        (return (call $expr_mk_bvar (local.get $a)))
      )
    )

    ;; 4 = VNeutralConst(name, lvls_off, lvls_len)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_const (local.get $a) (local.get $b) (local.get $c))))
    )

    ;; 5 = VNeutralApp(head, arg)
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then
        (return
          (call $expr_mk_app
            (call $nbe_quote (local.get $a) (local.get $depth))
            (call $nbe_quote (local.get $b) (local.get $depth))))
      )
    )

    ;; 6 = VNat(expr_id_or_0, lo, hi)
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $nbe_vnat_to_expr (local.get $val))))
    )

    ;; 7 = VCtor(did, args_ptr, nargs)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (if (local.get $b)
          (then
            (local.set $lvls_off (i32.load (local.get $b)))
            (local.set $lvls_len (i32.load (i32.add (local.get $b) (i32.const 4))))
          )
          (else
            (local.set $lvls_off (i32.const 0))
            (local.set $lvls_len (i32.const 0))
          )
        )
        (local.set $res (call $expr_mk_const (call $nbe_decl_name (local.get $a)) (local.get $lvls_off) (local.get $lvls_len)))
        (local.set $i (i32.const 0))
        (block $cq_done
          (loop $cq
            (br_if $cq_done (i32.ge_u (local.get $i) (local.get $c)))
            (local.set $res
              (call $expr_mk_app
                (local.get $res)
                (call $nbe_quote
                  (i32.load (i32.add (local.get $b) (i32.shl (i32.add (local.get $i) (i32.const 2)) (i32.const 2))))
                  (local.get $depth))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $cq)
          )
        )
        (return (local.get $res))
      )
    )

    ;; 8 = VNeutralProj(sname, idx, struct_val)
    (if (i32.eq (local.get $tag) (i32.const 8))
      (then (return (call $expr_mk_proj (local.get $a) (local.get $b) (call $nbe_quote (local.get $c) (local.get $depth)))))
    )

    ;; 9 = VLitStr(expr_id)
    (if (i32.eq (local.get $tag) (i32.const 9))
      (then (return (local.get $a)))
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Semantic Conversion Check: $nbe_val_eq(v1, v2, depth) -> 0/1
  ;; Includes eta for VClos, VNat equality, VPi, VCtor, and neutral spines.
  ;; ZERO transient Expr allocations!
  ;; ---------------------------------------------------------------------------
  (func $nbe_lvls_eq (param $off1 i32) (param $off2 i32) (param $len i32) (result i32)
    (local $i i32)
    (if (i32.eq (local.get $off1) (local.get $off2)) (then (return (i32.const 1))))
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.eqz
              (call $level_is_equiv
                (i32.load (i32.add (local.get $off1) (i32.shl (local.get $i) (i32.const 2))))
                (i32.load (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 2))))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  (func $nbe_val_eq (param $v1 i32) (param $v2 i32) (param $depth i32) (result i32)
    (local $res i32)
    (if (global.get $g_nbe_budgeted)
      (then
        (if (i32.or (global.get $g_nbe_abort)
                    (i32.ge_u (global.get $g_nbe_depth) (i32.const 1024)))
          (then
            (global.set $g_nbe_abort (i32.const 1))
            (return (i32.const 0))
          )
        )
        (if (i32.eqz (call $nbe_tick)) (then (return (i32.const 0))))
        (global.set $g_nbe_depth (i32.add (global.get $g_nbe_depth) (i32.const 1)))
        (local.set $res (call $nbe_val_eq_inner (local.get $v1) (local.get $v2) (local.get $depth)))
        (global.set $g_nbe_depth (i32.sub (global.get $g_nbe_depth) (i32.const 1)))
        (return (local.get $res))
      )
    )
    (call $nbe_val_eq_inner (local.get $v1) (local.get $v2) (local.get $depth))
  )

  (func $nbe_val_eq_inner (param $v1 i32) (param $v2 i32) (param $depth i32) (result i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $a1 i32)
    (local $b1 i32)
    (local $c1 i32)
    (local $a2 i32)
    (local $b2 i32)
    (local $c2 i32)
    (local $var i32)
    (local $i i32)
    (local $l1 i32)
    (local $l2 i32)

    (if (i32.eq (local.get $v1) (local.get $v2)) (then (return (i32.const 1))))
    (if (i32.or (i32.eqz (local.get $v1)) (i32.eqz (local.get $v2))) (then (return (i32.const 0))))

    (local.set $t1 (i32.load (local.get $v1)))
    (local.set $t2 (i32.load (local.get $v2)))

    ;; Eta for VClos (1): handles VClos vs VClos AND VClos vs neutral/ctor
    (if (i32.or (i32.eq (local.get $t1) (i32.const 1)) (i32.eq (local.get $t2) (i32.const 1)))
      (then
        ;; Fast syntactic identity & domain check when both are VClos
        (if (i32.and (i32.eq (local.get $t1) (i32.const 1)) (i32.eq (local.get $t2) (i32.const 1)))
          (then
            (local.set $a1 (i32.load (i32.add (local.get $v1) (i32.const 4))))
            (local.set $b1 (i32.load (i32.add (local.get $v1) (i32.const 8))))
            (local.set $a2 (i32.load (i32.add (local.get $v2) (i32.const 4))))
            (local.set $b2 (i32.load (i32.add (local.get $v2) (i32.const 8))))
            (if (i32.and (i32.eq (local.get $a1) (local.get $a2)) (i32.eq (local.get $b1) (local.get $b2)))
              (then (return (i32.const 1)))
            )
            ;; In budgeted kernel fast-path, verify binder domains match (Lean 4 soundness)
            (if (global.get $g_nbe_budgeted)
              (then
                (if (i32.eqz
                      (call $nbe_val_eq
                        (call $nbe_eval_rec (call $r2_expr_b (local.get $a1)) (local.get $b1))
                        (call $nbe_eval_rec (call $r2_expr_b (local.get $a2)) (local.get $b2))
                        (local.get $depth)))
                  (then (return (i32.const 0)))
                )
              )
            )
          )
        )
        (local.set $var (call $nbe_mk_val (i32.const 3) (local.get $depth) (i32.const 0) (i32.const 0)))
        (if (i32.eqz (local.get $var)) (then (return (i32.const 0))))
        (return
          (call $nbe_val_eq
            (call $nbe_apply (local.get $v1) (local.get $var))
            (call $nbe_apply (local.get $v2) (local.get $var))
            (i32.add (local.get $depth) (i32.const 1))))
      )
    )

    (if (i32.ne (local.get $t1) (local.get $t2)) (then (return (i32.const 0))))

    (local.set $a1 (i32.load (i32.add (local.get $v1) (i32.const 4))))
    (local.set $b1 (i32.load (i32.add (local.get $v1) (i32.const 8))))
    (local.set $c1 (i32.load (i32.add (local.get $v1) (i32.const 12))))
    (local.set $a2 (i32.load (i32.add (local.get $v2) (i32.const 4))))
    (local.set $b2 (i32.load (i32.add (local.get $v2) (i32.const 8))))
    (local.set $c2 (i32.load (i32.add (local.get $v2) (i32.const 12))))

    ;; 6 = VNat
    (if (i32.eq (local.get $t1) (i32.const 6))
      (then
        (if (i32.and (i32.eqz (call $nbe_vnat_is_big (local.get $v1)))
                     (i32.eqz (call $nbe_vnat_is_big (local.get $v2))))
          (then
            (return (i32.and (i32.eq (local.get $b1) (local.get $b2))
                             (i32.eq (local.get $c1) (local.get $c2))))
          )
        )
        (return (call $nat_beq (call $nbe_vnat_to_expr (local.get $v1)) (call $nbe_vnat_to_expr (local.get $v2))))
      )
    )

    ;; 0 = VSort
    (if (i32.eq (local.get $t1) (i32.const 0))
      (then (return (call $level_is_equiv (local.get $a1) (local.get $a2))))
    )

    ;; 2 = VPi
    (if (i32.eq (local.get $t1) (i32.const 2))
      (then
        (if (i32.and (i32.eq (local.get $a1) (local.get $a2)) (i32.eq (local.get $b1) (local.get $b2)))
          (then (return (i32.const 1)))
        )
        (if (i32.eqz
              (call $nbe_val_eq
                (call $nbe_eval_rec (call $r2_expr_b (local.get $a1)) (local.get $b1))
                (call $nbe_eval_rec (call $r2_expr_b (local.get $a2)) (local.get $b2))
                (local.get $depth)))
          (then (return (i32.const 0)))
        )
        (local.set $var (call $nbe_mk_val (i32.const 3) (local.get $depth) (i32.const 0) (i32.const 0)))
        (return
          (call $nbe_val_eq
            (call $nbe_eval_rec (call $r2_expr_c (local.get $a1)) (call $nbe_env_push (local.get $b1) (local.get $var)))
            (call $nbe_eval_rec (call $r2_expr_c (local.get $a2)) (call $nbe_env_push (local.get $b2) (local.get $var)))
            (i32.add (local.get $depth) (i32.const 1))))
      )
    )

    ;; 3 = VNeutralVar
    (if (i32.eq (local.get $t1) (i32.const 3))
      (then (return (i32.and (i32.eq (local.get $a1) (local.get $a2)) (i32.eq (local.get $b1) (local.get $b2)))))
    )

    ;; 4 = VNeutralConst
    (if (i32.eq (local.get $t1) (i32.const 4))
      (then
        (if (i32.or (i32.ne (local.get $a1) (local.get $a2)) (i32.ne (local.get $c1) (local.get $c2)))
          (then (return (i32.const 0)))
        )
        (return (call $nbe_lvls_eq (local.get $b1) (local.get $b2) (local.get $c1)))
      )
    )

    ;; 5 = VNeutralApp
    (if (i32.eq (local.get $t1) (i32.const 5))
      (then
        (if (i32.eqz (call $nbe_val_eq (local.get $a1) (local.get $a2) (local.get $depth)))
          (then (return (i32.const 0)))
        )
        (return (call $nbe_val_eq (local.get $b1) (local.get $b2) (local.get $depth)))
      )
    )

    ;; 7 = VCtor(did, args_ptr, nargs)
    (if (i32.eq (local.get $t1) (i32.const 7))
      (then
        (if (i32.or (i32.ne (local.get $a1) (local.get $a2)) (i32.ne (local.get $c1) (local.get $c2)))
          (then (return (i32.const 0)))
        )
        ;; Compare universe levels if present
        (if (local.get $b1)
          (then (local.set $l1 (i32.load (i32.add (local.get $b1) (i32.const 4)))))
          (else (local.set $l1 (i32.const 0)))
        )
        (if (local.get $b2)
          (then (local.set $l2 (i32.load (i32.add (local.get $b2) (i32.const 4)))))
          (else (local.set $l2 (i32.const 0)))
        )
        (if (i32.ne (local.get $l1) (local.get $l2)) (then (return (i32.const 0))))
        (if (local.get $l1)
          (then
            (if (i32.eqz (call $nbe_lvls_eq (i32.load (local.get $b1)) (i32.load (local.get $b2)) (local.get $l1)))
              (then (return (i32.const 0)))
            )
          )
        )
        (local.set $i (i32.const 0))
        (block $ceq_done
          (loop $ceq
            (br_if $ceq_done (i32.ge_u (local.get $i) (local.get $c1)))
            (if (i32.eqz
                  (call $nbe_val_eq
                    (i32.load (i32.add (local.get $b1) (i32.shl (i32.add (local.get $i) (i32.const 2)) (i32.const 2))))
                    (i32.load (i32.add (local.get $b2) (i32.shl (i32.add (local.get $i) (i32.const 2)) (i32.const 2))))
                    (local.get $depth)))
              (then (return (i32.const 0)))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $ceq)
          )
        )
        (return (i32.const 1))
      )
    )

    ;; 8 = VNeutralProj
    (if (i32.eq (local.get $t1) (i32.const 8))
      (then
        (if (i32.or (i32.ne (local.get $a1) (local.get $a2)) (i32.ne (local.get $b1) (local.get $b2)))
          (then (return (i32.const 0)))
        )
        (return (call $nbe_val_eq (local.get $c1) (local.get $c2) (local.get $depth)))
      )
    )

    ;; 9 = VLitStr
    (if (i32.eq (local.get $t1) (i32.const 9))
      (then (return (call $str_eq (call $r2_expr_a (local.get $a1)) (call $r2_expr_a (local.get $a2)))))
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Exported: $nbe_is_def_eq(e1, e2) -> 0/1
  ;; Resets NbE arena in O(1), evaluates both sides, checks structural/eta eq
  ;; with ZERO transient Expr allocations!
  ;; ---------------------------------------------------------------------------
  (func $nbe_is_def_eq (export "nbe_is_def_eq") (param $e1 i32) (param $e2 i32) (result i32)
    (local $v1 i32)
    (local $v2 i32)
    (if (i32.eq (local.get $e1) (local.get $e2)) (then (return (i32.const 1))))
    (global.set $g_nbe_ptr (i32.const 0x3A800000))
    (global.set $g_nbe_budgeted (i32.const 0))
    (global.set $g_nbe_abort (i32.const 0))
    (local.set $v1 (call $nbe_eval_rec (local.get $e1) (i32.const 0)))
    (local.set $v2 (call $nbe_eval_rec (local.get $e2) (i32.const 0)))
    (call $nbe_val_eq (local.get $v1) (local.get $v2) (i32.const 0))
  )

  ;; ---------------------------------------------------------------------------
  ;; Sound, Budgeted 3-Way Fast-Path for Live Kernel $is_def_eq:
  ;;   Returns  1: definitely definitionally equal
  ;;   Returns  0: definitely NOT equal (distinct ground VNat / VSort / VLitStr)
  ;;   Returns -1: uncertain or budget/arena exceeded -> fall back to syntactic
  ;; ---------------------------------------------------------------------------
  (func $nbe_try_def_eq (export "nbe_try_def_eq") (param $e1 i32) (param $e2 i32) (result i32)
    (local $v1 i32)
    (local $v2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $eq i32)

    (if (i32.eq (local.get $e1) (local.get $e2)) (then (return (i32.const 1))))
    (if (i32.or (i32.eqz (local.get $e1)) (i32.eqz (local.get $e2))) (then (return (i32.const -1))))

    ;; Require closed, well-formed Exprs: hash != 0, (flags & 1) == 0 (no FVars), lbr == 0 (no loose BVars)
    (if (i32.or
          (i32.or
            (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $e1) (i32.const 5)))))
            (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $e2) (i32.const 5))))))
          (i32.or
            (i32.and (i32.or (call $r2_expr_flags (local.get $e1)) (call $r2_expr_flags (local.get $e2))) (i32.const 1))
            (i32.or (call $r2_expr_lbr (local.get $e1)) (call $r2_expr_lbr (local.get $e2)))))
      (then (return (i32.const -1)))
    )

    ;; Budgeted NbE session: 1,024 steps, 1 MiB arena, max recursion depth 256
    (global.set $g_nbe_ptr (i32.const 0x3A800000))
    (global.set $g_nbe_budgeted (i32.const 1))
    (global.set $g_nbe_steps (i32.const 1024))
    (global.set $g_nbe_depth (i32.const 0))
    (global.set $g_nbe_abort (i32.const 0))

    (local.set $v1 (call $nbe_eval_rec (local.get $e1) (i32.const 0)))
    (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $v1)))
      (then
        (global.set $g_nbe_budgeted (i32.const 0))
        (global.set $g_nbe_ptr (i32.const 0x3A800000))
        (return (i32.const -1))
      )
    )

    (local.set $v2 (call $nbe_eval_rec (local.get $e2) (i32.const 0)))
    (if (i32.or (global.get $g_nbe_abort) (i32.eqz (local.get $v2)))
      (then
        (global.set $g_nbe_budgeted (i32.const 0))
        (global.set $g_nbe_ptr (i32.const 0x3A800000))
        (return (i32.const -1))
      )
    )

    (local.set $eq (call $nbe_val_eq (local.get $v1) (local.get $v2) (i32.const 0)))
    (if (global.get $g_nbe_abort)
      (then
        (global.set $g_nbe_budgeted (i32.const 0))
        (global.set $g_nbe_ptr (i32.const 0x3A800000))
        (return (i32.const -1))
      )
    )

    (if (local.get $eq)
      (then
        (global.set $g_nbe_budgeted (i32.const 0))
        (global.set $g_nbe_ptr (i32.const 0x3A800000))
        (return (i32.const 1))
      )
    )

    ;; CRITICAL SOUNDNESS RULE: Only return 0 when BOTH sides reduced to distinct
    ;; ground non-Prop values (VNat=6, VSort=0, VLitStr=9). For any other mismatch
    ;; (could be equal via proof irrelevance, structure/unit eta, K-rule, Quot),
    ;; return -1 so syntactic $is_def_eq handles it!
    (local.set $t1 (i32.load (local.get $v1)))
    (local.set $t2 (i32.load (local.get $v2)))
    (global.set $g_nbe_budgeted (i32.const 0))
    (global.set $g_nbe_ptr (i32.const 0x3A800000))
    (if (i32.eq (local.get $t1) (local.get $t2))
      (then
        (if (i32.or
              (i32.eq (local.get $t1) (i32.const 6)) ;; VNat
              (i32.or
                (i32.eq (local.get $t1) (i32.const 0)) ;; VSort
                (i32.eq (local.get $t1) (i32.const 9)))) ;; VLitStr
          (then (return (i32.const 0)))
        )
      )
    )

    (i32.const -1)
  )

  ;; Diagnostic export: current Expr arena count (for exact transient-Expr measurement)
  (func $nbe_expr_cnt (export "nbe_expr_cnt") (result i32)
    (global.get $g_expr_cnt)
  )

  ;; Diagnostic export: current NbE arena bytes used
  (func $nbe_arena_used (export "nbe_arena_used") (result i32)
    (i32.sub (global.get $g_nbe_ptr) (i32.const 0x3A800000))
  )
