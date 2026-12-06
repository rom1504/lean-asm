  ;; ===========================================================================
  ;; 02_reduce.wat — Track 2: Reduction Engine & Definitional Equality
  ;; ===========================================================================
  ;; Cache safety (2-way set-associative, 65,536 sets x 2 ways = 131,072 entries):
  ;;   WHNF Cache    (0x35000000): 65,536 sets x 32B = 0x200000 B (2 MiB << +0xFFFFFC)
  ;;     Way 0/1: [expr_id, result_id, epoch, ctx_key]
  ;;   IsDefEq Cache (0x37000000): 65,536 sets x 32B = 0x200000 B (2 MiB << +0xFFFFFC)
  ;;     Way 0/1: [e1, e2, ctx_key, (epoch << 2) | (res + 1)]
  ;; ===========================================================================

  ;; Optional fast-path hooks (overridden via active elem segments by 07_nbe.wat / 08_vm.wat)
  ;; Slot 0: $nbe_try_def_eq(e1, e2) -> i32 (1=eq, 0=neq, -1=fallback)
  ;; Slot 1: $vm_try_eval_nat_rec(e) -> i32 (reduced ExprId or 0=fallback)
  (type $ty_r2_hook_nbe (func (param i32 i32) (result i32)))
  (type $ty_r2_hook_vm  (func (param i32) (result i32)))
  (table $t_r2_hooks 2 funcref)
  (func $r2_hook_nbe_noop (param i32 i32) (result i32) (i32.const -1))
  (func $r2_hook_vm_noop  (param i32) (result i32) (i32.const 0))
  (elem (table $t_r2_hooks) (i32.const 0) func $r2_hook_nbe_noop $r2_hook_vm_noop)

  ;; Returns 1 if $e is a syntactic beta/zeta redex (LetE, App(Lam,_), or App(App(Lam,_),_))
  (func $r2_is_redex_root (param $e i32) (result i32)
    (local $tag i32)
    (local $fn i32)
    (local $ftag i32)
    (local.set $tag (call $r2_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 7)) (then (return (i32.const 1)))) ;; LetE
    (if (i32.ne (local.get $tag) (i32.const 4)) (then (return (i32.const 0)))) ;; not App
    (local.set $fn (call $r2_expr_a (local.get $e)))
    (local.set $ftag (call $r2_expr_tag (local.get $fn)))
    (if (i32.or (i32.eq (local.get $ftag) (i32.const 5)) (i32.eq (local.get $ftag) (i32.const 7)))
      (then (return (i32.const 1)))
    )
    (if (i32.eq (local.get $ftag) (i32.const 4))
      (then
        (local.set $ftag (call $r2_expr_tag (call $r2_expr_a (local.get $fn))))
        (return (i32.or (i32.eq (local.get $ftag) (i32.const 5)) (i32.eq (local.get $ftag) (i32.const 7))))
      )
    )
    (i32.const 0)
  )

  ;; Cached well-known NameIds & aux offsets (self-validating across kernel_init)
  (global $g_r2_n_bool_true  (mut i32) (i32.const 0))
  (global $g_r2_n_bool_false (mut i32) (i32.const 0))
  (global $g_r2_n_string_mk  (mut i32) (i32.const 0))
  (global $g_r2_n_string_oflist (mut i32) (i32.const 0))
  (global $g_r2_n_list_cons  (mut i32) (i32.const 0))
  (global $g_r2_n_list_nil   (mut i32) (i32.const 0))
  (global $g_r2_n_char       (mut i32) (i32.const 0))
  (global $g_r2_n_char_ofnat (mut i32) (i32.const 0))
  (global $g_r2_aux_lvl0     (mut i32) (i32.const 0))
  (global $g_r2_in_red_nat   (mut i32) (i32.const 0))
  (global $g_r2_nat_stopped  (mut i32) (i32.const 0))
  (global $g_r2_vm_fail_m    (mut i32) (i32.const 0))
  (global $g_r2_vm_fail_z    (mut i32) (i32.const 0))
  (global $g_r2_vm_fail_s    (mut i32) (i32.const 0))
  (global $g_r2_defeq_depth  (mut i32) (i32.const 0))

  ;; Scoped local-context cache key (shared state at 0x2C=ctx_id, 0x30=ctx_sp, 0x34=ctx_epoch,
  ;; automatically zeroed by $kernel_init): preserves cache hits across sibling binders
  ;; while remaining 100% sound if external code calls $lctx_push/$lctx_pop directly.
  (func $r2_ctx_get (result i32)
    (if (i32.eqz (global.get $g_lctx_sp)) (then (return (i32.const 0))))
    (if (i32.and
          (i32.eq (i32.load (i32.const 0x30)) (global.get $g_lctx_sp))
          (i32.eq (i32.load (i32.const 0x34)) (global.get $g_cache_epoch)))
      (then (return (i32.load (i32.const 0x2C))))
    )
    (global.get $g_lctx_gen)
  )

  (func $r2_lctx_save (result i32)
    (call $r2_ctx_get)
  )

  (func $r2_lctx_push (param $name i32) (param $ty i32) (param $val i32) (param $binfo i32) (result i32)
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

  (func $r2_lctx_restore (param $saved_id i32)
    (i32.store (i32.const 0x2C) (local.get $saved_id))
    (i32.store (i32.const 0x30) (global.get $g_lctx_sp))
    (i32.store (i32.const 0x34) (global.get $g_cache_epoch))
  )

  ;; ---------------------------------------------------------------------------
  ;; Internal Expr & Decl field accessors
  ;; ---------------------------------------------------------------------------
  (func $r2_expr_tag (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_a (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800004) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_b (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800008) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_c (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x0680000C) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_d (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800010) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_flags (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x0680001C) (i32.shl (local.get $e) (i32.const 5))))
  )
  (func $r2_expr_lbr (param $e i32) (result i32)
    (i32.load (i32.add (i32.const 0x06800018) (i32.shl (local.get $e) (i32.const 5))))
  )

  ;; Self-contained batch instantiation for closed args (lbr == 0 for all args[0..n-1]).
  ;; Substitutes BVar(depth + k) -> args[n - 1 - k] for 0 <= k < n, shifts BVar >= depth + n down by n.
  ;; Recursive memoized instantiation for closed args (uses 64 KiB L2 Subst Cache 0x38000000)
  (func $r2_inst_rev_closed_rec (param $e i32) (param $args_ptr i32) (param $n i32) (param $depth i32) (param $epoch i32) (result i32)
    (local $eaddr i32)
    (local $tag i32)
    (local $idx i32)
    (local $k i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $d i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $r3 i32)
    (local $d1 i32)
    (local $res i32)
    (local $caddr i32)

    (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.le_u (i32.load offset=24 (local.get $eaddr)) (local.get $depth))
      (then (return (local.get $e)))
    )
    (local.set $tag (i32.load (local.get $eaddr)))

    ;; BVar (0) — leaf, no cache needed
    (if (i32.eqz (local.get $tag))
      (then
        (local.set $idx (i32.load offset=4 (local.get $eaddr)))
        (if (i32.lt_u (local.get $idx) (local.get $depth))
          (then (return (local.get $e)))
        )
        (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
        (if (i32.lt_u (local.get $k) (local.get $n))
          (then
            (return
              (i32.load
                (i32.add
                  (local.get $args_ptr)
                  (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
          )
        )
        (return (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n))))
      )
    )

    ;; Single-hash L2/L3 Subst Cache lookup (32,768 entries x 16B = 512 KiB at 0x38000000)
    (local.set $caddr
      (i32.add (i32.const 0x38000000)
        (i32.shl
          (i32.shr_u
            (i32.xor
              (i32.mul (local.get $e) (i32.const 0x9E3779B1))
              (i32.mul (local.get $depth) (i32.const 0x85EBCA6B)))
            (i32.const 17))
          (i32.const 4))))
    (if (i32.and
          (i32.eq (i32.load offset=12 (local.get $caddr)) (local.get $epoch))
          (i32.and
            (i32.eq (i32.load (local.get $caddr)) (local.get $e))
            (i32.eq (i32.load offset=4 (local.get $caddr)) (local.get $depth))))
      (then (return (i32.load offset=8 (local.get $caddr))))
    )

    ;; App (4) — inline lbr <= depth skip AND leaf BVar substitution on children
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (local.set $d (i32.shl (local.get $a) (i32.const 5)))
        (if (i32.le_u (i32.load offset=0x06800018 (local.get $d)) (local.get $depth))
          (then (local.set $r1 (local.get $a)))
          (else
            (if (i32.eqz (i32.load offset=0x06800000 (local.get $d)))
              (then
                (local.set $idx (i32.load offset=0x06800004 (local.get $d)))
                (if (i32.lt_u (local.get $idx) (local.get $depth))
                  (then (local.set $r1 (local.get $a)))
                  (else
                    (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
                    (if (i32.lt_u (local.get $k) (local.get $n))
                      (then
                        (local.set $r1
                          (i32.load
                            (i32.add (local.get $args_ptr)
                              (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
                      )
                      (else (local.set $r1 (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n)))))
                    )
                  )
                )
              )
              (else (local.set $r1 (call $r2_inst_rev_closed_rec (local.get $a) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch))))
            )
          )
        )
        (local.set $d (i32.shl (local.get $b) (i32.const 5)))
        (if (i32.le_u (i32.load offset=0x06800018 (local.get $d)) (local.get $depth))
          (then (local.set $r2 (local.get $b)))
          (else
            (if (i32.eqz (i32.load offset=0x06800000 (local.get $d)))
              (then
                (local.set $idx (i32.load offset=0x06800004 (local.get $d)))
                (if (i32.lt_u (local.get $idx) (local.get $depth))
                  (then (local.set $r2 (local.get $b)))
                  (else
                    (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
                    (if (i32.lt_u (local.get $k) (local.get $n))
                      (then
                        (local.set $r2
                          (i32.load
                            (i32.add (local.get $args_ptr)
                              (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
                      )
                      (else (local.set $r2 (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n)))))
                    )
                  )
                )
              )
              (else (local.set $r2 (call $r2_inst_rev_closed_rec (local.get $b) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch))))
            )
          )
        )
        (if (i32.and (i32.eq (local.get $r1) (local.get $a)) (i32.eq (local.get $r2) (local.get $b)))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $r2))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; Lam (5) or ForallE (6)
    (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
      (then
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $d1 (i32.add (local.get $depth) (i32.const 1)))
        (if (i32.le_u (i32.load offset=0x06800018 (i32.shl (local.get $b) (i32.const 5))) (local.get $depth))
          (then (local.set $r1 (local.get $b)))
          (else (local.set $r1 (call $r2_inst_rev_closed_rec (local.get $b) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch))))
        )
        (if (i32.le_u (i32.load offset=0x06800018 (i32.shl (local.get $c) (i32.const 5))) (local.get $d1))
          (then (local.set $r2 (local.get $c)))
          (else (local.set $r2 (call $r2_inst_rev_closed_rec (local.get $c) (local.get $args_ptr) (local.get $n) (local.get $d1) (local.get $epoch))))
        )
        (if (i32.and (i32.eq (local.get $r1) (local.get $b)) (i32.eq (local.get $r2) (local.get $c)))
          (then (local.set $res (local.get $e)))
          (else
            (local.set $a (i32.load offset=4 (local.get $eaddr)))
            (local.set $d (i32.load offset=16 (local.get $eaddr)))
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then (local.set $res (call $expr_mk_lam (local.get $a) (local.get $r1) (local.get $r2) (local.get $d))))
              (else (local.set $res (call $expr_mk_forall (local.get $a) (local.get $r1) (local.get $r2) (local.get $d))))
            )
          )
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; LetE (7)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $d (i32.load offset=16 (local.get $eaddr)))
        (local.set $d1 (i32.add (local.get $depth) (i32.const 1)))
        (local.set $r1 (call $r2_inst_rev_closed_rec (local.get $b) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch)))
        (local.set $r2 (call $r2_inst_rev_closed_rec (local.get $c) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch)))
        (local.set $r3 (call $r2_inst_rev_closed_rec (local.get $d) (local.get $args_ptr) (local.get $n) (local.get $d1) (local.get $epoch)))
        (if (i32.and
              (i32.and (i32.eq (local.get $r1) (local.get $b)) (i32.eq (local.get $r2) (local.get $c)))
              (i32.eq (local.get $r3) (local.get $d)))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_let (i32.load offset=4 (local.get $eaddr)) (local.get $r1) (local.get $r2) (local.get $r3))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; Proj (10)
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $r1 (call $r2_inst_rev_closed_rec (local.get $c) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch)))
        (if (i32.eq (local.get $r1) (local.get $c))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_proj (i32.load offset=4 (local.get $eaddr)) (i32.load offset=8 (local.get $eaddr)) (local.get $r1))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; MData (11)
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $r1 (call $r2_inst_rev_closed_rec (local.get $a) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $epoch)))
        (if (i32.eq (local.get $r1) (local.get $a))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_mdata (local.get $r1))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    (local.get $e)
  )

  (func $r2_inst_rev_closed (param $e i32) (param $args_ptr i32) (param $n i32) (param $depth i32) (result i32)
    (local $eaddr i32)
    (local $tag i32)
    (local $idx i32)
    (local $k i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $o1 i32)
    (local $o2 i32)
    (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.le_u (i32.load offset=24 (local.get $eaddr)) (local.get $depth))
      (then (return (local.get $e)))
    )
    (local.set $tag (i32.load (local.get $eaddr)))
    ;; Leaf BVar fast-path (no epoch bump)
    (if (i32.eqz (local.get $tag))
      (then
        (local.set $idx (i32.load offset=4 (local.get $eaddr)))
        (if (i32.lt_u (local.get $idx) (local.get $depth))
          (then (return (local.get $e)))
        )
        (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
        (if (i32.lt_u (local.get $k) (local.get $n))
          (then
            (return
              (i32.load
                (i32.add
                  (local.get $args_ptr)
                  (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
          )
        )
        (return (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n))))
      )
    )
    ;; Shallow App fast-path: both children are closed (lbr <= depth) or BVar (zero epoch bump, zero Subst Cache)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $r1 (i32.load offset=4 (local.get $eaddr)))
        (local.set $r2 (i32.load offset=8 (local.get $eaddr)))
        (local.set $o1 (i32.shl (local.get $r1) (i32.const 5)))
        (local.set $o2 (i32.shl (local.get $r2) (i32.const 5)))
        (if (i32.and
              (i32.or (i32.le_u (i32.load offset=0x06800018 (local.get $o1)) (local.get $depth))
                      (i32.eqz (i32.load offset=0x06800000 (local.get $o1))))
              (i32.or (i32.le_u (i32.load offset=0x06800018 (local.get $o2)) (local.get $depth))
                      (i32.eqz (i32.load offset=0x06800000 (local.get $o2)))))
          (then
            (if (i32.gt_u (i32.load offset=0x06800018 (local.get $o1)) (local.get $depth))
              (then
                (local.set $idx (i32.load offset=0x06800004 (local.get $o1)))
                (if (i32.ge_u (local.get $idx) (local.get $depth))
                  (then
                    (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
                    (if (i32.lt_u (local.get $k) (local.get $n))
                      (then
                        (local.set $r1
                          (i32.load
                            (i32.add (local.get $args_ptr)
                              (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
                      )
                      (else (local.set $r1 (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n)))))
                    )
                  )
                )
              )
            )
            (if (i32.gt_u (i32.load offset=0x06800018 (local.get $o2)) (local.get $depth))
              (then
                (local.set $idx (i32.load offset=0x06800004 (local.get $o2)))
                (if (i32.ge_u (local.get $idx) (local.get $depth))
                  (then
                    (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
                    (if (i32.lt_u (local.get $k) (local.get $n))
                      (then
                        (local.set $r2
                          (i32.load
                            (i32.add (local.get $args_ptr)
                              (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
                      )
                      (else (local.set $r2 (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n)))))
                    )
                  )
                )
              )
            )
            (return (call $expr_mk_app (local.get $r1) (local.get $r2)))
          )
        )
      )
    )
    (call $r2_inst_rev_closed_rec
      (local.get $e) (local.get $args_ptr) (local.get $n) (local.get $depth) (call $subst_next_epoch))
  )

  ;; Zero-allocation syntactic check: returns 1 ONLY IF inst(e, args_ptr[0..n-1], depth)
  ;; is syntactically alpha-equal to $target (guaranteed is_def_eq_types == 1).
  ;; Returns 0 on mismatch or budget exhaustion (caller falls back to $r2_inst_rev_closed + $is_def_eq_types).
  (global $g_r2_inst_eq_budget (mut i32) (i32.const 0))

  (func $r2_inst_eq_closed_rec (param $e i32) (param $args_ptr i32) (param $n i32) (param $depth i32) (param $target i32) (result i32)
    (local $eaddr i32)
    (local $taddr i32)
    (local $tag i32)
    (local $idx i32)
    (local $k i32)
    (local $rem i32)

    (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.le_u (i32.load offset=24 (local.get $eaddr)) (local.get $depth))
      (then (return (i32.eq (local.get $e) (local.get $target))))
    )
    (local.set $tag (i32.load (local.get $eaddr)))

    ;; BVar (0)
    (if (i32.eqz (local.get $tag))
      (then
        (local.set $idx (i32.load offset=4 (local.get $eaddr)))
        (if (i32.lt_u (local.get $idx) (local.get $depth))
          (then (return (i32.eq (local.get $e) (local.get $target))))
        )
        (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
        (if (i32.lt_u (local.get $k) (local.get $n))
          (then
            (return
              (i32.eq
                (i32.load
                  (i32.add
                    (local.get $args_ptr)
                    (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2))))
                (local.get $target)))
          )
        )
        (local.set $taddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $target) (i32.const 5))))
        (return
          (i32.and
            (i32.eqz (i32.load (local.get $taddr)))
            (i32.eq (i32.load offset=4 (local.get $taddr)) (i32.sub (local.get $idx) (local.get $n)))))
      )
    )

    ;; Step budget to avoid exponential blowup on DAGs
    (local.set $rem (i32.sub (global.get $g_r2_inst_eq_budget) (i32.const 1)))
    (if (i32.le_s (local.get $rem) (i32.const 0)) (then (return (i32.const 0))))
    (global.set $g_r2_inst_eq_budget (local.get $rem))

    (local.set $taddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $target) (i32.const 5))))
    (if (i32.ne (i32.load (local.get $taddr)) (local.get $tag))
      (then (return (i32.const 0)))
    )

    ;; App (4): check fn (a) first so head mismatches fail immediately, then arg (b)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (if (i32.eqz
              (call $r2_inst_eq_closed_rec
                (i32.load offset=4 (local.get $eaddr))
                (local.get $args_ptr) (local.get $n) (local.get $depth)
                (i32.load offset=4 (local.get $taddr))))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_inst_eq_closed_rec
            (i32.load offset=8 (local.get $eaddr))
            (local.get $args_ptr) (local.get $n) (local.get $depth)
            (i32.load offset=8 (local.get $taddr))))
      )
    )

    ;; Lam (5) / ForallE (6): alpha-equivalence ignores binder name and binfo
    (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
      (then
        (if (i32.eqz
              (call $r2_inst_eq_closed_rec
                (i32.load offset=8 (local.get $eaddr))
                (local.get $args_ptr) (local.get $n) (local.get $depth)
                (i32.load offset=8 (local.get $taddr))))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_inst_eq_closed_rec
            (i32.load offset=12 (local.get $eaddr))
            (local.get $args_ptr) (local.get $n) (i32.add (local.get $depth) (i32.const 1))
            (i32.load offset=12 (local.get $taddr))))
      )
    )

    ;; LetE (7)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (if (i32.eqz
              (call $r2_inst_eq_closed_rec
                (i32.load offset=8 (local.get $eaddr))
                (local.get $args_ptr) (local.get $n) (local.get $depth)
                (i32.load offset=8 (local.get $taddr))))
          (then (return (i32.const 0)))
        )
        (if (i32.eqz
              (call $r2_inst_eq_closed_rec
                (i32.load offset=12 (local.get $eaddr))
                (local.get $args_ptr) (local.get $n) (local.get $depth)
                (i32.load offset=12 (local.get $taddr))))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_inst_eq_closed_rec
            (i32.load offset=16 (local.get $eaddr))
            (local.get $args_ptr) (local.get $n) (i32.add (local.get $depth) (i32.const 1))
            (i32.load offset=16 (local.get $taddr))))
      )
    )

    ;; Proj (10)
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then
        (if (i32.or
              (i32.ne (i32.load offset=4 (local.get $eaddr)) (i32.load offset=4 (local.get $taddr)))
              (i32.ne (i32.load offset=8 (local.get $eaddr)) (i32.load offset=8 (local.get $taddr))))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_inst_eq_closed_rec
            (i32.load offset=12 (local.get $eaddr))
            (local.get $args_ptr) (local.get $n) (local.get $depth)
            (i32.load offset=12 (local.get $taddr))))
      )
    )

    ;; MData (11)
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then
        (return
          (call $r2_inst_eq_closed_rec
            (i32.load offset=4 (local.get $eaddr))
            (local.get $args_ptr) (local.get $n) (local.get $depth)
            (i32.load offset=4 (local.get $taddr))))
      )
    )

    (i32.eq (local.get $e) (local.get $target))
  )

  (func $r2_inst_eq_closed (param $e i32) (param $args_ptr i32) (param $n i32) (param $depth i32) (param $target i32) (result i32)
    (global.set $g_r2_inst_eq_budget (i32.const 128))
    (call $r2_inst_eq_closed_rec (local.get $e) (local.get $args_ptr) (local.get $n) (local.get $depth) (local.get $target))
  )

  ;; Recursive memoized range abstraction for contiguous FVars (fvar_base+1 .. fvar_base+n)
  ;; Maps fvar_id in (fvar_base, fvar_base+n] -> BVar(depth + (fvar_base + n - fvar_id)).
  ;; Assumes input e has loose_bvar_range == 0 (always true for infer_type results).
  (func $r2_abstract_range_rec (param $e i32) (param $fvar_base i32) (param $n i32) (param $depth i32) (param $epoch i32) (result i32)
    (local $eaddr i32)
    (local $tag i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $d i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $r3 i32)
    (local $d1 i32)
    (local $res i32)
    (local $caddr i32)
    (local $hi i32)

    (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
    ;; O(1) subtree prune: no FVar anywhere inside $e
    (if (i32.eqz (i32.load offset=28 (local.get $eaddr)))
      (then (return (local.get $e)))
    )
    (local.set $tag (i32.load (local.get $eaddr)))

    ;; FVar (1) — leaf, no cache needed
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $hi (i32.add (local.get $fvar_base) (local.get $n)))
        (if (i32.and (i32.gt_u (local.get $a) (local.get $fvar_base))
                     (i32.le_u (local.get $a) (local.get $hi)))
          (then
            (return (call $expr_mk_bvar (i32.add (local.get $depth) (i32.sub (local.get $hi) (local.get $a)))))
          )
        )
        (return (local.get $e))
      )
    )

    ;; Single-hash 64 KiB L2 Subst Cache lookup
    (local.set $caddr
      (i32.add (i32.const 0x38000000)
        (i32.shl
          (i32.shr_u
            (i32.xor
              (i32.mul (local.get $e) (i32.const 0x9E3779B1))
              (i32.mul (local.get $depth) (i32.const 0x85EBCA6B)))
            (i32.const 20))
          (i32.const 4))))
    (if (i32.and
          (i32.eq (i32.load offset=12 (local.get $caddr)) (local.get $epoch))
          (i32.and
            (i32.eq (i32.load (local.get $caddr)) (local.get $e))
            (i32.eq (i32.load offset=4 (local.get $caddr)) (local.get $depth))))
      (then (return (i32.load offset=8 (local.get $caddr))))
    )

    ;; App (4)
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (if (i32.eqz (i32.load offset=0x0680001C (i32.shl (local.get $a) (i32.const 5))))
          (then (local.set $r1 (local.get $a)))
          (else (local.set $r1 (call $r2_abstract_range_rec (local.get $a) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch))))
        )
        (if (i32.eqz (i32.load offset=0x0680001C (i32.shl (local.get $b) (i32.const 5))))
          (then (local.set $r2 (local.get $b)))
          (else (local.set $r2 (call $r2_abstract_range_rec (local.get $b) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch))))
        )
        (if (i32.and (i32.eq (local.get $r1) (local.get $a)) (i32.eq (local.get $r2) (local.get $b)))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $r2))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; Lam (5) or ForallE (6)
    (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
      (then
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $d1 (i32.add (local.get $depth) (i32.const 1)))
        (if (i32.eqz (i32.load offset=0x0680001C (i32.shl (local.get $b) (i32.const 5))))
          (then (local.set $r1 (local.get $b)))
          (else (local.set $r1 (call $r2_abstract_range_rec (local.get $b) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch))))
        )
        (if (i32.eqz (i32.load offset=0x0680001C (i32.shl (local.get $c) (i32.const 5))))
          (then (local.set $r2 (local.get $c)))
          (else (local.set $r2 (call $r2_abstract_range_rec (local.get $c) (local.get $fvar_base) (local.get $n) (local.get $d1) (local.get $epoch))))
        )
        (if (i32.and (i32.eq (local.get $r1) (local.get $b)) (i32.eq (local.get $r2) (local.get $c)))
          (then (local.set $res (local.get $e)))
          (else
            (local.set $a (i32.load offset=4 (local.get $eaddr)))
            (local.set $d (i32.load offset=16 (local.get $eaddr)))
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then (local.set $res (call $expr_mk_lam (local.get $a) (local.get $r1) (local.get $r2) (local.get $d))))
              (else (local.set $res (call $expr_mk_forall (local.get $a) (local.get $r1) (local.get $r2) (local.get $d))))
            )
          )
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; LetE (7)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (local.set $b (i32.load offset=8 (local.get $eaddr)))
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $d (i32.load offset=16 (local.get $eaddr)))
        (local.set $d1 (i32.add (local.get $depth) (i32.const 1)))
        (local.set $r1 (call $r2_abstract_range_rec (local.get $b) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch)))
        (local.set $r2 (call $r2_abstract_range_rec (local.get $c) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch)))
        (local.set $r3 (call $r2_abstract_range_rec (local.get $d) (local.get $fvar_base) (local.get $n) (local.get $d1) (local.get $epoch)))
        (if (i32.and
              (i32.and (i32.eq (local.get $r1) (local.get $b)) (i32.eq (local.get $r2) (local.get $c)))
              (i32.eq (local.get $r3) (local.get $d)))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_let (i32.load offset=4 (local.get $eaddr)) (local.get $r1) (local.get $r2) (local.get $r3))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; Proj (10)
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then
        (local.set $c (i32.load offset=12 (local.get $eaddr)))
        (local.set $r1 (call $r2_abstract_range_rec (local.get $c) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch)))
        (if (i32.eq (local.get $r1) (local.get $c))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_proj (i32.load offset=4 (local.get $eaddr)) (i32.load offset=8 (local.get $eaddr)) (local.get $r1))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    ;; MData (11)
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $r1 (call $r2_abstract_range_rec (local.get $a) (local.get $fvar_base) (local.get $n) (local.get $depth) (local.get $epoch)))
        (if (i32.eq (local.get $r1) (local.get $a))
          (then (local.set $res (local.get $e)))
          (else (local.set $res (call $expr_mk_mdata (local.get $r1))))
        )
        (i32.store (local.get $caddr) (local.get $e))
        (i32.store offset=4 (local.get $caddr) (local.get $depth))
        (i32.store offset=8 (local.get $caddr) (local.get $res))
        (i32.store offset=12 (local.get $caddr) (local.get $epoch))
        (return (local.get $res))
      )
    )

    (local.get $e)
  )

  (func $r2_abstract_range (param $e i32) (param $fvar_base i32) (param $n i32) (result i32)
    (local $eaddr i32)
    (local $a i32)
    (local $hi i32)
    (if (i32.eqz (local.get $n)) (then (return (local.get $e))))
    (local.set $eaddr (i32.add (i32.const 0x06800000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.eqz (i32.load offset=28 (local.get $eaddr)))
      (then (return (local.get $e)))
    )
    ;; Leaf FVar fast-path (no epoch bump)
    (if (i32.eq (i32.load (local.get $eaddr)) (i32.const 1))
      (then
        (local.set $a (i32.load offset=4 (local.get $eaddr)))
        (local.set $hi (i32.add (local.get $fvar_base) (local.get $n)))
        (if (i32.and (i32.gt_u (local.get $a) (local.get $fvar_base))
                     (i32.le_u (local.get $a) (local.get $hi)))
          (then (return (call $expr_mk_bvar (i32.sub (local.get $hi) (local.get $a)))))
        )
        (return (local.get $e))
      )
    )
    (call $r2_abstract_range_rec
      (local.get $e) (local.get $fvar_base) (local.get $n) (i32.const 0) (call $subst_next_epoch))
  )

  (func $r2_decl_kind (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800000) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_lparams_off (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800008) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_lparams_len (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x3280000C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_value (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800014) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_hints (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800018) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra1 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x3280001C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra2 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800020) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra3 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800024) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra4 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800028) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra5 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x3280002C) (i32.shl (local.get $d) (i32.const 6))))
  )
  (func $r2_decl_extra6 (param $d i32) (result i32)
    (i32.load (i32.add (i32.const 0x32800030) (i32.shl (local.get $d) (i32.const 6))))
  )

  ;; Zero-leak wrapper around $expr_subst_levels: reclaims $g_aux_ptr if no new Expr was allocated.
  (func $r2_subst_levels (param $e i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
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

  ;; ---------------------------------------------------------------------------
  ;; Work Stack A push helper (canary at 0x3AFFFFFC)
  ;; Returns 1 on success, 0 on overflow (sets ERR_STACK_OVERFLOW = 13)
  ;; ---------------------------------------------------------------------------
  (func $r2_spa_push (param $val i32) (result i32)
    (local $sp i32)
    (local.set $sp (global.get $g_sp_a))
    (if (i32.ge_u (local.get $sp) (i32.const 0x3AFFFFF0))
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
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    (call $r2_str_eq3 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 78) (i32.const 97) (i32.const 116))
  )

  ;; Check if NameId is "Nat.zero"
  (func $r2_name_is_nat_zero (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_nat (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "zero" = 0x6F72657A
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x6F72657A))
  )

  ;; Check if NameId is "Nat.succ"
  (func $r2_name_is_nat_succ (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_nat (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "succ" = 0x63637573
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x63637573))
  )

  ;; Check if NameId is top-level "Quot"
  (func $r2_name_is_quot (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    ;; "Quot" = 0x746F7551
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x746F7551))
  )

  ;; Check if NameId is "Quot.lift"
  (func $r2_name_is_quot_lift (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_quot (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "lift" = 0x7466696C
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x7466696C))
  )

  ;; Check if NameId is "Quot.mk"
  (func $r2_name_is_quot_mk (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_quot (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "mk" = 'm'(109), 'k'(107)
    (call $r2_str_eq2 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 109) (i32.const 107))
  )

  ;; Check if NameId is "Quot.ind"
  (func $r2_name_is_quot_ind (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_quot (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    ;; "ind" = 'i'(105), 'n'(110), 'd'(100)
    (call $r2_str_eq3 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 105) (i32.const 110) (i32.const 100))
  )

  ;; Check if NameId is top-level "String"
  (func $r2_name_is_string (param $nid i32) (result i32)
    (local $addr i32)
    (local $s i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    (local.set $s (i32.load (i32.add (local.get $addr) (i32.const 8))))
    (if (i32.ne (i32.load (local.get $s)) (i32.const 6)) (then (return (i32.const 0))))
    ;; "Stri" = 0x69727453, 'n'=110, 'g'=103
    (if (i32.ne (i32.load (i32.add (local.get $s) (i32.const 4))) (i32.const 0x69727453)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load8_u (i32.add (local.get $s) (i32.const 8))) (i32.const 110)) (then (return (i32.const 0))))
    (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 9))) (i32.const 103))
  )

  ;; Check if NameId is "String.mk"
  (func $r2_name_is_string_mk (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_string (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    (call $r2_str_eq2 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 109) (i32.const 107))
  )

  ;; Check if NameId is top-level 4-byte ASCII name (e.g. "Bool", "List", "Char")
  (func $r2_name_is_top4 (param $nid i32) (param $word i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0)) (then (return (i32.const 0))))
    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $word))
  )

  ;; ---------------------------------------------------------------------------
  ;; $red_match_nat_op(name: i32) -> i32
  ;; Returns opcode 1..16 if name == Nat.<op>, else 0:
  ;;   1=succ, 2=pred, 3=add, 4=sub, 5=mul, 6=div, 7=mod, 8=pow,
  ;;   9=gcd, 10=beq, 11=ble, 12=land, 13=lor, 14=xor, 15=shiftLeft, 16=shiftRight
  ;; ---------------------------------------------------------------------------
  (func $red_match_nat_op (param $nid i32) (result i32)
    (local $addr i32)
    (local $s i32)
    (local $len i32)
    (local $w0 i32)
    (local $w1 i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_nat (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    (local.set $s (i32.load (i32.add (local.get $addr) (i32.const 8))))
    (local.set $len (i32.load (local.get $s)))

    (if (i32.eq (local.get $len) (i32.const 3))
      (then
        (if (call $r2_str_eq3 (local.get $s) (i32.const 97)  (i32.const 100) (i32.const 100)) (then (return (i32.const 3))))  ;; add
        (if (call $r2_str_eq3 (local.get $s) (i32.const 115) (i32.const 117) (i32.const 98))  (then (return (i32.const 4))))  ;; sub
        (if (call $r2_str_eq3 (local.get $s) (i32.const 109) (i32.const 117) (i32.const 108)) (then (return (i32.const 5))))  ;; mul
        (if (call $r2_str_eq3 (local.get $s) (i32.const 100) (i32.const 105) (i32.const 118)) (then (return (i32.const 6))))  ;; div
        (if (call $r2_str_eq3 (local.get $s) (i32.const 109) (i32.const 111) (i32.const 100)) (then (return (i32.const 7))))  ;; mod
        (if (call $r2_str_eq3 (local.get $s) (i32.const 112) (i32.const 111) (i32.const 119)) (then (return (i32.const 8))))  ;; pow
        (if (call $r2_str_eq3 (local.get $s) (i32.const 103) (i32.const 99)  (i32.const 100)) (then (return (i32.const 9))))  ;; gcd
        (if (call $r2_str_eq3 (local.get $s) (i32.const 98)  (i32.const 101) (i32.const 113)) (then (return (i32.const 10)))) ;; beq
        (if (call $r2_str_eq3 (local.get $s) (i32.const 98)  (i32.const 108) (i32.const 101)) (then (return (i32.const 11)))) ;; ble
        (if (call $r2_str_eq3 (local.get $s) (i32.const 108) (i32.const 111) (i32.const 114)) (then (return (i32.const 13)))) ;; lor
        (if (call $r2_str_eq3 (local.get $s) (i32.const 120) (i32.const 111) (i32.const 114)) (then (return (i32.const 14)))) ;; xor
        (return (i32.const 0))
      )
    )

    (if (i32.eq (local.get $len) (i32.const 4))
      (then
        (local.set $w0 (i32.load (i32.add (local.get $s) (i32.const 4))))
        (if (i32.eq (local.get $w0) (i32.const 0x63637573)) (then (return (i32.const 1))))  ;; succ
        (if (i32.eq (local.get $w0) (i32.const 0x64657270)) (then (return (i32.const 2))))  ;; pred
        (if (i32.eq (local.get $w0) (i32.const 0x646E616C)) (then (return (i32.const 12)))) ;; land
        (return (i32.const 0))
      )
    )

    (if (i32.eq (local.get $len) (i32.const 9))
      (then
        ;; "shiftLeft": "shif"=0x66696873, "tLef"=0x66654C74, 't'=116
        (local.set $w0 (i32.load (i32.add (local.get $s) (i32.const 4))))
        (local.set $w1 (i32.load (i32.add (local.get $s) (i32.const 8))))
        (if (i32.and
              (i32.eq (local.get $w0) (i32.const 0x66696873))
              (i32.and
                (i32.eq (local.get $w1) (i32.const 0x66654C74))
                (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 12))) (i32.const 116))))
          (then (return (i32.const 15)))
        )
        (return (i32.const 0))
      )
    )

    (if (i32.eq (local.get $len) (i32.const 10))
      (then
        ;; "shiftRight": "shif"=0x66696873, "tRig"=0x67695274, 'h'=104, 't'=116
        (local.set $w0 (i32.load (i32.add (local.get $s) (i32.const 4))))
        (local.set $w1 (i32.load (i32.add (local.get $s) (i32.const 8))))
        (if (i32.and
              (i32.eq (local.get $w0) (i32.const 0x66696873))
              (i32.and
                (i32.eq (local.get $w1) (i32.const 0x67695274))
                (i32.and
                  (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 12))) (i32.const 104))
                  (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 13))) (i32.const 116)))))
          (then (return (i32.const 16)))
        )
      )
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Well-known Name / Expr builders (using Work Stack A scratch, cached)
  ;; ---------------------------------------------------------------------------
  (func $r2_intern_words (param $w0 i32) (param $w1 i32) (param $len i32) (result i32)
    (local $sp0 i32)
    (local $off i32)
    (local.set $sp0 (global.get $g_sp_a))
    (if (i32.eqz (call $r2_spa_push (local.get $w0)))
      (then (return (i32.const 0)))
    )
    (if (i32.gt_u (local.get $len) (i32.const 4))
      (then
        (if (i32.eqz (call $r2_spa_push (local.get $w1)))
          (then
            (global.set $g_sp_a (local.get $sp0))
            (return (i32.const 0))
          )
        )
      )
    )
    (local.set $off (call $str_intern (local.get $sp0) (local.get $len)))
    (global.set $g_sp_a (local.get $sp0))
    (local.get $off)
  )

  (func $r2_get_bool_name (param $is_true i32) (result i32)
    (local $cid i32)
    (local $addr i32)
    (local $s i32)
    (local $n_bool i32)
    (if (local.get $is_true)
      (then
        (local.set $cid (global.get $g_r2_n_bool_true))
        (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                     (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
          (then
            (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $cid) (i32.const 4))))
            (if (i32.and
                  (i32.eq (i32.load (local.get $addr)) (i32.const 1))
                  (i32.and
                    (call $r2_name_is_top4 (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0x6C6F6F42))
                    (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x65757274))))
              (then (return (local.get $cid)))
            )
          )
        )
        (local.set $n_bool (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x6C6F6F42) (i32.const 0) (i32.const 4))))
        (local.set $cid (call $name_mk_str (local.get $n_bool) (call $r2_intern_words (i32.const 0x65757274) (i32.const 0) (i32.const 4))))
        (global.set $g_r2_n_bool_true (local.get $cid))
        (return (local.get $cid))
      )
    )
    (local.set $cid (global.get $g_r2_n_bool_false))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $cid) (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (call $r2_name_is_top4 (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0x6C6F6F42)))
          (then
            (local.set $s (i32.load (i32.add (local.get $addr) (i32.const 8))))
            (if (i32.and
                  (i32.eq (i32.load (local.get $s)) (i32.const 5))
                  (i32.and
                    (i32.eq (i32.load (i32.add (local.get $s) (i32.const 4))) (i32.const 0x736C6166))
                    (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 8))) (i32.const 101))))
              (then (return (local.get $cid)))
            )
          )
        )
      )
    )
    (local.set $n_bool (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x6C6F6F42) (i32.const 0) (i32.const 4))))
    (local.set $cid (call $name_mk_str (local.get $n_bool) (call $r2_intern_words (i32.const 0x736C6166) (i32.const 101) (i32.const 5))))
    (global.set $g_r2_n_bool_false (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_aux_lvl0 (result i32)
    (local $off i32)
    (local.set $off (global.get $g_r2_aux_lvl0))
    (if (i32.and
          (i32.ge_u (local.get $off) (i32.const 0x2E800000))
          (i32.and
            (i32.lt_u (local.get $off) (global.get $g_aux_ptr))
            (i32.eqz (i32.load (local.get $off)))))
      (then (return (local.get $off)))
    )
    (local.set $off (call $aux_alloc (i32.const 1)))
    (if (local.get $off)
      (then
        (i32.store (local.get $off) (i32.const 0))
        (global.set $g_r2_aux_lvl0 (local.get $off))
      )
    )
    (local.get $off)
  )

  ;; Check if NameId is "String.ofList"
  (func $r2_name_is_string_oflist (param $nid i32) (result i32)
    (local $addr i32)
    (local $soff i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (if (i32.eqz (call $r2_name_is_string (i32.load (i32.add (local.get $addr) (i32.const 4))))) (then (return (i32.const 0))))
    (local.set $soff (i32.load (i32.add (local.get $addr) (i32.const 8))))
    (if (i32.ne (i32.load (local.get $soff)) (i32.const 6)) (then (return (i32.const 0))))
    ;; "ofList" = 0x694C666F ('o','f','L','i'), 's'=115, 't'=116
    (if (i32.ne (i32.load (i32.add (local.get $soff) (i32.const 4))) (i32.const 0x694C666F)) (then (return (i32.const 0))))
    (if (i32.ne (i32.load8_u (i32.add (local.get $soff) (i32.const 8))) (i32.const 115)) (then (return (i32.const 0))))
    (i32.eq (i32.load8_u (i32.add (local.get $soff) (i32.const 9))) (i32.const 116))
  )

  (func $r2_get_string_oflist_name (result i32)
    (local $cid i32)
    (local $n_str i32)
    (local.set $cid (global.get $g_r2_n_string_oflist))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (if (call $r2_name_is_string_oflist (local.get $cid))
          (then (return (local.get $cid)))
        )
      )
    )
    ;; "String" = 0x69727453, 0x676E (len 6); "ofList" = 0x694C666F, 0x7473 (len 6)
    (local.set $n_str (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x69727453) (i32.const 0x676E) (i32.const 6))))
    (local.set $cid (call $name_mk_str (local.get $n_str) (call $r2_intern_words (i32.const 0x694C666F) (i32.const 0x7473) (i32.const 6))))
    (global.set $g_r2_n_string_oflist (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_string_mk_name (result i32)
    (local $cid i32)
    (local $n_str i32)
    (local.set $cid (global.get $g_r2_n_string_mk))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (if (call $r2_name_is_string_mk (local.get $cid))
          (then (return (local.get $cid)))
        )
      )
    )
    ;; "String" = 0x69727453, 0x676E (len 6); "mk" = 0x6B6D (len 2)
    (local.set $n_str (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x69727453) (i32.const 0x676E) (i32.const 6))))
    (local.set $cid (call $name_mk_str (local.get $n_str) (call $r2_intern_words (i32.const 0x6B6D) (i32.const 0) (i32.const 2))))
    (global.set $g_r2_n_string_mk (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_char_name (result i32)
    (local $cid i32)
    (local.set $cid (global.get $g_r2_n_char))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        ;; "Char" = 0x72616843
        (if (call $r2_name_is_top4 (local.get $cid) (i32.const 0x72616843))
          (then (return (local.get $cid)))
        )
      )
    )
    (local.set $cid (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x72616843) (i32.const 0) (i32.const 4))))
    (global.set $g_r2_n_char (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_char_ofnat_name (result i32)
    (local $cid i32)
    (local $addr i32)
    (local $s i32)
    (local.set $cid (global.get $g_r2_n_char_ofnat))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $cid) (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (call $r2_name_is_top4 (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0x72616843)))
          (then
            (local.set $s (i32.load (i32.add (local.get $addr) (i32.const 8))))
            ;; "ofNat" = 0x614E666F, 't'=116
            (if (i32.and
                  (i32.eq (i32.load (local.get $s)) (i32.const 5))
                  (i32.and
                    (i32.eq (i32.load (i32.add (local.get $s) (i32.const 4))) (i32.const 0x614E666F))
                    (i32.eq (i32.load8_u (i32.add (local.get $s) (i32.const 8))) (i32.const 116))))
              (then (return (local.get $cid)))
            )
          )
        )
      )
    )
    (local.set $cid
      (call $name_mk_str
        (call $r2_get_char_name)
        (call $r2_intern_words (i32.const 0x614E666F) (i32.const 116) (i32.const 5))))
    (global.set $g_r2_n_char_ofnat (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_list_nil_name (result i32)
    (local $cid i32)
    (local $addr i32)
    (local $n_list i32)
    (local.set $cid (global.get $g_r2_n_list_nil))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $cid) (i32.const 4))))
        ;; "List" = 0x7473694C, "nil" = 110, 105, 108
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (i32.and
                (call $r2_name_is_top4 (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0x7473694C))
                (call $r2_str_eq3 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 110) (i32.const 105) (i32.const 108))))
          (then (return (local.get $cid)))
        )
      )
    )
    (local.set $n_list (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x7473694C) (i32.const 0) (i32.const 4))))
    (local.set $cid (call $name_mk_str (local.get $n_list) (call $r2_intern_words (i32.const 0x006C696E) (i32.const 0) (i32.const 3))))
    (global.set $g_r2_n_list_nil (local.get $cid))
    (local.get $cid)
  )

  (func $r2_get_list_cons_name (result i32)
    (local $cid i32)
    (local $addr i32)
    (local $n_list i32)
    (local.set $cid (global.get $g_r2_n_list_cons))
    (if (i32.and (i32.ne (local.get $cid) (i32.const 0))
                 (i32.lt_u (local.get $cid) (global.get $g_name_cnt)))
      (then
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $cid) (i32.const 4))))
        ;; "List" = 0x7473694C, "cons" = 0x736E6F63
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (i32.and
                (call $r2_name_is_top4 (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.const 0x7473694C))
                (call $r2_str_eq4 (i32.load (i32.add (local.get $addr) (i32.const 8))) (i32.const 0x736E6F63))))
          (then (return (local.get $cid)))
        )
      )
    )
    (local.set $n_list (call $name_mk_str (i32.const 0) (call $r2_intern_words (i32.const 0x7473694C) (i32.const 0) (i32.const 4))))
    (local.set $cid (call $name_mk_str (local.get $n_list) (call $r2_intern_words (i32.const 0x736E6F63) (i32.const 0) (i32.const 4))))
    (global.set $g_r2_n_list_cons (local.get $cid))
    (local.get $cid)
  )

  ;; Expand LitStr expr into List.cons.{0} Char (Char.ofNat cp0) ... (List.nil.{0} Char)
  ;; Decodes UTF-8 codepoints onto Work Stack A, then builds the List in reverse.
  (func $r2_lit_str_to_list (param $lit_str i32) (result i32)
    (local $str_off i32)
    (local $len i32)
    (local $i i32)
    (local $sp0 i32)
    (local $lvl0_off i32)
    (local $c_char i32)
    (local $c_ofnat i32)
    (local $c_cons_char i32)
    (local $cur i32)
    (local $b0 i32)
    (local $b1 i32)
    (local $b2 i32)
    (local $b3 i32)
    (local $cp i32)
    (local $ch i32)

    (local.set $str_off (call $r2_expr_a (local.get $lit_str)))
    (local.set $len (i32.load (local.get $str_off)))
    (local.set $lvl0_off (call $r2_get_aux_lvl0))
    (local.set $c_char (call $expr_mk_const (call $r2_get_char_name) (i32.const 0) (i32.const 0)))
    (local.set $c_ofnat (call $expr_mk_const (call $r2_get_char_ofnat_name) (i32.const 0) (i32.const 0)))
    (local.set $cur
      (call $expr_mk_app
        (call $expr_mk_const (call $r2_get_list_nil_name) (local.get $lvl0_off) (i32.const 1))
        (local.get $c_char)))

    (if (i32.gt_u (local.get $len) (i32.const 0))
      (then
        (local.set $sp0 (global.get $g_sp_a))
        (local.set $i (i32.const 0))
        (block $dec_done
          (loop $dec_lp
            (br_if $dec_done (i32.ge_u (local.get $i) (local.get $len)))
            (local.set $b0 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 4)) (local.get $i))))
            (if (i32.lt_u (local.get $b0) (i32.const 0x80))
              (then
                (local.set $cp (local.get $b0))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
              )
              (else
                (if (i32.and
                      (i32.eq (i32.and (local.get $b0) (i32.const 0xE0)) (i32.const 0xC0))
                      (i32.lt_u (i32.add (local.get $i) (i32.const 1)) (local.get $len)))
                  (then
                    (local.set $b1 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 5)) (local.get $i))))
                    (local.set $cp
                      (i32.or
                        (i32.shl (i32.and (local.get $b0) (i32.const 0x1F)) (i32.const 6))
                        (i32.and (local.get $b1) (i32.const 0x3F))))
                    (local.set $i (i32.add (local.get $i) (i32.const 2)))
                  )
                  (else
                    (if (i32.and
                          (i32.eq (i32.and (local.get $b0) (i32.const 0xF0)) (i32.const 0xE0))
                          (i32.lt_u (i32.add (local.get $i) (i32.const 2)) (local.get $len)))
                      (then
                        (local.set $b1 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 5)) (local.get $i))))
                        (local.set $b2 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 6)) (local.get $i))))
                        (local.set $cp
                          (i32.or
                            (i32.or
                              (i32.shl (i32.and (local.get $b0) (i32.const 0x0F)) (i32.const 12))
                              (i32.shl (i32.and (local.get $b1) (i32.const 0x3F)) (i32.const 6)))
                            (i32.and (local.get $b2) (i32.const 0x3F))))
                        (local.set $i (i32.add (local.get $i) (i32.const 3)))
                      )
                      (else
                        (if (i32.and
                              (i32.eq (i32.and (local.get $b0) (i32.const 0xF8)) (i32.const 0xF0))
                              (i32.lt_u (i32.add (local.get $i) (i32.const 3)) (local.get $len)))
                          (then
                            (local.set $b1 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 5)) (local.get $i))))
                            (local.set $b2 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 6)) (local.get $i))))
                            (local.set $b3 (i32.load8_u (i32.add (i32.add (local.get $str_off) (i32.const 7)) (local.get $i))))
                            (local.set $cp
                              (i32.or
                                (i32.or
                                  (i32.shl (i32.and (local.get $b0) (i32.const 0x07)) (i32.const 18))
                                  (i32.shl (i32.and (local.get $b1) (i32.const 0x3F)) (i32.const 12)))
                                (i32.or
                                  (i32.shl (i32.and (local.get $b2) (i32.const 0x3F)) (i32.const 6))
                                  (i32.and (local.get $b3) (i32.const 0x3F)))))
                            (local.set $i (i32.add (local.get $i) (i32.const 4)))
                          )
                          (else
                            (local.set $cp (local.get $b0))
                            (local.set $i (i32.add (local.get $i) (i32.const 1)))
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
            (if (i32.eqz (call $r2_spa_push (local.get $cp)))
              (then
                (global.set $g_sp_a (local.get $sp0))
                (return (local.get $cur))
              )
            )
            (br $dec_lp)
          )
        )
        (local.set $c_cons_char
          (call $expr_mk_app
            (call $expr_mk_const (call $r2_get_list_cons_name) (local.get $lvl0_off) (i32.const 1))
            (local.get $c_char)))
        (block $done
          (loop $lp
            (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $sp0)))
            (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
            (local.set $cp (i32.load (global.get $g_sp_a)))
            (local.set $ch (call $expr_mk_app (local.get $c_ofnat) (call $expr_mk_lit_nat (local.get $cp) (i32.const 0))))
            (local.set $cur (call $expr_mk_app (call $expr_mk_app (local.get $c_cons_char) (local.get $ch)) (local.get $cur)))
            (br $lp)
          )
        )
      )
    )
    (local.get $cur)
  )

  ;; Expand LitStr expr into String.ofList (Lean 4.24+) if in env, else String.mk (older Lean 4)
  (func $r2_lit_str_to_expr (param $lit_str i32) (result i32)
    (local $n_oflist i32)
    (local.set $n_oflist (call $r2_get_string_oflist_name))
    (if (call $env_find (local.get $n_oflist))
      (then
        (return
          (call $expr_mk_app
            (call $expr_mk_const (local.get $n_oflist) (i32.const 0) (i32.const 0))
            (call $r2_lit_str_to_list (local.get $lit_str))))
      )
    )
    (call $expr_mk_app
      (call $expr_mk_const (call $r2_get_string_mk_name) (i32.const 0) (i32.const 0))
      (call $r2_lit_str_to_list (local.get $lit_str)))
  )

  ;; Store a closed expr -> result entry into the 2-way WHNF cache (0x35000000)
  (func $r2_whnf_cache_put_closed (param $e i32) (param $res i32)
    (local $epoch i32)
    (local $h i32)
    (local $set_idx i32)
    (local $slot0 i32)
    (local $slot1 i32)
    (if (i32.or (i32.eqz (local.get $e)) (i32.eq (local.get $e) (local.get $res)))
      (then (return))
    )
    (if (i32.and (call $r2_expr_flags (local.get $e)) (i32.const 1))
      (then (return))
    )
    (local.set $epoch (call $cache_epoch_for (local.get $e) (local.get $res)))
    (local.set $h (i32.mul (local.get $e) (i32.const 0x9E3779B1)))
    (local.set $set_idx (i32.and (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16))) (i32.const 0xFFFF)))
    (local.set $slot0 (i32.add (i32.const 0x35000000) (i32.shl (local.get $set_idx) (i32.const 5))))
    (local.set $slot1 (i32.add (local.get $slot0) (i32.const 16)))
    (if (i32.eqz (call $cache_epoch_valid (i32.load (i32.add (local.get $slot0) (i32.const 8)))))
      (then
        (i32.store (local.get $slot0) (local.get $e))
        (i32.store (i32.add (local.get $slot0) (i32.const 4)) (local.get $res))
        (i32.store (i32.add (local.get $slot0) (i32.const 8)) (local.get $epoch))
        (i32.store (i32.add (local.get $slot0) (i32.const 12)) (i32.const 0))
      )
      (else
        (i32.store (local.get $slot1) (local.get $e))
        (i32.store (i32.add (local.get $slot1) (i32.const 4)) (local.get $res))
        (i32.store (i32.add (local.get $slot1) (i32.const 8)) (local.get $epoch))
        (i32.store (i32.add (local.get $slot1) (i32.const 12)) (i32.const 0))
      )
    )
  )

  ;; ---------------------------------------------------------------------------
  ;; $red_to_lit_nat(e: i32) -> i32
  ;; Iterative (O(1) Wasm call stack) Nat evaluator using Work Stack A.
  ;; Reduces e with $whnf (stopping at Nat.* ops); if concrete, returns LitNat, else 0.
  ;; ---------------------------------------------------------------------------
  (func $red_to_lit_nat (param $e i32) (result i32)
    (local $sp0 i32)
    (local $old_in i32)
    (local $cur i32)
    (local $tag i32)
    (local $f1 i32)
    (local $f2 i32)
    (local $op i32)
    (local $val i32)
    (local $kind i32)
    (local $payload i32)
    (local $fp i32)
    (local $succ_k i32)

    (local.set $sp0 (global.get $g_sp_a))
    (local.set $old_in (global.get $g_r2_in_red_nat))
    (global.set $g_r2_in_red_nat (i32.const 1))
    (local.set $cur (local.get $e))

    (block $fail
      (loop $eval
        ;; Fast-strip syntactic Nat.succ^k wrappers into ONE frame (zero intermediate LitNat allocs!)
        (local.set $succ_k (i32.const 0))
        (block $strip_done
          (loop $strip
            (br_if $strip_done (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 4)))
            (local.set $f1 (call $r2_expr_a (local.get $cur)))
            (br_if $strip_done (i32.ne (call $r2_expr_tag (local.get $f1)) (i32.const 3)))
            (br_if $strip_done (i32.ne (call $r2_expr_c (local.get $f1)) (i32.const 0)))
            (br_if $strip_done (i32.eqz (call $r2_name_is_nat_succ (call $r2_expr_a (local.get $f1)))))
            (local.set $succ_k (i32.add (local.get $succ_k) (i32.const 1)))
            (local.set $cur (call $r2_expr_b (local.get $cur)))
            (br $strip)
          )
        )
        (if (local.get $succ_k)
          (then
            (if (i32.eqz (call $r2_spa_push (i32.const 1))) (then (br $fail)))
            (if (i32.eqz (call $r2_spa_push (i32.const 1))) (then (br $fail)))
            (if (i32.eqz (call $r2_spa_push (local.get $succ_k))) (then (br $fail)))
          )
        )

        (local.set $cur (call $whnf (local.get $cur)))
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (local.set $val (i32.const 0))

        ;; LitNat (8)
        (if (i32.eq (local.get $tag) (i32.const 8))
          (then (local.set $val (local.get $cur)))
        )

        ;; Const(Nat.zero, [])
        (if (i32.and (i32.eqz (local.get $val)) (i32.eq (local.get $tag) (i32.const 3)))
          (then
            (if (i32.and
                  (i32.eqz (call $r2_expr_c (local.get $cur)))
                  (call $r2_name_is_nat_zero (call $r2_expr_a (local.get $cur))))
              (then (local.set $val (call $expr_mk_lit_nat (i32.const 0) (i32.const 0))))
            )
          )
        )

        ;; App: check unary (Nat.succ / Nat.pred) or binary (Nat.add/sub/mul/div/mod/pow/gcd/land/lor/xor/shift*)
        (if (i32.and (i32.eqz (local.get $val)) (i32.eq (local.get $tag) (i32.const 4)))
          (then
            (local.set $f1 (call $r2_expr_a (local.get $cur)))
            (if (i32.eq (call $r2_expr_tag (local.get $f1)) (i32.const 3))
              (then
                (if (i32.eqz (call $r2_expr_c (local.get $f1)))
                  (then
                    (local.set $op (call $red_match_nat_op (call $r2_expr_a (local.get $f1))))
                    (if (i32.and (i32.ge_u (local.get $op) (i32.const 1)) (i32.le_u (local.get $op) (i32.const 2)))
                      (then
                        (if (i32.eqz (call $r2_spa_push (i32.const 1))) (then (br $fail)))
                        (if (i32.eqz (call $r2_spa_push (local.get $op))) (then (br $fail)))
                        (if (i32.eqz (call $r2_spa_push (i32.const 1))) (then (br $fail)))
                        (local.set $cur (call $r2_expr_b (local.get $cur)))
                        (br $eval)
                      )
                    )
                  )
                )
              )
              (else
                (if (i32.eq (call $r2_expr_tag (local.get $f1)) (i32.const 4))
                  (then
                    (local.set $f2 (call $r2_expr_a (local.get $f1)))
                    (if (i32.eq (call $r2_expr_tag (local.get $f2)) (i32.const 3))
                      (then
                        (if (i32.eqz (call $r2_expr_c (local.get $f2)))
                          (then
                            (local.set $op (call $red_match_nat_op (call $r2_expr_a (local.get $f2))))
                            (if (i32.and
                                  (i32.ge_u (local.get $op) (i32.const 3))
                                  (i32.and (i32.ne (local.get $op) (i32.const 10))
                                           (i32.ne (local.get $op) (i32.const 11))))
                              (then
                                ;; Push (BIN_LEFT=2, op, arg2) and evaluate arg1
                                (if (i32.eqz (call $r2_spa_push (i32.const 2))) (then (br $fail)))
                                (if (i32.eqz (call $r2_spa_push (local.get $op))) (then (br $fail)))
                                (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $cur)))) (then (br $fail)))
                                (local.set $cur (call $r2_expr_b (local.get $f1)))
                                (br $eval)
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
          )
        )

        ;; Not a concrete Nat or Nat.* op
        (br_if $fail (i32.eqz (local.get $val)))

        ;; Unwind pending stack frames with concrete LitNat $val
        (loop $apply
          (if (i32.le_u (global.get $g_sp_a) (local.get $sp0))
            (then
              (call $r2_whnf_cache_put_closed (local.get $e) (local.get $val))
              (global.set $g_r2_in_red_nat (local.get $old_in))
              (return (local.get $val))
            )
          )
          (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 12)))
          (global.set $g_sp_a (local.get $fp))
          (local.set $kind    (i32.load (local.get $fp)))
          (local.set $op      (i32.load (i32.add (local.get $fp) (i32.const 4))))
          (local.set $payload (i32.load (i32.add (local.get $fp) (i32.const 8))))

          ;; UNARY (1): op=1 -> add payload (coalesced Nat.succ^k), op=2 -> nat_pred
          (if (i32.eq (local.get $kind) (i32.const 1))
            (then
              (if (i32.eq (local.get $op) (i32.const 1))
                (then
                  (if (i32.le_u (local.get $payload) (i32.const 1))
                    (then (local.set $val (call $nat_succ (local.get $val))))
                    (else (local.set $val (call $nat_add (local.get $val) (call $expr_mk_lit_nat (local.get $payload) (i32.const 0)))))
                  )
                )
                (else (local.set $val (call $nat_pred (local.get $val))))
              )
              (br_if $fail (i32.eqz (local.get $val)))
              (br $apply)
            )
          )

          ;; BIN_LEFT (2): finished arg1=$val, now push (BIN_RIGHT=3, op, na1=$val) and eval arg2=$payload
          (if (i32.eq (local.get $kind) (i32.const 2))
            (then
              (if (i32.eqz (call $r2_spa_push (i32.const 3))) (then (br $fail)))
              (if (i32.eqz (call $r2_spa_push (local.get $op))) (then (br $fail)))
              (if (i32.eqz (call $r2_spa_push (local.get $val))) (then (br $fail)))
              (local.set $cur (local.get $payload))
              (br $eval)
            )
          )

          ;; BIN_RIGHT (3): na1=$payload, na2=$val
          (if (i32.eq (local.get $op) (i32.const 3))  (then (local.set $val (call $nat_add (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 4))  (then (local.set $val (call $nat_sub (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 5))  (then (local.set $val (call $nat_mul (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 6))  (then (local.set $val (call $nat_div (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 7))  (then (local.set $val (call $nat_mod (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 8))  (then (local.set $val (call $nat_pow (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 9))  (then (local.set $val (call $nat_gcd (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 12)) (then (local.set $val (call $nat_land (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 13)) (then (local.set $val (call $nat_lor (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 14)) (then (local.set $val (call $nat_xor (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 15)) (then (local.set $val (call $nat_shift_left (local.get $payload) (local.get $val)))))
          (if (i32.eq (local.get $op) (i32.const 16)) (then (local.set $val (call $nat_shift_right (local.get $payload) (local.get $val)))))
          (br_if $fail (i32.eqz (local.get $val)))
          (br $apply)
        )
      )
    )

    (global.set $g_sp_a (local.get $sp0))
    (global.set $g_r2_in_red_nat (local.get $old_in))
    (i32.const 0)
  )

  ;; Evaluates binary Nat.* op (nat_op in 3..16) on two Exprs via $red_to_lit_nat.
  ;; Returns resulting LitNat or Bool.true/Bool.false Expr, or 0 if args are not concrete.
  (func $r2_eval_nat_binop (param $nat_op i32) (param $a1 i32) (param $a2 i32) (result i32)
    (local $na1 i32)
    (local $na2 i32)
    (local.set $na1 (call $red_to_lit_nat (local.get $a1)))
    (if (i32.eqz (local.get $na1)) (then (return (i32.const 0))))
    (local.set $na2 (call $red_to_lit_nat (local.get $a2)))
    (if (i32.eqz (local.get $na2)) (then (return (i32.const 0))))
    (if (i32.eq (local.get $nat_op) (i32.const 3))  (then (return (call $nat_add (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 4))  (then (return (call $nat_sub (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 5))  (then (return (call $nat_mul (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 6))  (then (return (call $nat_div (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 7))  (then (return (call $nat_mod (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 8))  (then (return (call $nat_pow (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 9))  (then (return (call $nat_gcd (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 10))
      (then
        (return
          (call $expr_mk_const
            (call $r2_get_bool_name (call $nat_beq (local.get $na1) (local.get $na2)))
            (i32.const 0) (i32.const 0)))
      )
    )
    (if (i32.eq (local.get $nat_op) (i32.const 11))
      (then
        (return
          (call $expr_mk_const
            (call $r2_get_bool_name (call $nat_ble (local.get $na1) (local.get $na2)))
            (i32.const 0) (i32.const 0)))
      )
    )
    (if (i32.eq (local.get $nat_op) (i32.const 12)) (then (return (call $nat_land (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 13)) (then (return (call $nat_lor (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 14)) (then (return (call $nat_xor (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 15)) (then (return (call $nat_shift_left (local.get $na1) (local.get $na2)))))
    (if (i32.eq (local.get $nat_op) (i32.const 16)) (then (return (call $nat_shift_right (local.get $na1) (local.get $na2)))))
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Zero-allocation level ordering with Succ distribution over Max on both sides:
  ;; checks succ^o1(l1) >= succ^o2(l2) directly in Level Arena (0x05000000).
  ;; ---------------------------------------------------------------------------
  (func $r2_level_is_nonzero (param $l i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (if (i32.eqz (local.get $l)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x05000000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (if (i32.eq (local.get $tag) (i32.const 1)) (then (return (i32.const 1))))
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then
        (if (call $r2_level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 4))))
          (then (return (i32.const 1)))
        )
        (return (call $r2_level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 8)))))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then (return (call $r2_level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 8))))))
    )
    (i32.const 0)
  )

  (func $r2_level_is_geq_off (param $l1 i32) (param $o1 i32) (param $l2 i32) (param $o2 i32) (result i32)
    (local $a1 i32)
    (local $a2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $m i32)
    (local $x2 i32)
    (local $y2 i32)
    (local $x1 i32)
    (local $y1 i32)

    ;; Strip Succs from l1 into o1
    (block $s1_done
      (loop $s1
        (br_if $s1_done (i32.eqz (local.get $l1)))
        (local.set $a1 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l1) (i32.const 4))))
        (br_if $s1_done (i32.ne (i32.load (local.get $a1)) (i32.const 1)))
        (local.set $l1 (i32.load (i32.add (local.get $a1) (i32.const 4))))
        (local.set $o1 (i32.add (local.get $o1) (i32.const 1)))
        (br $s1)
      )
    )

    ;; Strip Succs from l2 into o2
    (block $s2_done
      (loop $s2
        (br_if $s2_done (i32.eqz (local.get $l2)))
        (local.set $a2 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l2) (i32.const 4))))
        (br_if $s2_done (i32.ne (i32.load (local.get $a2)) (i32.const 1)))
        (local.set $l2 (i32.load (i32.add (local.get $a2) (i32.const 4))))
        (local.set $o2 (i32.add (local.get $o2) (i32.const 1)))
        (br $s2)
      )
    )

    ;; Same base or l2 == Zero
    (if (i32.or (i32.eq (local.get $l1) (local.get $l2)) (i32.eqz (local.get $l2)))
      (then (return (i32.ge_u (local.get $o1) (local.get $o2))))
    )

    ;; Cancel common Succ offset
    (local.set $m (select (local.get $o1) (local.get $o2) (i32.le_u (local.get $o1) (local.get $o2))))
    (local.set $o1 (i32.sub (local.get $o1) (local.get $m)))
    (local.set $o2 (i32.sub (local.get $o2) (local.get $m)))

    (local.set $a1 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l1) (i32.const 4))))
    (local.set $a2 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l2) (i32.const 4))))
    (local.set $t1 (i32.load (local.get $a1)))
    (local.set $t2 (i32.load (local.get $a2)))

    ;; l2 == Max(x2, y2): succ^o1(l1) >= succ^o2(max(x2, y2)) iff >= both
    (if (i32.eq (local.get $t2) (i32.const 2))
      (then
        (if (i32.eqz
              (call $r2_level_is_geq_off
                (local.get $l1) (local.get $o1)
                (i32.load (i32.add (local.get $a2) (i32.const 4))) (local.get $o2)))
          (then (return (i32.const 0)))
        )
        (return
          (call $r2_level_is_geq_off
            (local.get $l1) (local.get $o1)
            (i32.load (i32.add (local.get $a2) (i32.const 8))) (local.get $o2)))
      )
    )

    ;; l2 == IMax(x2, y2)
    (if (i32.eq (local.get $t2) (i32.const 3))
      (then
        (local.set $x2 (i32.load (i32.add (local.get $a2) (i32.const 4))))
        (local.set $y2 (i32.load (i32.add (local.get $a2) (i32.const 8))))
        (if (i32.eqz (local.get $y2))
          (then (return (i32.ge_u (local.get $o1) (local.get $o2))))
        )
        (if (i32.and (i32.eq (local.get $t1) (i32.const 3)) (i32.ge_u (local.get $o1) (local.get $o2)))
          (then
            (if (i32.and
                  (call $r2_level_is_geq_off
                    (i32.load (i32.add (local.get $a1) (i32.const 4))) (i32.const 0)
                    (local.get $x2) (i32.const 0))
                  (call $r2_level_is_geq_off
                    (i32.load (i32.add (local.get $a1) (i32.const 8))) (i32.const 0)
                    (local.get $y2) (i32.const 0)))
              (then (return (i32.const 1)))
            )
          )
        )
        (if (i32.and
              (call $r2_level_is_geq_off (local.get $l1) (local.get $o1) (local.get $x2) (local.get $o2))
              (call $r2_level_is_geq_off (local.get $l1) (local.get $o1) (local.get $y2) (local.get $o2)))
          (then (return (i32.const 1)))
        )
      )
    )

    ;; l1 == Max(x1, y1): succ^o1(max(x1, y1)) >= succ^o2(l2) if either >=
    (if (i32.eq (local.get $t1) (i32.const 2))
      (then
        (if (call $r2_level_is_geq_off
              (i32.load (i32.add (local.get $a1) (i32.const 4))) (local.get $o1)
              (local.get $l2) (local.get $o2))
          (then (return (i32.const 1)))
        )
        (return
          (call $r2_level_is_geq_off
            (i32.load (i32.add (local.get $a1) (i32.const 8))) (local.get $o1)
            (local.get $l2) (local.get $o2)))
      )
    )

    ;; l1 == IMax(x1, y1)
    (if (i32.eq (local.get $t1) (i32.const 3))
      (then
        (local.set $x1 (i32.load (i32.add (local.get $a1) (i32.const 4))))
        (local.set $y1 (i32.load (i32.add (local.get $a1) (i32.const 8))))
        (if (call $r2_level_is_nonzero (local.get $y1))
          (then
            (if (call $r2_level_is_geq_off (local.get $x1) (local.get $o1) (local.get $l2) (local.get $o2))
              (then (return (i32.const 1)))
            )
          )
        )
        (return (call $r2_level_is_geq_off (local.get $y1) (local.get $o1) (local.get $l2) (local.get $o2)))
      )
    )

    (i32.const 0)
  )

  (func $r2_level_is_equiv (param $l1 i32) (param $l2 i32) (result i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (if (call $level_is_equiv (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (if (i32.eqz (call $r2_level_is_geq_off (local.get $l1) (i32.const 0) (local.get $l2) (i32.const 0)))
      (then (return (i32.const 0)))
    )
    (call $r2_level_is_geq_off (local.get $l2) (i32.const 0) (local.get $l1) (i32.const 0))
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
            (if (i32.eqz (call $r2_level_is_equiv (local.get $l1) (local.get $l2)))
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
  ;; ---------------------------------------------------------------------------
  ;; $whnf_eval(e: i32, allow_delta: i32) -> i32
  ;; Unified iterative WHNF engine with explicit continuation stack on Work Stack A.
  ;; Eliminates Wasm call-stack recursion across Proj, Rec (iota/K/struct-eta),
  ;; Quot.lift/Quot.ind, and inline delta unfolding (zero App-spine rebuilds on delta).
  ;;
  ;; Continuation frame layout on Work Stack A (36 bytes = 9 x i32):
  ;;   +0  : frame_kind (1 = PROJ, 2 = REC_MAJOR, 3 = QUOT_MAJOR)
  ;;   +4  : orig_e
  ;;   +8  : base_sp
  ;;   +12 : sp_rec
  ;;   +16 : cur (head Expr: Proj / Rec Const / Quot Const)
  ;;   +20 : aux0 (0 for PROJ, decl_id for REC_MAJOR, q_pop_bytes for QUOT_MAJOR)
  ;;   +24 : flags (bit0=allow_delta, bit1=reduced, bit2=prev_stopped, bit3=do_cache)
  ;;   +28 : ctx_key
  ;;   +32 : prev_fp (0 if outermost)
  ;; ---------------------------------------------------------------------------
  (func $whnf_eval (param $e i32) (param $allow_delta i32) (result i32)
    (local $top_e i32)
    (local $outer_sp i32)
    (local $fp i32)
    (local $new_fp i32)
    (local $mode i32)
    (local $frame_kind i32)
    (local $orig_e i32)
    (local $base_sp i32)
    (local $cur i32)
    (local $tag i32)
    (local $nargs i32)
    (local $reduced i32)
    (local $res i32)
    (local $tmp i32)
    (local $decl_id i32)
    (local $kind i32)

    ;; WHNF cache & flags locals
    (local $flags i32)
    (local $do_cache i32)
    (local $prev_stopped i32)
    (local $stopped i32)
    (local $ctx_key i32)
    (local $epoch i32)
    (local $h i32)
    (local $set_idx i32)
    (local $slot0 i32)
    (local $slot1 i32)

    ;; Recursor / Proj / Quot locals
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
    (local $nat_op i32)
    (local $na1 i32)
    (local $na2 i32)
    (local $nres i32)
    (local $nat_pred i32)
    (local $i i32)
    (local $num_pmm i32)
    (local $lvls_off i32)
    (local $lvls_len i32)

    ;; K-rule / Structure-eta / Quot / Proj locals
    (local $major_ty i32)
    (local $ctor_decl i32)
    (local $ctor_lp_len i32)
    (local $ctor_lvls_off i32)
    (local $ctor_app i32)
    (local $ctor_ty i32)
    (local $k_ok i32)
    (local $ctor_params i32)
    (local $ind_name i32)
    (local $ind_decl i32)
    (local $q_pop_bytes i32)
    (local $sname i32)
    (local $field_idx i32)
    (local $target_idx i32)

    (local.set $top_e (local.get $e))
    (local.set $outer_sp (global.get $g_sp_a))
    (local.set $fp (i32.const 0))
    (local.set $mode (i32.const 0))

    (loop $dispatch
      (block $frame_return
        ;; =====================================================================
        ;; PHASE A: Entry fast-path & 2-way WHNF cache probe (mode == 0)
        ;; =====================================================================
        (if (i32.eqz (local.get $mode))
          (then
            (if (i32.eqz (local.get $e))
              (then
                (local.set $res (i32.const 0))
                (br $frame_return)
              )
            )
            ;; Fast-path: BVar(0), Sort(2), Lam(5), ForallE(6), LitNat(8), LitStr(9) are already in WHNF
            (if (i32.and (i32.const 0x365) (i32.shl (i32.const 1) (call $r2_expr_tag (local.get $e))))
              (then
                (local.set $res (local.get $e))
                (br $frame_return)
              )
            )

            (local.set $do_cache (i32.const 0))
            (local.set $ctx_key (i32.const 0))
            (local.set $prev_stopped (i32.const 0))

            (if (local.get $allow_delta)
              (then
                ;; Key2 = 0 for closed exprs (valid across all lctx depths), $r2_ctx_get for FVar exprs (or stub exprs)
                (local.set $ctx_key
                  (select
                    (call $r2_ctx_get)
                    (i32.const 0)
                    (i32.and
                      (i32.ne (global.get $g_lctx_sp) (i32.const 0))
                      (i32.or
                        (i32.and (call $r2_expr_flags (local.get $e)) (i32.const 1))
                        (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $e) (i32.const 5)))))))))
                (local.set $h
                  (i32.xor
                    (i32.mul (local.get $e) (i32.const 0x9E3779B1))
                    (i32.mul (local.get $ctx_key) (i32.const 0x85EBCA6B))))
                (local.set $set_idx
                  (i32.and
                    (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16)))
                    (i32.const 0xFFFF)))
                (local.set $slot0 (i32.add (i32.const 0x35000000) (i32.shl (local.get $set_idx) (i32.const 5))))
                (local.set $slot1 (i32.add (local.get $slot0) (i32.const 16)))
                ;; Way 0 probe (short-circuit on key e)
                (if (i32.eq (i32.load (local.get $slot0)) (local.get $e))
                  (then
                    (if (i32.and
                          (i32.eq (i32.load offset=12 (local.get $slot0)) (local.get $ctx_key))
                          (call $cache_epoch_valid (i32.load offset=8 (local.get $slot0))))
                      (then
                        (local.set $res (i32.load offset=4 (local.get $slot0)))
                        (br $frame_return)
                      )
                    )
                  )
                )
                ;; Way 1 probe (short-circuit on key e)
                (if (i32.eq (i32.load (local.get $slot1)) (local.get $e))
                  (then
                    (if (i32.and
                          (i32.eq (i32.load offset=12 (local.get $slot1)) (local.get $ctx_key))
                          (call $cache_epoch_valid (i32.load offset=8 (local.get $slot1))))
                      (then
                        (local.set $res (i32.load offset=4 (local.get $slot1)))
                        (br $frame_return)
                      )
                    )
                  )
                )
                (local.set $prev_stopped (global.get $g_r2_nat_stopped))
                (global.set $g_r2_nat_stopped (i32.const 0))
                (local.set $do_cache (i32.const 1))
              )
            )

            (local.set $orig_e (local.get $e))
            (local.set $base_sp (global.get $g_sp_a))
            (local.set $cur (local.get $e))
            (local.set $reduced (i32.const 0))
          )
        )

        ;; =====================================================================
        ;; PHASE B: Main iterative reduction loop (mode != 2)
        ;; =====================================================================
        (if (i32.ne (local.get $mode) (i32.const 2))
          (then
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
                            (global.set $g_sp_a (local.get $outer_sp))
                            (return (local.get $top_e))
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

                ;; 2. Beta reduction: Lam applied to at least 1 arg (batch multi-Lam for closed args)
                (if (i32.eq (local.get $tag) (i32.const 5)) ;; Lam
                  (then
                    (if (i32.gt_u (local.get $nargs) (i32.const 0))
                      (then
                        ;; Fast-path single beta when nargs == 1, body is not a Lam, or stub Expr (hash == 0)
                        (if (i32.or
                              (i32.or
                                (i32.eq (local.get $nargs) (i32.const 1))
                                (i32.ne (call $r2_expr_tag (call $r2_expr_c (local.get $cur))) (i32.const 5)))
                              (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $cur) (i32.const 5))))))
                          (then
                            (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                            (local.set $tmp (i32.load (global.get $g_sp_a)))
                            (local.set $cur (call $expr_instantiate1 (call $r2_expr_c (local.get $cur)) (local.get $tmp)))
                            (local.set $reduced (i32.const 1))
                            (call $stat_inc (i32.const 0x18))
                            (br $main)
                          )
                        )
                        ;; Multi-Lam batch beta: pop consecutive Lams with closed args onto Work Stack B
                        (local.set $sp_rec (global.get $g_sp_b))
                        (local.set $i (i32.const 0))
                        (block $beta_done
                          (loop $beta_lp
                            (br_if $beta_done (i32.ge_u (local.get $i) (local.get $nargs)))
                            (br_if $beta_done (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 5)))
                            (br_if $beta_done (i32.ge_u (global.get $g_sp_b) (i32.const 0x3BFFFFF0)))
                            (local.set $tmp (i32.load (i32.sub (global.get $g_sp_a) (i32.const 4))))
                            (br_if $beta_done (i32.ne (call $r2_expr_lbr (local.get $tmp)) (i32.const 0)))
                            (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                            (i32.store (global.get $g_sp_b) (local.get $tmp))
                            (global.set $g_sp_b (i32.add (global.get $g_sp_b) (i32.const 4)))
                            (local.set $cur (call $r2_expr_c (local.get $cur)))
                            (local.set $i (i32.add (local.get $i) (i32.const 1)))
                            (br $beta_lp)
                          )
                        )
                        (if (i32.eqz (local.get $i))
                          (then
                            (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                            (local.set $tmp (i32.load (global.get $g_sp_a)))
                            (local.set $cur (call $expr_instantiate1 (call $r2_expr_c (local.get $cur)) (local.get $tmp)))
                          )
                          (else
                            (local.set $cur (call $r2_inst_rev_closed (local.get $cur) (local.get $sp_rec) (local.get $i) (i32.const 0)))
                            (global.set $g_sp_b (local.get $sp_rec))
                          )
                        )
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

                ;; 5. Projection reduction: Proj(sname, field_idx, struct_e) -> push PROJ frame & eval struct_e
                (if (i32.eq (local.get $tag) (i32.const 10)) ;; Proj
                  (then
                    (local.set $new_fp (global.get $g_sp_a))
                    (if (i32.gt_u (i32.add (local.get $new_fp) (i32.const 36)) (i32.const 0x3AFFFFF0))
                      (then
                        (global.set $g_sp_a (local.get $outer_sp))
                        (call $set_error (i32.const 13) (local.get $new_fp) (i32.const 1))
                        (return (local.get $top_e))
                      )
                    )
                    (local.set $flags
                      (i32.or (local.get $allow_delta)
                        (i32.or (i32.shl (local.get $reduced) (i32.const 1))
                          (i32.or (i32.shl (local.get $prev_stopped) (i32.const 2))
                            (i32.or (i32.shl (local.get $do_cache) (i32.const 3))
                                    (i32.shl (global.get $g_r2_in_red_nat) (i32.const 4)))))))
                    (global.set $g_r2_in_red_nat (i32.const 0))
                    (i32.store (local.get $new_fp) (i32.const 1)) ;; PROJ
                    (i32.store offset=4  (local.get $new_fp) (local.get $orig_e))
                    (i32.store offset=8  (local.get $new_fp) (local.get $base_sp))
                    (i32.store offset=12 (local.get $new_fp) (local.get $new_fp)) ;; sp_rec
                    (i32.store offset=16 (local.get $new_fp) (local.get $cur))
                    (i32.store offset=20 (local.get $new_fp) (i32.const 0))
                    (i32.store offset=24 (local.get $new_fp) (local.get $flags))
                    (i32.store offset=28 (local.get $new_fp) (local.get $ctx_key))
                    (i32.store offset=32 (local.get $new_fp) (local.get $fp))
                    (local.set $fp (local.get $new_fp))
                    (global.set $g_sp_a (i32.add (local.get $new_fp) (i32.const 36)))
                    (local.set $e (call $r2_expr_c (local.get $cur))) ;; struct_e
                    (local.set $allow_delta (i32.const 1))
                    (local.set $mode (i32.const 0))
                    (br $dispatch)
                  )
                )

                ;; 6. Const: Nat.* fast-paths, Rec (iota / K-rule / struct-eta), Quot.lift/ind, or inline Delta
                (if (i32.eq (local.get $tag) (i32.const 3)) ;; Const
                  (then
                    ;; 6.0. Kernel Nat.* fast-path reductions (0-level Const)
                    (if (i32.and (i32.gt_u (local.get $nargs) (i32.const 0))
                                 (i32.eqz (call $r2_expr_c (local.get $cur))))
                      (then
                        (local.set $nat_op (call $red_match_nat_op (call $r2_expr_a (local.get $cur))))
                        ;; If already inside iterative $red_to_lit_nat, stop on Nat-returning ops (1..9, 12..16)
                        (if (i32.and (global.get $g_r2_in_red_nat)
                                     (i32.and (i32.ne (local.get $nat_op) (i32.const 0))
                                              (i32.and (i32.ne (local.get $nat_op) (i32.const 10))
                                                       (i32.ne (local.get $nat_op) (i32.const 11)))))
                          (then
                            (global.set $g_r2_nat_stopped (i32.const 1))
                            (local.set $nat_op (i32.const 0))
                          )
                        )
                        (if (local.get $nat_op)
                          (then
                            (local.set $sp_rec (global.get $g_sp_a))
                            (local.set $nres (i32.const 0))
                            ;; Unary ops: 1=Nat.succ, 2=Nat.pred
                            ;; Only collapse O(1) when arg is ALREADY syntactically LitNat (tag 8).
                            ;; Never call $red_to_lit_nat here: Nat.succ is a Ctor (already WHNF),
                            ;; and Nat.pred reduces iteratively via Nat.rec with full WHNF caching.
                            (if (i32.le_u (local.get $nat_op) (i32.const 2))
                              (then
                                (local.set $na1 (i32.load (i32.sub (local.get $sp_rec) (i32.const 4))))
                                (if (i32.and
                                      (i32.eq (call $r2_expr_tag (local.get $na1)) (i32.const 8))
                                      (i32.or (i32.eq (local.get $nat_op) (i32.const 1)) (local.get $allow_delta)))
                                  (then
                                    (if (i32.eq (local.get $nat_op) (i32.const 1))
                                      (then (local.set $nres (call $nat_succ (local.get $na1))))
                                      (else (local.set $nres (call $nat_pred (local.get $na1))))
                                    )
                                    (if (local.get $nres)
                                      (then
                                        (local.set $cur (local.get $nres))
                                        (global.set $g_sp_a (i32.sub (local.get $sp_rec) (i32.const 4)))
                                        (local.set $reduced (i32.const 1))
                                        (call $stat_inc (i32.const 0x18))
                                        (br $main)
                                      )
                                    )
                                  )
                                )
                              )
                              (else
                                ;; Binary ops: 3..16 (require nargs >= 2)
                                ;; When allow_delta == 0, only fire O(1) if both args are ALREADY LitNat (tag 8).
                                ;; When allow_delta != 0, use $r2_eval_nat_binop ($red_to_lit_nat).
                                (if (i32.ge_u (local.get $nargs) (i32.const 2))
                                  (then
                                    (local.set $na1 (i32.load (i32.sub (local.get $sp_rec) (i32.const 4))))
                                    (local.set $na2 (i32.load (i32.sub (local.get $sp_rec) (i32.const 8))))
                                    (if (i32.or
                                          (local.get $allow_delta)
                                          (i32.and
                                            (i32.eq (call $r2_expr_tag (local.get $na1)) (i32.const 8))
                                            (i32.eq (call $r2_expr_tag (local.get $na2)) (i32.const 8))))
                                      (then
                                        (local.set $nres
                                          (call $r2_eval_nat_binop
                                            (local.get $nat_op)
                                            (local.get $na1)
                                            (local.get $na2)))
                                        (if (local.get $nres)
                                          (then
                                            (local.set $cur (local.get $nres))
                                            (global.set $g_sp_a (i32.sub (local.get $sp_rec) (i32.const 8)))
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
                      )
                    )

                    (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
                    (if (i32.eqz (local.get $decl_id))
                      (then
                        (if (local.get $allow_delta)
                          (then (i32.store (i32.const 0x3C) (i32.const 1)))
                        )
                        (br $done)
                      )
                    )
                    (local.set $kind (call $r2_decl_kind (local.get $decl_id)))

                    ;; 6a. Recursor / iota reduction (kind == 8) -> push REC_MAJOR frame & eval major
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
                        (if (i32.gt_u (i32.add (local.get $sp_rec) (i32.const 36)) (i32.const 0x3AFFFFF0))
                          (then
                            (global.set $g_sp_a (local.get $outer_sp))
                            (call $set_error (i32.const 13) (local.get $sp_rec) (i32.const 2))
                            (return (local.get $top_e))
                          )
                        )
                        (local.set $major
                          (i32.load
                            (i32.sub (local.get $sp_rec)
                              (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2)))))
                        (local.set $flags
                          (i32.or (local.get $allow_delta)
                            (i32.or (i32.shl (local.get $reduced) (i32.const 1))
                              (i32.or (i32.shl (local.get $prev_stopped) (i32.const 2))
                                (i32.or (i32.shl (local.get $do_cache) (i32.const 3))
                                        (i32.shl (global.get $g_r2_in_red_nat) (i32.const 4)))))))
                        (global.set $g_r2_in_red_nat (i32.const 0))
                        (i32.store (local.get $sp_rec) (i32.const 2)) ;; REC_MAJOR
                        (i32.store offset=4  (local.get $sp_rec) (local.get $orig_e))
                        (i32.store offset=8  (local.get $sp_rec) (local.get $base_sp))
                        (i32.store offset=12 (local.get $sp_rec) (local.get $sp_rec))
                        (i32.store offset=16 (local.get $sp_rec) (local.get $cur))
                        (i32.store offset=20 (local.get $sp_rec) (local.get $decl_id))
                        (i32.store offset=24 (local.get $sp_rec) (local.get $flags))
                        (i32.store offset=28 (local.get $sp_rec) (local.get $ctx_key))
                        (i32.store offset=32 (local.get $sp_rec) (local.get $fp))
                        (local.set $fp (local.get $sp_rec))
                        (global.set $g_sp_a (i32.add (local.get $sp_rec) (i32.const 36)))
                        (local.set $e (local.get $major))
                        (local.set $allow_delta (i32.const 1))
                        (local.set $mode (i32.const 0))
                        (br $dispatch)
                      )
                    )

                    ;; 6b. Quotient reduction -> push QUOT_MAJOR frame & eval major
                    (if (i32.eq (local.get $kind) (i32.const 5)) ;; Quot
                      (then
                        (local.set $q_pop_bytes (i32.const 0))
                        (if (i32.and
                              (i32.ge_u (local.get $nargs) (i32.const 6))
                              (call $r2_name_is_quot_lift (call $r2_expr_a (local.get $cur))))
                          (then (local.set $q_pop_bytes (i32.const 24)))
                          (else
                            (if (i32.and
                                  (i32.ge_u (local.get $nargs) (i32.const 5))
                                  (call $r2_name_is_quot_ind (call $r2_expr_a (local.get $cur))))
                              (then (local.set $q_pop_bytes (i32.const 20)))
                            )
                          )
                        )
                        (if (local.get $q_pop_bytes)
                          (then
                            (local.set $sp_rec (global.get $g_sp_a))
                            (if (i32.gt_u (i32.add (local.get $sp_rec) (i32.const 36)) (i32.const 0x3AFFFFF0))
                              (then
                                (global.set $g_sp_a (local.get $outer_sp))
                                (call $set_error (i32.const 13) (local.get $sp_rec) (i32.const 3))
                                (return (local.get $top_e))
                              )
                            )
                            (local.set $major (i32.load (i32.sub (local.get $sp_rec) (local.get $q_pop_bytes))))
                            (local.set $flags
                              (i32.or (local.get $allow_delta)
                                (i32.or (i32.shl (local.get $reduced) (i32.const 1))
                                  (i32.or (i32.shl (local.get $prev_stopped) (i32.const 2))
                                    (i32.or (i32.shl (local.get $do_cache) (i32.const 3))
                                            (i32.shl (global.get $g_r2_in_red_nat) (i32.const 4)))))))
                            (global.set $g_r2_in_red_nat (i32.const 0))
                            (i32.store (local.get $sp_rec) (i32.const 3)) ;; QUOT_MAJOR
                            (i32.store offset=4  (local.get $sp_rec) (local.get $orig_e))
                            (i32.store offset=8  (local.get $sp_rec) (local.get $base_sp))
                            (i32.store offset=12 (local.get $sp_rec) (local.get $sp_rec))
                            (i32.store offset=16 (local.get $sp_rec) (local.get $cur))
                            (i32.store offset=20 (local.get $sp_rec) (local.get $q_pop_bytes))
                            (i32.store offset=24 (local.get $sp_rec) (local.get $flags))
                            (i32.store offset=28 (local.get $sp_rec) (local.get $ctx_key))
                            (i32.store offset=32 (local.get $sp_rec) (local.get $fp))
                            (local.set $fp (local.get $sp_rec))
                            (global.set $g_sp_a (i32.add (local.get $sp_rec) (i32.const 36)))
                            (local.set $e (local.get $major))
                            (local.set $allow_delta (i32.const 1))
                            (local.set $mode (i32.const 0))
                            (br $dispatch)
                          )
                        )
                      )
                    )

                    ;; 6c. Inline Delta unfolding (allow_delta != 0, kind == 2 Def, hints != 0)
                    (if (i32.and (local.get $allow_delta)
                          (i32.and (i32.eq (local.get $kind) (i32.const 2))
                                   (i32.ne (call $r2_decl_hints (local.get $decl_id)) (i32.const 0))))
                      (then
                        ;; Inside iterative $red_to_lit_nat, do not delta-unfold Nat-returning ops
                        (if (i32.and (global.get $g_r2_in_red_nat) (i32.eqz (call $r2_expr_c (local.get $cur))))
                          (then
                            (local.set $nat_op (call $red_match_nat_op (call $r2_expr_a (local.get $cur))))
                            (if (i32.and (i32.ne (local.get $nat_op) (i32.const 0))
                                         (i32.and (i32.ne (local.get $nat_op) (i32.const 10))
                                                  (i32.ne (local.get $nat_op) (i32.const 11))))
                              (then
                                (global.set $g_r2_nat_stopped (i32.const 1))
                                (br $done)
                              )
                            )
                          )
                        )
                        ;; Substitute levels into Def body and continue directly in $main (keeping App spine on stack!)
                        (local.set $cur
                          (call $r2_subst_levels
                            (call $r2_decl_value (local.get $decl_id))
                            (call $r2_decl_lparams_off (local.get $decl_id))
                            (call $r2_expr_b (local.get $cur))
                            (call $r2_expr_c (local.get $cur))))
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
          )
        )

        ;; =====================================================================
        ;; Finish current expression -> $res + optional 2-way WHNF cache store
        ;; =====================================================================
        (if (i32.eqz (local.get $reduced))
          (then
            (global.set $g_sp_a (local.get $base_sp))
            (local.set $res (local.get $orig_e))
          )
          (else
            (block $reb_done
              (loop $reb
                (br_if $reb_done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
                (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                (local.set $cur (call $expr_mk_app (local.get $cur) (i32.load (global.get $g_sp_a))))
                (br $reb)
              )
            )
            (local.set $res (local.get $cur))
          )
        )

        (if (local.get $do_cache)
          (then
            (local.set $stopped (global.get $g_r2_nat_stopped))
            (global.set $g_r2_nat_stopped (i32.or (local.get $prev_stopped) (local.get $stopped)))
            (if (i32.and
                  (i32.eqz (local.get $stopped))
                  (i32.or (i32.eqz (local.get $ctx_key)) (i32.eq (call $r2_ctx_get) (local.get $ctx_key))))
              (then
                (local.set $epoch (call $cache_epoch_for (local.get $orig_e) (local.get $res)))
                (local.set $h
                  (i32.xor
                    (i32.mul (local.get $orig_e) (i32.const 0x9E3779B1))
                    (i32.mul (local.get $ctx_key) (i32.const 0x85EBCA6B))))
                (local.set $set_idx
                  (i32.and
                    (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16)))
                    (i32.const 0xFFFF)))
                (local.set $slot0 (i32.add (i32.const 0x35000000) (i32.shl (local.get $set_idx) (i32.const 5))))
                (local.set $slot1 (i32.add (local.get $slot0) (i32.const 16)))
                (if (i32.eqz (call $cache_epoch_valid (i32.load (i32.add (local.get $slot0) (i32.const 8)))))
                  (then
                    (i32.store (local.get $slot0) (local.get $orig_e))
                    (i32.store (i32.add (local.get $slot0) (i32.const 4)) (local.get $res))
                    (i32.store (i32.add (local.get $slot0) (i32.const 8)) (local.get $epoch))
                    (i32.store (i32.add (local.get $slot0) (i32.const 12)) (local.get $ctx_key))
                  )
                  (else
                    (if (i32.eqz (call $cache_epoch_valid (i32.load (i32.add (local.get $slot1) (i32.const 8)))))
                      (then
                        (i32.store (local.get $slot1) (local.get $orig_e))
                        (i32.store (i32.add (local.get $slot1) (i32.const 4)) (local.get $res))
                        (i32.store (i32.add (local.get $slot1) (i32.const 8)) (local.get $epoch))
                        (i32.store (i32.add (local.get $slot1) (i32.const 12)) (local.get $ctx_key))
                      )
                      (else
                        (i32.store (local.get $slot1) (i32.load (local.get $slot0)))
                        (i32.store (i32.add (local.get $slot1) (i32.const 4)) (i32.load (i32.add (local.get $slot0) (i32.const 4))))
                        (i32.store (i32.add (local.get $slot1) (i32.const 8)) (i32.load (i32.add (local.get $slot0) (i32.const 8))))
                        (i32.store (i32.add (local.get $slot1) (i32.const 12)) (i32.load (i32.add (local.get $slot0) (i32.const 12))))
                        (i32.store (local.get $slot0) (local.get $orig_e))
                        (i32.store (i32.add (local.get $slot0) (i32.const 4)) (local.get $res))
                        (i32.store (i32.add (local.get $slot0) (i32.const 8)) (local.get $epoch))
                        (i32.store (i32.add (local.get $slot0) (i32.const 12)) (local.get $ctx_key))
                      )
                    )
                  )
                )
              )
            )
          )
        )
      ) ;; end $frame_return

      ;; =======================================================================
      ;; PHASE C: Pop parent continuation frame (or return $res if fp == 0)
      ;; =======================================================================
      (if (i32.eqz (local.get $fp))
        (then (return (local.get $res)))
      )

      (local.set $frame_kind   (i32.load (local.get $fp)))
      (local.set $orig_e       (i32.load offset=4  (local.get $fp)))
      (local.set $base_sp      (i32.load offset=8  (local.get $fp)))
      (local.set $sp_rec       (i32.load offset=12 (local.get $fp)))
      (local.set $cur          (i32.load offset=16 (local.get $fp)))
      (local.set $decl_id      (i32.load offset=20 (local.get $fp))) ;; aux0: decl_id or q_pop_bytes
      (local.set $flags        (i32.load offset=24 (local.get $fp)))
      (local.set $ctx_key      (i32.load offset=28 (local.get $fp)))
      (local.set $fp           (i32.load offset=32 (local.get $fp)))
      (local.set $allow_delta  (i32.and (local.get $flags) (i32.const 1)))
      (local.set $reduced      (i32.and (i32.shr_u (local.get $flags) (i32.const 1)) (i32.const 1)))
      (local.set $prev_stopped (i32.and (i32.shr_u (local.get $flags) (i32.const 2)) (i32.const 1)))
      (local.set $do_cache     (i32.and (i32.shr_u (local.get $flags) (i32.const 3)) (i32.const 1)))
      (global.set $g_r2_in_red_nat (i32.and (i32.shr_u (local.get $flags) (i32.const 4)) (i32.const 1)))
      (global.set $g_sp_a (local.get $sp_rec))
      (local.set $nargs (i32.shr_u (i32.sub (local.get $sp_rec) (local.get $base_sp)) (i32.const 2)))

      ;; -----------------------------------------------------------------------
      ;; Continuation 1: PROJ ($res = whnf(struct_e))
      ;; -----------------------------------------------------------------------
      (if (i32.eq (local.get $frame_kind) (i32.const 1))
        (then
          (local.set $sname     (call $r2_expr_a (local.get $cur)))
          (local.set $field_idx (call $r2_expr_b (local.get $cur)))
          (local.set $major_whnf (local.get $res))

          ;; String literal projection
          (if (i32.eq (call $r2_expr_tag (local.get $major_whnf)) (i32.const 9)) ;; LitStr
            (then
              (if (call $env_find (call $r2_get_string_oflist_name))
                (then (local.set $major_whnf (call $whnf (call $r2_lit_str_to_expr (local.get $major_whnf)))))
                (else
                  (if (i32.and (i32.eqz (local.get $field_idx)) (call $r2_name_is_string (local.get $sname)))
                    (then
                      (local.set $cur (call $r2_lit_str_to_list (local.get $major_whnf)))
                      (local.set $reduced (i32.const 1))
                      (call $stat_inc (i32.const 0x18))
                      (local.set $mode (i32.const 1))
                      (br $dispatch)
                    )
                  )
                )
              )
            )
          )

          ;; Unwind major_whnf App/MData spine above sp_rec
          (local.set $m_cur (local.get $major_whnf))
          (block $pu_done
            (loop $pu
              (local.set $m_tag (call $r2_expr_tag (local.get $m_cur)))
              (if (i32.eq (local.get $m_tag) (i32.const 11)) ;; MData
                (then
                  (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                  (br $pu)
                )
              )
              (if (i32.eq (local.get $m_tag) (i32.const 4)) ;; App
                (then
                  (if (i32.eqz (call $r2_spa_push (call $r2_expr_b (local.get $m_cur))))
                    (then
                      (global.set $g_sp_a (local.get $outer_sp))
                      (return (local.get $top_e))
                    )
                  )
                  (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                  (br $pu)
                )
              )
              (br $pu_done)
            )
          )
          (local.set $tmp (i32.const 0))
          (if (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3)) ;; Const
            (then
              (local.set $ctor_decl (call $env_find (call $r2_expr_a (local.get $m_cur))))
              (if (local.get $ctor_decl)
                (then
                  (if (i32.eq (call $r2_decl_kind (local.get $ctor_decl)) (i32.const 7)) ;; Ctor
                    (then
                      (if (i32.eq (call $r2_decl_value (local.get $ctor_decl)) (local.get $sname))
                        (then
                          (local.set $num_params (call $r2_decl_extra1 (local.get $ctor_decl)))
                          (local.set $target_idx (i32.add (local.get $num_params) (local.get $field_idx)))
                          (local.set $m_nargs (i32.shr_u (i32.sub (global.get $g_sp_a) (local.get $sp_rec)) (i32.const 2)))
                          (if (i32.lt_u (local.get $target_idx) (local.get $m_nargs))
                            (then
                              (local.set $tmp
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
          (global.set $g_sp_a (local.get $sp_rec))
          (if (local.get $tmp)
            (then
              (local.set $cur (local.get $tmp))
              (local.set $reduced (i32.const 1))
              (call $stat_inc (i32.const 0x18))
              (local.set $mode (i32.const 1))
              (br $dispatch)
            )
          )
          (local.set $mode (i32.const 2))
          (br $dispatch)
        )
      )

      ;; -----------------------------------------------------------------------
      ;; Continuation 2: REC_MAJOR ($res = major_whnf)
      ;; -----------------------------------------------------------------------
      (if (i32.eq (local.get $frame_kind) (i32.const 2))
        (then
          (local.set $major_whnf  (local.get $res))
          (local.set $num_params  (call $r2_decl_hints  (local.get $decl_id)))
          (local.set $num_indices (call $r2_decl_extra1 (local.get $decl_id)))
          (local.set $num_motives (call $r2_decl_extra2 (local.get $decl_id)))
          (local.set $num_minors  (call $r2_decl_extra3 (local.get $decl_id)))
          (local.set $num_pmm
            (i32.add (i32.add (local.get $num_params) (local.get $num_motives)) (local.get $num_minors)))
          (local.set $major_idx (i32.add (local.get $num_pmm) (local.get $num_indices)))
          (local.set $rules_off (call $r2_decl_extra4 (local.get $decl_id)))
          (local.set $num_rules (call $r2_decl_extra5 (local.get $decl_id)))
          (local.set $lvls_off  (call $r2_expr_b (local.get $cur)))
          (local.set $lvls_len  (call $r2_expr_c (local.get $cur)))

          (local.set $matched (i32.const 0))
          (local.set $is_nat_lit (i32.const 0))
          (local.set $nat_pred (i32.const 0))

          ;; Check if major_whnf is LitNat (tag == 8) — supports arbitrary-precision bignums
          (if (i32.eq (call $r2_expr_tag (local.get $major_whnf)) (i32.const 8))
            (then
              (local.set $is_nat_lit (i32.const 1))
              (if (call $nat_is_zero (local.get $major_whnf))
                (then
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
                  ;; Optional VM fast-path for closed Nat.rec on 16 < LitNat <= 65536 (slot 1 of $t_r2_hooks)
                  (if (i32.and
                        (i32.and
                          (i32.and (i32.eqz (local.get $num_params)) (i32.eq (local.get $num_motives) (i32.const 1)))
                          (i32.and (i32.eq (local.get $num_minors) (i32.const 2))
                                   (i32.and (i32.eqz (local.get $num_indices)) (i32.eq (local.get $num_rules) (i32.const 2)))))
                        (i32.and
                          (i32.and (i32.eqz (call $r2_expr_c (local.get $major_whnf)))
                                   (i32.eqz (call $r2_expr_b (local.get $major_whnf))))
                          (i32.and (i32.gt_u (call $r2_expr_a (local.get $major_whnf)) (i32.const 16))
                                   (i32.le_u (call $r2_expr_a (local.get $major_whnf)) (i32.const 16384)))))
                    (then
                      ;; Verify motive is Lam(_, Const) (simple data motive, not Prop proof),
                      ;; motive/zero/succ args are closed (flags & 1 == 0, lbr == 0),
                      ;; and not the exact same triple that already failed VM evaluation
                      (local.set $na1 (i32.load (i32.sub (local.get $sp_rec) (i32.const 4))))  ;; motive
                      (local.set $na2 (i32.load (i32.sub (local.get $sp_rec) (i32.const 8))))  ;; zero
                      (local.set $nres (i32.load (i32.sub (local.get $sp_rec) (i32.const 12)))) ;; succ
                      (if (i32.and
                            (i32.and
                              (i32.eq (call $r2_expr_tag (local.get $na1)) (i32.const 5))
                              (i32.eq (call $r2_expr_tag (call $r2_expr_c (local.get $na1))) (i32.const 3)))
                            (i32.and
                              (i32.eqz
                                (i32.and
                                  (i32.eq (local.get $na1) (global.get $g_r2_vm_fail_m))
                                  (i32.and
                                    (i32.eq (local.get $na2) (global.get $g_r2_vm_fail_z))
                                    (i32.eq (local.get $nres) (global.get $g_r2_vm_fail_s)))))
                              (i32.and
                                (i32.eqz
                                  (i32.and
                                    (i32.or (call $r2_expr_flags (local.get $na1))
                                            (i32.or (call $r2_expr_flags (local.get $na2)) (call $r2_expr_flags (local.get $nres))))
                                    (i32.const 1)))
                                (i32.eqz
                                  (i32.or (call $r2_expr_lbr (local.get $na1))
                                          (i32.or (call $r2_expr_lbr (local.get $na2)) (call $r2_expr_lbr (local.get $nres))))))))
                        (then
                          (local.set $tmp
                            (call $expr_mk_app
                              (call $expr_mk_app
                                (call $expr_mk_app
                                  (call $expr_mk_app (local.get $cur) (local.get $na1))
                                  (local.get $na2))
                                (local.get $nres))
                              (local.get $major_whnf)))
                          (local.set $tmp
                            (call_indirect $t_r2_hooks (type $ty_r2_hook_vm) (local.get $tmp) (i32.const 1)))
                          (if (local.get $tmp)
                            (then
                              (global.set $g_sp_a (i32.sub (local.get $sp_rec) (i32.const 16)))
                              (local.set $cur (local.get $tmp))
                              (local.set $reduced (i32.const 1))
                              (call $stat_inc (i32.const 0x18))
                              (local.set $mode (i32.const 1))
                              (br $dispatch)
                            )
                            (else
                              (global.set $g_r2_vm_fail_m (local.get $na1))
                              (global.set $g_r2_vm_fail_z (local.get $na2))
                              (global.set $g_r2_vm_fail_s (local.get $nres))
                            )
                          )
                        )
                      )
                    )
                  )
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
                          (local.set $nat_pred  (call $nat_pred (local.get $major_whnf)))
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
              ;; If major_whnf is LitStr (tag == 9), expand to String.ofList / String.mk and WHNF
              (if (i32.eq (call $r2_expr_tag (local.get $major_whnf)) (i32.const 9))
                (then
                  (local.set $major_whnf (call $whnf (call $r2_lit_str_to_expr (local.get $major_whnf))))
                )
              )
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
                          (global.set $g_sp_a (local.get $outer_sp))
                          (return (local.get $top_e))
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
                          (if (i32.ge_u (local.get $m_nargs) (local.get $r_nfields))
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

          ;; If matched a recursor rule, push [fields..., pmm...] directly onto Work Stack A
          ;; (zero expr_mk_app allocations!) and resume $main!
          (if (local.get $matched)
            (then
              (local.set $cur
                (call $r2_subst_levels
                  (local.get $r_rhs)
                  (call $r2_decl_lparams_off (local.get $decl_id))
                  (local.get $lvls_off)
                  (local.get $lvls_len)))
              ;; nf = number of constructor fields to push (stored in $i)
              (if (local.get $is_nat_lit)
                (then
                  (local.set $i (select (i32.const 1) (i32.const 0) (i32.ne (local.get $nat_pred) (i32.const 0))))
                  (local.set $tmp (local.get $sp_rec)) ;; tmp_base above pmm
                )
                (else
                  (local.set $i (local.get $r_nfields))
                  (local.set $tmp (local.get $sp_major_end)) ;; tmp_base above both pmm and fields
                )
              )
              (local.set $ctor_params (i32.shl (i32.add (local.get $i) (local.get $num_pmm)) (i32.const 2))) ;; total bytes
              (if (i32.gt_u (i32.add (local.get $tmp) (local.get $ctor_params)) (i32.const 0x3AFFFFF0))
                (then
                  (global.set $g_sp_a (local.get $outer_sp))
                  (call $set_error (i32.const 13) (local.get $tmp) (i32.const 4))
                  (return (local.get $top_e))
                )
              )
              ;; 1. Copy fields [f_{nf-1}..f_0] to tmp_base
              (if (local.get $i)
                (then
                  (if (local.get $is_nat_lit)
                    (then (i32.store (local.get $tmp) (local.get $nat_pred)))
                    (else (memory.copy (local.get $tmp) (local.get $sp_rec) (i32.shl (local.get $i) (i32.const 2))))
                  )
                )
              )
              ;; 2. Copy pmm [pmm_{num_pmm-1}..pmm_0] to tmp_base + 4*nf
              (if (local.get $num_pmm)
                (then
                  (memory.copy
                    (i32.add (local.get $tmp) (i32.shl (local.get $i) (i32.const 2)))
                    (i32.sub (local.get $sp_rec) (i32.shl (local.get $num_pmm) (i32.const 2)))
                    (i32.shl (local.get $num_pmm) (i32.const 2)))
                )
              )
              ;; 3. Move [fields..., pmm...] down to dst_base = sp_rec - 4*(major_idx + 1)
              (local.set $r_addr
                (i32.sub (local.get $sp_rec)
                  (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2))))
              (if (local.get $ctor_params)
                (then (memory.copy (local.get $r_addr) (local.get $tmp) (local.get $ctor_params)))
              )
              (global.set $g_sp_a (i32.add (local.get $r_addr) (local.get $ctor_params)))
              (local.set $reduced (i32.const 1))
              (call $stat_inc (i32.const 0x18))
              (local.set $mode (i32.const 1))
              (br $dispatch)
            )
          )

          ;; Restore stack after unsuccessful major unwind
          (global.set $g_sp_a (local.get $sp_rec))

          ;; K-like reduction: Rec.k_rule != 0, 1 rule with 0 fields, 1 minor, major_ty : Prop
          (if (i32.and
                (i32.ne (call $r2_decl_extra6 (local.get $decl_id)) (i32.const 0))
                (i32.and
                  (i32.eq (local.get $num_rules) (i32.const 1))
                  (i32.eq (local.get $num_minors) (i32.const 1))))
            (then
              (local.set $r_ctor    (i32.load (local.get $rules_off)))
              (local.set $r_nfields (i32.load (i32.add (local.get $rules_off) (i32.const 4))))
              (if (i32.eqz (local.get $r_nfields))
                (then
                  (local.set $major
                    (i32.load
                      (i32.sub (local.get $sp_rec)
                        (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2)))))
                  (local.set $major_ty (call $infer_type_only (local.get $major)))
                  (if (local.get $major_ty)
                    (then
                      (if (call $is_prop (local.get $major_ty))
                        (then
                          (local.set $ind_name (call $r2_decl_value (local.get $decl_id)))
                          (local.set $m_cur (call $whnf (local.get $major_ty)))
                          (block $kty_done
                            (loop $kty_lp
                              (local.set $m_tag (call $r2_expr_tag (local.get $m_cur)))
                              (if (i32.or (i32.eq (local.get $m_tag) (i32.const 4))
                                          (i32.eq (local.get $m_tag) (i32.const 11)))
                                (then
                                  (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                                  (br $kty_lp)
                                )
                              )
                              (br $kty_done)
                            )
                          )
                          (local.set $k_ok
                            (i32.and
                              (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3))
                              (i32.eq (call $r2_expr_a (local.get $m_cur)) (local.get $ind_name))))
                          (if (i32.and (local.get $k_ok) (i32.gt_u (local.get $num_indices) (i32.const 0)))
                            (then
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
                                      (local.set $ctor_ty (call $infer_type_only (local.get $ctor_app)))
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
                              (local.set $cur
                                (i32.load
                                  (i32.sub (local.get $sp_rec)
                                    (i32.shl (i32.add (i32.add (local.get $num_params) (local.get $num_motives)) (i32.const 1)) (i32.const 2)))))
                              (global.set $g_sp_a
                                (i32.sub (local.get $sp_rec)
                                  (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2))))
                              (local.set $reduced (i32.const 1))
                              (call $stat_inc (i32.const 0x18))
                              (local.set $mode (i32.const 1))
                              (br $dispatch)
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

          ;; Structure Eta inside Recursor (iota_try_eta_struct)
          ;; Note: num_minors may be > 1 for mutual/nested recursors (e.g. Prod inside nested inductive),
          ;; so only check num_rules == 1 and num_indices == 0 (plus ind_decl structure checks below).
          (if (i32.and
                (i32.eq (local.get $num_rules) (i32.const 1))
                (i32.eqz (local.get $num_indices)))
            (then
              (local.set $ind_name (call $r2_decl_value (local.get $decl_id)))
              (local.set $ind_decl (call $env_find (local.get $ind_name)))
              (if (i32.and
                    (i32.ne (local.get $ind_decl) (i32.const 0))
                    (i32.and
                      (i32.eq (call $r2_decl_kind (local.get $ind_decl)) (i32.const 6)) ;; Induct
                      (i32.and
                        (i32.eqz (call $r2_decl_extra1 (local.get $ind_decl))) ;; num_indices == 0
                        (i32.and
                          (i32.eq (call $r2_decl_extra2 (local.get $ind_decl)) (i32.const 1)) ;; num_ctors == 1
                          (i32.eqz (i32.and (call $r2_decl_extra4 (local.get $ind_decl)) (i32.const 1))))))) ;; non-recursive
                (then
                  (local.set $major_ty (call $infer_type_only (local.get $major_whnf)))
                  (if (local.get $major_ty)
                    (then
                      (if (i32.eqz (call $is_prop (local.get $major_ty)))
                        (then
                          (local.set $m_cur (call $whnf (local.get $major_ty)))
                          (block $sty_done
                            (loop $sty_lp
                              (local.set $m_tag (call $r2_expr_tag (local.get $m_cur)))
                              (if (i32.or (i32.eq (local.get $m_tag) (i32.const 4))
                                          (i32.eq (local.get $m_tag) (i32.const 11)))
                                (then
                                  (local.set $m_cur (call $r2_expr_a (local.get $m_cur)))
                                  (br $sty_lp)
                                )
                              )
                              (br $sty_done)
                            )
                          )
                          (if (i32.and
                                (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3))
                                (i32.eq (call $r2_expr_a (local.get $m_cur)) (local.get $ind_name)))
                            (then
                              (local.set $r_nfields (i32.load (i32.add (local.get $rules_off) (i32.const 4))))
                              (local.set $r_rhs     (i32.load (i32.add (local.get $rules_off) (i32.const 8))))
                              (local.set $cur
                                (call $r2_subst_levels
                                  (local.get $r_rhs)
                                  (call $r2_decl_lparams_off (local.get $decl_id))
                                  (local.get $lvls_off)
                                  (local.get $lvls_len)))
                              (local.set $i (i32.const 0))
                              (block $se_pmm_done
                                (loop $se_pmm
                                  (br_if $se_pmm_done (i32.ge_u (local.get $i) (local.get $num_pmm)))
                                  (local.set $tmp
                                    (i32.load
                                      (i32.sub (local.get $sp_rec)
                                        (i32.shl (i32.add (local.get $i) (i32.const 1)) (i32.const 2)))))
                                  (local.set $cur (call $expr_mk_app (local.get $cur) (local.get $tmp)))
                                  (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                  (br $se_pmm)
                                )
                              )
                              (local.set $i (i32.const 0))
                              (block $se_cf_done
                                (loop $se_cf
                                  (br_if $se_cf_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                                  (local.set $tmp (call $expr_mk_proj (local.get $ind_name) (local.get $i) (local.get $major_whnf)))
                                  (local.set $cur (call $expr_mk_app (local.get $cur) (local.get $tmp)))
                                  (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                  (br $se_cf)
                                )
                              )
                              (global.set $g_sp_a
                                (i32.sub (local.get $sp_rec)
                                  (i32.shl (i32.add (local.get $major_idx) (i32.const 1)) (i32.const 2))))
                              (local.set $reduced (i32.const 1))
                              (call $stat_inc (i32.const 0x18))
                              (local.set $mode (i32.const 1))
                              (br $dispatch)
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

          (local.set $mode (i32.const 2))
          (br $dispatch)
        )
      )

      ;; -----------------------------------------------------------------------
      ;; Continuation 3: QUOT_MAJOR ($res = major_whnf, $decl_id = q_pop_bytes)
      ;; -----------------------------------------------------------------------
      (local.set $q_pop_bytes (local.get $decl_id))
      (local.set $m_cur (local.get $res))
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
                  (global.set $g_sp_a (local.get $outer_sp))
                  (return (local.get $top_e))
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
            (i32.eq (call $r2_expr_tag (local.get $m_cur)) (i32.const 3)))
        (then
          (if (call $r2_name_is_quot_mk (call $r2_expr_a (local.get $m_cur)))
            (then
              (local.set $cur
                (call $expr_mk_app
                  (i32.load (i32.sub (local.get $sp_rec) (i32.const 16)))
                  (i32.load (i32.sub (local.get $sp_major_end) (i32.const 12)))))
              (global.set $g_sp_a (i32.sub (local.get $sp_rec) (local.get $q_pop_bytes)))
              (local.set $reduced (i32.const 1))
              (call $stat_inc (i32.const 0x18))
              (local.set $mode (i32.const 1))
              (br $dispatch)
            )
          )
        )
      )
      (global.set $g_sp_a (local.get $sp_rec))
      (local.set $mode (i32.const 2))
      (br $dispatch)
    ) ;; end $dispatch

    (local.get $res)
  )

  ;; ---------------------------------------------------------------------------
  ;; $whnf_core(e: i32) -> i32
  ;; Iterative WHNF without delta unfolding
  ;; ---------------------------------------------------------------------------
  (func $whnf_core (param $e i32) (result i32)
    (call $whnf_eval (local.get $e) (i32.const 0))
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
      (then
        (i32.store (i32.const 0x3C) (i32.const 1))
        (return (i32.const 0))
      )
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
    (local $nat_op i32)
    (local $sp_top i32)
    (local $nargs i32)
    (local $nres i32)
    (local $sp_b0 i32)
    (local $k i32)

    ;; Fast check: walk to head WITHOUT pushing args onto stack first
    (local.set $cur (local.get $e))
    (block $hd_done
      (loop $hd
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (if (i32.or (i32.eq (local.get $tag) (i32.const 4))
                    (i32.eq (local.get $tag) (i32.const 11)))
          (then
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $hd)
          )
        )
        (br $hd_done)
      )
    )
    (if (i32.ne (local.get $tag) (i32.const 3))
      (then (return (i32.const 0)))
    )
    (local.set $nat_op (i32.const 0))
    (if (i32.eqz (call $r2_expr_c (local.get $cur)))
      (then
        (local.set $nat_op (call $red_match_nat_op (call $r2_expr_a (local.get $cur))))
        ;; Inside iterative $red_to_lit_nat, do not delta-unfold Nat-returning ops (let $red_to_lit_nat handle them)
        (if (i32.and (global.get $g_r2_in_red_nat)
                     (i32.and (i32.ne (local.get $nat_op) (i32.const 0))
                              (i32.and (i32.ne (local.get $nat_op) (i32.const 10))
                                       (i32.ne (local.get $nat_op) (i32.const 11)))))
          (then
            (global.set $g_r2_nat_stopped (i32.const 1))
            (return (i32.const 0))
          )
        )
      )
    )
    (local.set $decl_id (call $env_find (call $r2_expr_a (local.get $cur))))
    (if (i32.eqz (local.get $decl_id))
      (then
        (i32.store (i32.const 0x3C) (i32.const 1))
        (return (i32.const 0))
      )
    )
    (if (i32.or
          (i32.ne (call $r2_decl_kind (local.get $decl_id)) (i32.const 2))
          (i32.eqz (call $r2_decl_hints (local.get $decl_id))))
      (then (return (i32.const 0)))
    )

    ;; Head IS a reducible Def
    (if (i32.eq (local.get $cur) (local.get $e))
      (then
        (local.set $val
          (call $r2_subst_levels
            (call $r2_decl_value (local.get $decl_id))
            (call $r2_decl_lparams_off (local.get $decl_id))
            (call $r2_expr_b (local.get $cur))
            (call $r2_expr_c (local.get $cur))))
        (call $stat_inc (i32.const 0x18))
        (return (local.get $val))
      )
    )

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

    ;; Try kernel Nat.* fast-path on lazy delta unfold before unfolding the Def body
    (local.set $sp_top (global.get $g_sp_a))
    (local.set $nargs (i32.shr_u (i32.sub (local.get $sp_top) (local.get $base_sp)) (i32.const 2)))
    (local.set $val (i32.const 0))
    (if (i32.and (i32.eq (local.get $nat_op) (i32.const 2)) (i32.ge_u (local.get $nargs) (i32.const 1)))
      (then
        (local.set $nres (i32.load (i32.sub (local.get $sp_top) (i32.const 4))))
        (if (i32.eq (call $r2_expr_tag (local.get $nres)) (i32.const 8))
          (then
            (local.set $val (call $nat_pred (local.get $nres)))
            (if (local.get $val)
              (then (global.set $g_sp_a (i32.sub (local.get $sp_top) (i32.const 4))))
            )
          )
        )
      )
    )
    (if (i32.and (i32.ge_u (local.get $nat_op) (i32.const 3)) (i32.ge_u (local.get $nargs) (i32.const 2)))
      (then
        (local.set $val
          (call $r2_eval_nat_binop
            (local.get $nat_op)
            (i32.load (i32.sub (local.get $sp_top) (i32.const 4)))
            (i32.load (i32.sub (local.get $sp_top) (i32.const 8)))))
        (if (local.get $val)
          (then (global.set $g_sp_a (i32.sub (local.get $sp_top) (i32.const 8))))
        )
      )
    )
    (if (i32.eqz (local.get $val))
      (then
        (local.set $val
          (call $r2_subst_levels
            (call $r2_decl_value (local.get $decl_id))
            (call $r2_decl_lparams_off (local.get $decl_id))
            (call $r2_expr_b (local.get $cur))
            (call $r2_expr_c (local.get $cur))))
      )
    )

    ;; Eagerly beta-reduce leading Lam binders directly off Work Stack A before rebuilding App spine
    ;; (eliminates millions of temporary expr_mk_app allocations in lazy delta unfolding!)
    (block $beta_done
      (loop $beta_lp
        (br_if $beta_done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (br_if $beta_done (i32.ne (call $r2_expr_tag (local.get $val)) (i32.const 5))) ;; Lam
        (local.set $sp_b0 (global.get $g_sp_b))
        (local.set $k (i32.const 0))
        (block $lam_done
          (loop $lam_lp
            (br_if $lam_done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
            (br_if $lam_done (i32.ne (call $r2_expr_tag (local.get $val)) (i32.const 5)))
            (local.set $nres (i32.load (i32.sub (global.get $g_sp_a) (i32.const 4))))
            ;; Only batch closed args (lbr == 0); fallback to single instantiate1 otherwise
            (if (call $r2_expr_lbr (local.get $nres))
              (then
                (if (i32.eqz (local.get $k))
                  (then
                    (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
                    (local.set $val (call $expr_instantiate1 (call $r2_expr_c (local.get $val)) (local.get $nres)))
                    (br $beta_lp)
                  )
                )
                (br $lam_done)
              )
            )
            (if (i32.ge_u (global.get $g_sp_b) (i32.const 0x3BFFFFF0)) (then (br $lam_done)))
            (global.set $g_sp_a (i32.sub (global.get $g_sp_a) (i32.const 4)))
            (i32.store (global.get $g_sp_b) (local.get $nres))
            (global.set $g_sp_b (i32.add (global.get $g_sp_b) (i32.const 4)))
            (local.set $val (call $r2_expr_c (local.get $val)))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $lam_lp)
          )
        )
        (if (local.get $k)
          (then
            (local.set $val (call $r2_inst_rev_closed (local.get $val) (local.get $sp_b0) (local.get $k) (i32.const 0)))
            (global.set $g_sp_b (local.get $sp_b0))
            (br $beta_lp)
          )
        )
        (br $beta_done)
      )
    )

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
  ;; Full WHNF with 2-Way Set-Associative WHNF Cache (iterative via $whnf_eval)
  ;; ---------------------------------------------------------------------------
  (func $whnf (param $e i32) (result i32)
    (call $whnf_eval (local.get $e) (i32.const 1))
  )

  ;; ---------------------------------------------------------------------------
  ;; $is_prop(e: i32) -> i32
  ;; Returns 1 if type_of(e) reduces to Sort(0), else 0
  ;; ---------------------------------------------------------------------------
  (func $is_prop (param $e i32) (result i32)
    (local $tag i32)
    (local $ty i32)
    (if (i32.eqz (local.get $e))
      (then (return (i32.const 0)))
    )
    ;; Sort (2), LitNat (8), LitStr (9) can never be a Prop (their types are Sort(u+1), Nat, String)
    (local.set $tag (call $r2_expr_tag (local.get $e)))
    (if (i32.or (i32.eq (local.get $tag) (i32.const 2))
                (i32.or (i32.eq (local.get $tag) (i32.const 8))
                        (i32.eq (local.get $tag) (i32.const 9))))
      (then (return (i32.const 0)))
    )
    (local.set $ty (call $infer_type_only (local.get $e)))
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
    (block $md1_done
      (loop $md1
        (br_if $md1_done (i32.ne (call $r2_expr_tag (local.get $e1)) (i32.const 11)))
        (local.set $e1 (call $r2_expr_a (local.get $e1)))
        (br $md1)
      )
    )
    (block $md2_done
      (loop $md2
        (br_if $md2_done (i32.ne (call $r2_expr_tag (local.get $e2)) (i32.const 11)))
        (local.set $e2 (call $r2_expr_a (local.get $e2)))
        (br $md2)
      )
    )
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

  ;; Unwind App spines of e1 and e2 without calling $is_def_eq on partial applications
  ;; (matches Lean 4 kernel type_checker::is_def_eq_app).
  (func $r2_is_def_eq_app (param $e1 i32) (param $e2 i32) (result i32)
    (local $t1 i32)
    (local $t2 i32)
    (block $md1_done
      (loop $md1
        (br_if $md1_done (i32.ne (call $r2_expr_tag (local.get $e1)) (i32.const 11)))
        (local.set $e1 (call $r2_expr_a (local.get $e1)))
        (br $md1)
      )
    )
    (block $md2_done
      (loop $md2
        (br_if $md2_done (i32.ne (call $r2_expr_tag (local.get $e2)) (i32.const 11)))
        (local.set $e2 (call $r2_expr_a (local.get $e2)))
        (br $md2)
      )
    )
    (if (i32.eq (local.get $e1) (local.get $e2))
      (then (return (i32.const 1)))
    )
    (local.set $t1 (call $r2_expr_tag (local.get $e1)))
    (local.set $t2 (call $r2_expr_tag (local.get $e2)))
    (if (i32.and (i32.eq (local.get $t1) (i32.const 4)) (i32.eq (local.get $t2) (i32.const 4)))
      (then
        (if (i32.eqz (call $r2_is_def_eq_app (call $r2_expr_a (local.get $e1)) (call $r2_expr_a (local.get $e2))))
          (then (return (i32.const 0)))
        )
        (return (call $is_def_eq (call $r2_expr_b (local.get $e1)) (call $r2_expr_b (local.get $e2))))
      )
    )
    (if (i32.or (i32.eq (local.get $t1) (i32.const 4)) (i32.eq (local.get $t2) (i32.const 4)))
      (then (return (i32.const 0)))
    )
    (call $is_def_eq (local.get $e1) (local.get $e2))
  )

  ;; Compare a LitNat expr against a non-LitNat expr (Nat.zero / Nat.succ x)
  ;; Supports arbitrary-precision bignums via $nat_is_zero / $nat_pred
  (func $r2_def_eq_lit_nat (param $lit i32) (param $other i32) (result i32)
    (local $fn i32)
    (local $pred i32)
    (if (call $nat_is_zero (local.get $lit))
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
        (if (i32.eq (call $r2_expr_tag (local.get $fn)) (i32.const 3))
          (then
            (if (i32.eqz (call $r2_expr_c (local.get $fn)))
              (then
                (if (call $r2_name_is_nat_succ (call $r2_expr_a (local.get $fn)))
                  (then
                    (local.set $pred (call $nat_pred (local.get $lit)))
                    (return (call $is_def_eq (local.get $pred) (call $r2_expr_b (local.get $other))))
                  )
                )
              )
            )
          )
        )
      )
    )
    (i32.const 0)
  )

  ;; Compare a LitStr expr against a non-LitStr expr (e.g. String.mk / String.ofList / String.ofByteArray)
  (func $r2_def_eq_lit_str (param $lit i32) (param $other i32) (result i32)
    (local $fn i32)
    (local $did i32)
    (local.set $fn (local.get $other))
    (block $uw_done
      (loop $uw
        (if (i32.eq (call $r2_expr_tag (local.get $fn)) (i32.const 4))
          (then
            (local.set $fn (call $r2_expr_a (local.get $fn)))
            (br $uw)
          )
        )
        (if (i32.eq (call $r2_expr_tag (local.get $fn)) (i32.const 11))
          (then
            (local.set $fn (call $r2_expr_a (local.get $fn)))
            (br $uw)
          )
        )
        (br $uw_done)
      )
    )
    (if (i32.and
          (i32.eq (call $r2_expr_tag (local.get $fn)) (i32.const 3))
          (i32.eqz (call $r2_expr_c (local.get $fn))))
      (then
        (if (i32.or
              (call $r2_name_is_string_mk (call $r2_expr_a (local.get $fn)))
              (call $r2_name_is_string_oflist (call $r2_expr_a (local.get $fn))))
          (then
            (return (call $is_def_eq (call $r2_lit_str_to_expr (local.get $lit)) (local.get $other)))
          )
        )
        (local.set $did (call $env_find (call $r2_expr_a (local.get $fn))))
        (if (i32.and (i32.ne (local.get $did) (i32.const 0))
                     (i32.eq (call $r2_decl_kind (local.get $did)) (i32.const 7))) ;; Constructor (e.g. String.ofByteArray)
          (then
            (return (call $is_def_eq (call $r2_lit_str_to_expr (local.get $lit)) (local.get $other)))
          )
        )
      )
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Structure Eta helper:
  ;; If ctor_e is Ctor(ctor_name, ...) of a 1-constructor non-recursive inductive
  ;; with num_params + num_fields args, and other_e is NOT an app of ctor_name
  ;; whose type reduces to the same inductive, check each field i:
  ;;   $is_def_eq(ctor_arg[num_params + i], $expr_mk_proj(ind_name, i, other_e))
  ;; ---------------------------------------------------------------------------
  (func $r2_try_struct_eta (param $ctor_e i32) (param $other_e i32) (result i32)
    (local $sp0 i32)
    (local $sp_end i32)
    (local $cur i32)
    (local $tag i32)
    (local $nargs i32)
    (local $ctor_name i32)
    (local $ctor_decl i32)
    (local $ind_name i32)
    (local $ind_decl i32)
    (local $num_params i32)
    (local $num_fields i32)
    (local $o_cur i32)
    (local $o_ty i32)
    (local $c_ty i32)
    (local $i i32)
    (local $field_val i32)
    (local $proj_e i32)

    ;; Quick filter: ctor_e must be App (4) or Const (3)
    (local.set $tag (call $r2_expr_tag (local.get $ctor_e)))
    (if (i32.and (i32.ne (local.get $tag) (i32.const 4))
                 (i32.ne (local.get $tag) (i32.const 3)))
      (then (return (i32.const 0)))
    )

    (local.set $sp0 (global.get $g_sp_a))
    (local.set $cur (local.get $ctor_e))

    ;; Unwind ctor_e App / MData spine onto Work Stack A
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
                (global.set $g_sp_a (local.get $sp0))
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

    (local.set $sp_end (global.get $g_sp_a))
    (local.set $nargs (i32.shr_u (i32.sub (local.get $sp_end) (local.get $sp0)) (i32.const 2)))

    ;; Head must be Const
    (if (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 3))
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )
    (local.set $ctor_name (call $r2_expr_a (local.get $cur)))
    (local.set $ctor_decl (call $env_find (local.get $ctor_name)))
    (if (i32.or (i32.eqz (local.get $ctor_decl))
                (i32.ne (call $r2_decl_kind (local.get $ctor_decl)) (i32.const 7))) ;; Ctor
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )

    (local.set $num_params (call $r2_decl_extra1 (local.get $ctor_decl)))
    (local.set $num_fields (call $r2_decl_extra2 (local.get $ctor_decl)))
    (if (i32.ne (local.get $nargs) (i32.add (local.get $num_params) (local.get $num_fields)))
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )

    ;; Check Induct: num_indices == 0 (extra1 == 0), num_ctors == 1 (extra2 == 1), non-recursive ((extra4 & 1) == 0)
    (local.set $ind_name (call $r2_decl_value (local.get $ctor_decl)))
    (local.set $ind_decl (call $env_find (local.get $ind_name)))
    (if (i32.or (i32.eqz (local.get $ind_decl))
                (i32.or
                  (i32.ne (call $r2_decl_kind (local.get $ind_decl)) (i32.const 6)) ;; Induct
                  (i32.or
                    (i32.ne (call $r2_decl_extra1 (local.get $ind_decl)) (i32.const 0)) ;; num_indices == 0
                    (i32.or
                      (i32.ne (call $r2_decl_extra2 (local.get $ind_decl)) (i32.const 1)) ;; num_ctors == 1
                      (i32.and (call $r2_decl_extra4 (local.get $ind_decl)) (i32.const 1)))))) ;; non-recursive
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )

    ;; Verify other_e is NOT already an application of ctor_name
    (local.set $o_cur (local.get $other_e))
    (block $oc_done
      (loop $oc
        (local.set $tag (call $r2_expr_tag (local.get $o_cur)))
        (if (i32.or (i32.eq (local.get $tag) (i32.const 4))
                    (i32.eq (local.get $tag) (i32.const 11)))
          (then
            (local.set $o_cur (call $r2_expr_a (local.get $o_cur)))
            (br $oc)
          )
        )
        (br $oc_done)
      )
    )
    (if (i32.and (i32.eq (call $r2_expr_tag (local.get $o_cur)) (i32.const 3))
                 (i32.eq (call $r2_expr_a (local.get $o_cur)) (local.get $ctor_name)))
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )

    ;; Check other_e's type reduces to Induct applied to params, and matches ctor_e's type when inferable
    (local.set $o_ty (call $infer_type_only (local.get $other_e)))
    (if (i32.eqz (local.get $o_ty))
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )
    (local.set $o_ty (call $whnf (local.get $o_ty)))
    (local.set $o_cur (local.get $o_ty))
    (block $ty_done
      (loop $ty_lp
        (local.set $tag (call $r2_expr_tag (local.get $o_cur)))
        (if (i32.or (i32.eq (local.get $tag) (i32.const 4))
                    (i32.eq (local.get $tag) (i32.const 11)))
          (then
            (local.set $o_cur (call $r2_expr_a (local.get $o_cur)))
            (br $ty_lp)
          )
        )
        (br $ty_done)
      )
    )
    (if (i32.or (i32.ne (call $r2_expr_tag (local.get $o_cur)) (i32.const 3))
                (i32.ne (call $r2_expr_a (local.get $o_cur)) (local.get $ind_name)))
      (then
        (global.set $g_sp_a (local.get $sp0))
        (return (i32.const 0))
      )
    )
    (local.set $c_ty (call $infer_type_only (local.get $ctor_e)))
    (if (local.get $c_ty)
      (then
        (if (i32.eqz (call $is_def_eq (local.get $c_ty) (local.get $o_ty)))
          (then
            (global.set $g_sp_a (local.get $sp0))
            (return (i32.const 0))
          )
        )
      )
    )

    ;; Check each field i in 0..num_fields-1: ctor_arg[num_params + i] =def= Proj(ind_name, i, other_e)
    (local.set $i (i32.const 0))
    (block $fields_done
      (loop $fields_lp
        (br_if $fields_done (i32.ge_u (local.get $i) (local.get $num_fields)))
        (local.set $field_val
          (i32.load
            (i32.sub (local.get $sp_end)
              (i32.shl (i32.add (i32.add (local.get $num_params) (local.get $i)) (i32.const 1)) (i32.const 2)))))
        (local.set $proj_e (call $expr_mk_proj (local.get $ind_name) (local.get $i) (local.get $other_e)))
        (if (i32.eqz (call $is_def_eq (local.get $field_val) (local.get $proj_e)))
          (then
            (global.set $g_sp_a (local.get $sp0))
            (return (i32.const 0))
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $fields_lp)
      )
    )

    (global.set $g_sp_a (local.get $sp0))
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Unit-like (0-field structure) Eta helper:
  ;; Two values a, b whose types reduce to the same 0-field non-recursive 1-ctor
  ;; 0-index structure (e.g. PUnit, Unit) are definitionally equal.
  ;; ---------------------------------------------------------------------------
  (func $r2_try_def_eq_unit (param $a i32) (param $b i32) (result i32)
    (local $ta i32)
    (local $tb i32)
    (local $a_ty i32)
    (local $b_ty i32)
    (local $cur i32)
    (local $tag i32)
    (local $ind_decl i32)
    (local $ctors_off i32)
    (local $ctor_decl i32)

    (local.set $ta (call $r2_expr_tag (local.get $a)))
    (local.set $tb (call $r2_expr_tag (local.get $b)))
    ;; Types (Sort, ForallE) are never values of a unit-like structure
    (if (i32.or
          (i32.or (i32.eq (local.get $ta) (i32.const 2)) (i32.eq (local.get $ta) (i32.const 6)))
          (i32.or (i32.eq (local.get $tb) (i32.const 2)) (i32.eq (local.get $tb) (i32.const 6))))
      (then (return (i32.const 0)))
    )

    (local.set $a_ty (call $infer_type_only (local.get $a)))
    (if (i32.eqz (local.get $a_ty)) (then (return (i32.const 0))))
    (local.set $a_ty (call $whnf (local.get $a_ty)))

    ;; Unwind App / MData of a_ty to head Const
    (local.set $cur (local.get $a_ty))
    (block $uw_done
      (loop $uw
        (local.set $tag (call $r2_expr_tag (local.get $cur)))
        (if (i32.or (i32.eq (local.get $tag) (i32.const 4))
                    (i32.eq (local.get $tag) (i32.const 11)))
          (then
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $uw)
          )
        )
        (br $uw_done)
      )
    )
    (if (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 3))
      (then (return (i32.const 0)))
    )

    ;; Check Induct: kind==6, num_indices==0 (extra1==0), num_ctors==1 (extra2==1), non-recursive ((extra4 & 1)==0)
    (local.set $ind_decl (call $env_find (call $r2_expr_a (local.get $cur))))
    (if (i32.or (i32.eqz (local.get $ind_decl))
                (i32.or
                  (i32.ne (call $r2_decl_kind (local.get $ind_decl)) (i32.const 6))
                  (i32.or
                    (i32.ne (call $r2_decl_extra1 (local.get $ind_decl)) (i32.const 0))
                    (i32.or
                      (i32.ne (call $r2_decl_extra2 (local.get $ind_decl)) (i32.const 1))
                      (i32.and (call $r2_decl_extra4 (local.get $ind_decl)) (i32.const 1))))))
      (then (return (i32.const 0)))
    )

    ;; Check single constructor has 0 fields (extra2 == 0)
    (local.set $ctors_off (call $r2_decl_extra3 (local.get $ind_decl)))
    (if (i32.eqz (local.get $ctors_off)) (then (return (i32.const 0))))
    (local.set $ctor_decl (call $env_find (i32.load (local.get $ctors_off))))
    (if (i32.or (i32.eqz (local.get $ctor_decl))
                (i32.or
                  (i32.ne (call $r2_decl_kind (local.get $ctor_decl)) (i32.const 7))
                  (i32.ne (call $r2_decl_extra2 (local.get $ctor_decl)) (i32.const 0))))
      (then (return (i32.const 0)))
    )

    ;; Check b has the same type as a
    (local.set $b_ty (call $infer_type_only (local.get $b)))
    (if (i32.eqz (local.get $b_ty)) (then (return (i32.const 0))))
    (call $is_def_eq (local.get $a_ty) (local.get $b_ty))
  )

  ;; ---------------------------------------------------------------------------
  ;; Batched telescope comparison for Lam (5) / ForallE (6) binders:
  ;; unwinds consecutive binders of $btag onto Work Stack A and instantiates
  ;; bodies ONCE (O(N) Exprs instead of O(N^2)), with zero-alloc fast-path when bodies match.
  ;; ---------------------------------------------------------------------------
  (func $r2_is_def_eq_binding (param $a i32) (param $b i32) (param $btag i32) (result i32)
    (local $sp0 i32)
    (local $lctx0 i32)
    (local $cnt i32)
    (local $da i32)
    (local $db i32)
    (local $fvar i32)
    (local $fv_e i32)
    (local $res i32)
    (local $saved_ctx i32)

    (local.set $sp0 (global.get $g_sp_a))
    (local.set $lctx0 (global.get $g_lctx_sp))
    (local.set $saved_ctx (call $r2_lctx_save))
    (local.set $cnt (i32.const 0))
    (local.set $res (i32.const 1))

    (block $done
      (loop $lp
        (br_if $done
          (i32.or
            (i32.ne (call $r2_expr_tag (local.get $a)) (local.get $btag))
            (i32.ne (call $r2_expr_tag (local.get $b)) (local.get $btag))))
        (local.set $da (call $r2_expr_b (local.get $a)))
        (local.set $db (call $r2_expr_b (local.get $b)))
        (if (i32.ne (local.get $da) (local.get $db))
          (then
            (if (local.get $cnt)
              (then
                (if (call $r2_expr_lbr (local.get $da))
                  (then (local.set $da (call $r2_inst_rev_closed (local.get $da) (local.get $sp0) (local.get $cnt) (i32.const 0))))
                )
                (if (call $r2_expr_lbr (local.get $db))
                  (then (local.set $db (call $r2_inst_rev_closed (local.get $db) (local.get $sp0) (local.get $cnt) (i32.const 0))))
                )
              )
            )
            (if (i32.eqz (call $is_def_eq_types (local.get $da) (local.get $db)))
              (then
                (local.set $res (i32.const 0))
                (br $done)
              )
            )
          )
          (else
            (if (i32.and
                  (i32.ne (local.get $cnt) (i32.const 0))
                  (i32.ne (call $r2_expr_lbr (local.get $da)) (i32.const 0)))
              (then (local.set $da (call $r2_inst_rev_closed (local.get $da) (local.get $sp0) (local.get $cnt) (i32.const 0))))
            )
          )
        )
        (local.set $fvar
          (call $r2_lctx_push
            (call $r2_expr_a (local.get $a))
            (local.get $da)
            (i32.const 0)
            (call $r2_expr_d (local.get $a))))
        (if (i32.eqz (local.get $fvar))
          (then
            (local.set $res (i32.const 0))
            (br $done)
          )
        )
        (local.set $fv_e (call $expr_mk_fvar (local.get $fvar)))
        (if (i32.eqz (call $r2_spa_push (local.get $fv_e)))
          (then
            (local.set $res (i32.const 0))
            (br $done)
          )
        )
        (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))
        (local.set $a (call $r2_expr_c (local.get $a)))
        (local.set $b (call $r2_expr_c (local.get $b)))
        (br_if $done (i32.eq (local.get $a) (local.get $b)))
        (br $lp)
      )
    )

    (if (i32.and (local.get $res) (i32.ne (local.get $a) (local.get $b)))
      (then
        (if (local.get $cnt)
          (then
            (if (call $r2_expr_lbr (local.get $a))
              (then (local.set $a (call $r2_inst_rev_closed (local.get $a) (local.get $sp0) (local.get $cnt) (i32.const 0))))
            )
            (if (call $r2_expr_lbr (local.get $b))
              (then (local.set $b (call $r2_inst_rev_closed (local.get $b) (local.get $sp0) (local.get $cnt) (i32.const 0))))
            )
          )
        )
        (if (i32.eq (local.get $btag) (i32.const 6))
          (then (local.set $res (call $is_def_eq_types (local.get $a) (local.get $b))))
          (else (local.set $res (call $is_def_eq (local.get $a) (local.get $b))))
        )
      )
    )

    ;; Pop all pushed lctx entries and restore Work Stack A
    (block $pop_done
      (loop $pop_lp
        (br_if $pop_done (i32.le_u (global.get $g_lctx_sp) (local.get $lctx0)))
        (call $lctx_pop)
        (br $pop_lp)
      )
    )
    (call $r2_lctx_restore (local.get $saved_ctx))
    (global.set $g_sp_a (local.get $sp0))
    (local.get $res)
  )

  ;; ---------------------------------------------------------------------------
  ;; Core definitional equality (without cache wrapper)
  ;; ---------------------------------------------------------------------------
  (func $r2_is_def_eq_core (param $e1 i32) (param $e2 i32) (param $is_type i32) (result i32)
    (local $a i32)
    (local $saved_ctx i32)
    (local $b i32)
    (local $a0 i32)
    (local $b0 i32)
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
    (local $tried_nbe i32)

    ;; 1. Reduce both with whnf_core
    (local.set $a (call $whnf_core (local.get $e1)))
    (local.set $b (call $whnf_core (local.get $e2)))
    (if (i32.eq (local.get $a) (local.get $b))
      (then (return (i32.const 1)))
    )
    (local.set $a0 (local.get $a))
    (local.set $b0 (local.get $b))

    ;; 1b. Quick structural fast-paths BEFORE delta unfolding
    (local.set $ta (call $r2_expr_tag (local.get $a)))
    (local.set $tb (call $r2_expr_tag (local.get $b)))
    (if (i32.eq (local.get $ta) (local.get $tb))
      (then
        ;; Sort (2): never a Prop, never unfolds
        (if (i32.eq (local.get $ta) (i32.const 2))
          (then (return (call $r2_level_is_equiv (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )
        ;; ForallE (6): never a Prop, never unfolds
        (if (i32.eq (local.get $ta) (i32.const 6))
          (then (return (call $r2_is_def_eq_binding (local.get $a) (local.get $b) (i32.const 6))))
        )
        ;; LitNat (8): never a Prop, never unfolds
        (if (i32.eq (local.get $ta) (i32.const 8))
          (then (return (call $nat_beq (local.get $a) (local.get $b))))
        )
        ;; LitStr (9): never a Prop, never unfolds
        (if (i32.eq (local.get $ta) (i32.const 9))
          (then (return (call $r2_str_eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )
        ;; BVar (0): never unfolds
        (if (i32.eq (local.get $ta) (i32.const 0))
          (then (return (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )
        ;; Const (3): optimistic fast-match on same name & equiv levels
        (if (i32.eq (local.get $ta) (i32.const 3))
          (then
            (if (i32.and
                  (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
                  (call $r2_levels_equiv
                    (call $r2_expr_b (local.get $a)) (call $r2_expr_c (local.get $a))
                    (call $r2_expr_b (local.get $b)) (call $r2_expr_c (local.get $b))))
              (then (return (i32.const 1)))
            )
          )
        )
      )
    )

    ;; 2. Proof irrelevance (BEFORE lazy delta unfolding, matching Lean 4 kernel!)
    ;;    Skip for known Type comparisons ($is_type != 0) and Sort (2), ForallE (6), LitNat (8), LitStr (9) (mask 0x344)
    (if (i32.and
          (i32.eqz (local.get $is_type))
          (i32.eqz
            (i32.and
              (i32.const 0x344)
              (i32.or
                (i32.shl (i32.const 1) (local.get $ta))
                (i32.shl (i32.const 1) (local.get $tb))))))
      (then
        (local.set $t1 (call $infer_type_only (local.get $a0)))
        (if (local.get $t1)
          (then
            (if (call $is_prop (local.get $t1))
              (then
                (local.set $t2 (call $infer_type_only (local.get $b0)))
                (if (local.get $t2)
                  (then
                    (return (call $is_def_eq_types (local.get $t1) (local.get $t2)))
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
            (if (i32.and
                  (i32.eq (local.get $da) (local.get $db))
                  (i32.ne (call $r2_decl_hints (local.get $da)) (i32.const -1)))
              (then
                ;; Same non-abbrev (regular) Def: try optimistic structural arg comparison first.
                ;; Never do this for abbrev defs (e.g. casesOn / match_1 / recOn), which must unfold
                ;; immediately to avoid comparing dead matcher branches under free variables!
                (if (call $r2_is_def_eq_args (local.get $a) (local.get $b))
                  (then (return (i32.const 1)))
                )
              )
            )
          )
        )

        ;; Selective budgeted NbE fast-path (defeq_depth <= 3, covering Eq.refl/decide at depth 2):
        ;; fire immediately if comparing against a LitNat (unless the other side is a kernel Nat.* op),
        ;; or after 4 delta steps fail to converge on closed terms.
        (if (i32.and
              (i32.le_u (global.get $g_r2_defeq_depth) (i32.const 3))
              (i32.or
                (i32.eq (local.get $tried_nbe) (i32.const 4))
                (i32.and
                  (i32.eqz (local.get $tried_nbe))
                  (i32.and
                    (i32.or
                      (i32.eq (call $r2_expr_tag (local.get $a)) (i32.const 8))
                      (i32.eq (call $r2_expr_tag (local.get $b)) (i32.const 8)))
                    (i32.and
                      (i32.or (i32.eqz (local.get $da))
                              (i32.eqz (call $red_match_nat_op (i32.load (i32.add (i32.const 0x32800004) (i32.shl (local.get $da) (i32.const 6)))))))
                      (i32.or (i32.eqz (local.get $db))
                              (i32.eqz (call $red_match_nat_op (i32.load (i32.add (i32.const 0x32800004) (i32.shl (local.get $db) (i32.const 6))))))))))))
          (then
            (local.set $tried_nbe (i32.const 5))
            (if (i32.eqz (i32.and (i32.or (call $r2_expr_flags (local.get $a)) (call $r2_expr_flags (local.get $b))) (i32.const 1)))
              (then
                (local.set $res
                  (call_indirect $t_r2_hooks (type $ty_r2_hook_nbe) (local.get $a) (local.get $b) (i32.const 0)))
                (if (i32.ge_s (local.get $res) (i32.const 0))
                  (then (return (local.get $res)))
                )
              )
            )
          )
          (else
            (local.set $tried_nbe (i32.add (local.get $tried_nbe) (i32.const 1)))
          )
        )

        ;; Both are reducible Defs (unfold step)
        (if (i32.and (i32.ne (local.get $da) (i32.const 0)) (i32.ne (local.get $db) (i32.const 0)))
          (then
            (if (i32.eq (local.get $da) (local.get $db))
              (then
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

    ;; 4a. Eta expansion: Lam vs non-Lam (fall through on failure to proof irrelevance)
    (if (i32.and (i32.eq (local.get $ta) (i32.const 5)) (i32.ne (local.get $tb) (i32.const 5)))
      (then
        (local.set $saved_ctx (call $r2_lctx_save))
        (local.set $fvar
          (call $r2_lctx_push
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
        (call $r2_lctx_restore (local.get $saved_ctx))
        (if (local.get $res) (then (return (i32.const 1))))
      )
    )
    ;; Symmetric Eta: non-Lam vs Lam
    (if (i32.and (i32.ne (local.get $ta) (i32.const 5)) (i32.eq (local.get $tb) (i32.const 5)))
      (then
        (local.set $saved_ctx (call $r2_lctx_save))
        (local.set $fvar
          (call $r2_lctx_push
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
        (call $r2_lctx_restore (local.get $saved_ctx))
        (if (local.get $res) (then (return (i32.const 1))))
      )
    )

    ;; 4b. LitNat vs Nat.zero / Nat.succ
    (if (i32.and (i32.eq (local.get $ta) (i32.const 8)) (i32.ne (local.get $tb) (i32.const 8)))
      (then (return (call $r2_def_eq_lit_nat (local.get $a) (local.get $b))))
    )
    (if (i32.and (i32.ne (local.get $ta) (i32.const 8)) (i32.eq (local.get $tb) (i32.const 8)))
      (then (return (call $r2_def_eq_lit_nat (local.get $b) (local.get $a))))
    )

    ;; 4b2. LitStr vs String.mk (...)
    (if (i32.and (i32.eq (local.get $ta) (i32.const 9)) (i32.ne (local.get $tb) (i32.const 9)))
      (then (return (call $r2_def_eq_lit_str (local.get $a) (local.get $b))))
    )
    (if (i32.and (i32.ne (local.get $ta) (i32.const 9)) (i32.eq (local.get $tb) (i32.const 9)))
      (then (return (call $r2_def_eq_lit_str (local.get $b) (local.get $a))))
    )

    ;; 4c. Same tag structural comparison (fall through to Structure Eta on mismatch)
    (if (i32.eq (local.get $ta) (local.get $tb))
      (then
        ;; BVar (0)
        (if (i32.eq (local.get $ta) (i32.const 0))
          (then (return (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )

        ;; FVar (1) — fall through to Structure/Unit Eta on mismatch (e.g. u1, u2 : PUnit)
        (if (i32.eq (local.get $ta) (i32.const 1))
          (then
            (if (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
              (then (return (i32.const 1)))
            )
          )
        )

        ;; Sort (2)
        (if (i32.eq (local.get $ta) (i32.const 2))
          (then (return (call $r2_level_is_equiv (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )

        ;; Const (3)
        (if (i32.eq (local.get $ta) (i32.const 3))
          (then
            (if (i32.and
                  (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
                  (call $r2_levels_equiv
                    (call $r2_expr_b (local.get $a)) (call $r2_expr_c (local.get $a))
                    (call $r2_expr_b (local.get $b)) (call $r2_expr_c (local.get $b))))
              (then (return (i32.const 1)))
            )
            ;; Fall through to Structure Eta (e.g. Unit.unit vs u)
          )
        )

        ;; App (4): unwind full App spine (never call $is_def_eq on partial applications)
        (if (i32.eq (local.get $ta) (i32.const 4))
          (then
            (if (call $r2_is_def_eq_app (local.get $a) (local.get $b))
              (then (return (i32.const 1)))
            )
            ;; Fall through to Structure Eta (e.g. Prod.mk A B p.1 p.2 vs f x)
          )
        )

        ;; Lam (5) or ForallE (6)
        (if (i32.or (i32.eq (local.get $ta) (i32.const 5)) (i32.eq (local.get $ta) (i32.const 6)))
          (then
            (if (call $r2_is_def_eq_binding (local.get $a) (local.get $b) (local.get $ta))
              (then (return (i32.const 1)))
            )
            ;; ForallE (6) can never be a Prop, so return 0 immediately; Lam (5) falls through to proof irrel
            (if (i32.eq (local.get $ta) (i32.const 6)) (then (return (i32.const 0))))
          )
        )

        ;; LitNat (8) — supports arbitrary-precision bignums via $nat_beq
        (if (i32.eq (local.get $ta) (i32.const 8))
          (then (return (call $nat_beq (local.get $a) (local.get $b))))
        )

        ;; LitStr (9)
        (if (i32.eq (local.get $ta) (i32.const 9))
          (then (return (call $r2_str_eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))))
        )

        ;; Proj (10) — fall through to Structure/Unit Eta on mismatch
        (if (i32.eq (local.get $ta) (i32.const 10))
          (then
            (if (i32.and
                  (i32.eq (call $r2_expr_a (local.get $a)) (call $r2_expr_a (local.get $b)))
                  (i32.eq (call $r2_expr_b (local.get $a)) (call $r2_expr_b (local.get $b))))
              (then
                (if (call $is_def_eq (call $r2_expr_c (local.get $a)) (call $r2_expr_c (local.get $b)))
                  (then (return (i32.const 1)))
                )
              )
            )
          )
        )
      )
    )

    ;; 4e. Structure Eta & Unit-like Eta fallback (skip for known Type comparisons)
    (if (i32.eqz (local.get $is_type))
      (then
        (if (call $r2_try_struct_eta (local.get $a) (local.get $b))
          (then (return (i32.const 1)))
        )
        (if (call $r2_try_struct_eta (local.get $b) (local.get $a))
          (then (return (i32.const 1)))
        )
        (if (call $r2_try_def_eq_unit (local.get $a) (local.get $b))
          (then (return (i32.const 1)))
        )
      )
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; $is_def_eq(e1: i32, e2: i32) -> i32
  ;; $is_def_eq_types(t1: i32, t2: i32) -> i32
  ;; Memoized definitional equality with 2-Way Set-Associative IsDefEq Cache
  ;; (0x37000000, 65,536 sets x 2 ways x 16B = 0x200000 B, strictly < +0xFFFFFC)
  ;; Way layout: [e1, e2, ctx_key, (epoch << 2) | (res + 1)]
  ;; ---------------------------------------------------------------------------
  (func $is_def_eq (param $e1 i32) (param $e2 i32) (result i32)
    (call $r2_is_def_eq_cached (local.get $e1) (local.get $e2) (i32.const 0))
  )

  (func $is_def_eq_types (param $e1 i32) (param $e2 i32) (result i32)
    (call $r2_is_def_eq_cached (local.get $e1) (local.get $e2) (i32.const 1))
  )

  (func $r2_is_def_eq_cached (param $e1 i32) (param $e2 i32) (param $is_type i32) (result i32)
    (local $h i32)
    (local $set_idx i32)
    (local $slot0 i32)
    (local $slot1 i32)
    (local $epoch i32)
    (local $ctx_key i32)
    (local $packed i32)
    (local $tmp i32)
    (local $res i32)

    (call $stat_inc (i32.const 0x1C)) ;; defeq_calls

    (if (i32.eq (local.get $e1) (local.get $e2))
      (then (return (i32.const 1)))
    )
    (if (i32.or (i32.eqz (local.get $e1)) (i32.eqz (local.get $e2)))
      (then (return (i32.const 0)))
    )

    ;; Canonicalize symmetric pair (e1 <= e2)
    (if (i32.gt_u (local.get $e1) (local.get $e2))
      (then
        (local.set $tmp (local.get $e1))
        (local.set $e1 (local.get $e2))
        (local.set $e2 (local.get $tmp))
      )
    )

    ;; ctx_key = 0 if both e1 and e2 are closed (has_fvar == 0), else $r2_ctx_get
    (local.set $ctx_key
      (select
        (call $r2_ctx_get)
        (i32.const 0)
        (i32.and
          (i32.ne (global.get $g_lctx_sp) (i32.const 0))
          (i32.or
            (i32.and
              (i32.or (call $r2_expr_flags (local.get $e1)) (call $r2_expr_flags (local.get $e2)))
              (i32.const 1))
            (i32.or
              (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $e1) (i32.const 5)))))
              (i32.eqz (i32.load (i32.add (i32.const 0x06800014) (i32.shl (local.get $e2) (i32.const 5))))))))))
    (local.set $epoch (global.get $g_cache_epoch))
    (local.set $h
      (i32.xor
        (i32.xor
          (i32.mul (local.get $e1) (i32.const 0x9E3779B1))
          (i32.mul (local.get $e2) (i32.const 0x85EBCA6B)))
        (i32.mul (local.get $ctx_key) (i32.const 0xC2B2AE35))))
    (local.set $set_idx
      (i32.and (i32.xor (local.get $h) (i32.shr_u (local.get $h) (i32.const 16))) (i32.const 0xFFFF)))
    (local.set $slot0 (i32.add (i32.const 0x37000000) (i32.shl (local.get $set_idx) (i32.const 5))))
    (local.set $slot1 (i32.add (local.get $slot0) (i32.const 16)))

    ;; Way 0 probe
    (local.set $packed (i32.load (i32.add (local.get $slot0) (i32.const 12))))
    (if (i32.and
          (i32.and
            (call $cache_epoch_valid (i32.shr_u (local.get $packed) (i32.const 2)))
            (i32.ne (i32.and (local.get $packed) (i32.const 3)) (i32.const 0)))
          (i32.and
            (i32.eq (i32.load (local.get $slot0)) (local.get $e1))
            (i32.and
              (i32.eq (i32.load (i32.add (local.get $slot0) (i32.const 4))) (local.get $e2))
              (i32.eq (i32.load (i32.add (local.get $slot0) (i32.const 8))) (local.get $ctx_key)))))
      (then
        (call $stat_inc (i32.const 0x20)) ;; defeq_hits
        (return (i32.sub (i32.and (local.get $packed) (i32.const 3)) (i32.const 1)))
      )
    )

    ;; Way 1 probe
    (local.set $packed (i32.load (i32.add (local.get $slot1) (i32.const 12))))
    (if (i32.and
          (i32.and
            (call $cache_epoch_valid (i32.shr_u (local.get $packed) (i32.const 2)))
            (i32.ne (i32.and (local.get $packed) (i32.const 3)) (i32.const 0)))
          (i32.and
            (i32.eq (i32.load (local.get $slot1)) (local.get $e1))
            (i32.and
              (i32.eq (i32.load (i32.add (local.get $slot1) (i32.const 4))) (local.get $e2))
              (i32.eq (i32.load (i32.add (local.get $slot1) (i32.const 8))) (local.get $ctx_key)))))
      (then
        (call $stat_inc (i32.const 0x20)) ;; defeq_hits
        (return (i32.sub (i32.and (local.get $packed) (i32.const 3)) (i32.const 1)))
      )
    )

    ;; Selective budgeted NbE fast-path for closed syntactic beta/zeta redexes (top-level only)
    (local.set $res (i32.const -1))
    (if (i32.and (i32.eqz (local.get $ctx_key)) (i32.eqz (global.get $g_r2_defeq_depth)))
      (then
        (if (i32.or (call $r2_is_redex_root (local.get $e1)) (call $r2_is_redex_root (local.get $e2)))
          (then
            (local.set $res
              (call_indirect $t_r2_hooks (type $ty_r2_hook_nbe) (local.get $e1) (local.get $e2) (i32.const 0)))
          )
        )
      )
    )
    (if (i32.lt_s (local.get $res) (i32.const 0))
      (then
        (global.set $g_r2_defeq_depth (i32.add (global.get $g_r2_defeq_depth) (i32.const 1)))
        (local.set $res (call $r2_is_def_eq_core (local.get $e1) (local.get $e2) (local.get $is_type)))
        (global.set $g_r2_defeq_depth (i32.sub (global.get $g_r2_defeq_depth) (i32.const 1)))
      )
    )

    ;; Store result if closed (ctx_key == 0) or ctx_id unchanged
    (if (i32.or (i32.eqz (local.get $ctx_key)) (i32.eq (call $r2_ctx_get) (local.get $ctx_key)))
      (then
        (local.set $epoch (call $cache_epoch_for (local.get $e1) (local.get $e2)))
        (local.set $packed (i32.or (i32.shl (local.get $epoch) (i32.const 2)) (i32.add (local.get $res) (i32.const 1))))
        ;; Write to Way 0 if empty/stale; else Way 1 if empty/stale; else shift Way 0 -> Way 1 and write Way 0
        (if (i32.eqz (call $cache_epoch_valid (i32.shr_u (i32.load (i32.add (local.get $slot0) (i32.const 12))) (i32.const 2))))
          (then
            (i32.store (local.get $slot0) (local.get $e1))
            (i32.store (i32.add (local.get $slot0) (i32.const 4)) (local.get $e2))
            (i32.store (i32.add (local.get $slot0) (i32.const 8)) (local.get $ctx_key))
            (i32.store (i32.add (local.get $slot0) (i32.const 12)) (local.get $packed))
          )
          (else
            (if (i32.eqz (call $cache_epoch_valid (i32.shr_u (i32.load (i32.add (local.get $slot1) (i32.const 12))) (i32.const 2))))
              (then
                (i32.store (local.get $slot1) (local.get $e1))
                (i32.store (i32.add (local.get $slot1) (i32.const 4)) (local.get $e2))
                (i32.store (i32.add (local.get $slot1) (i32.const 8)) (local.get $ctx_key))
                (i32.store (i32.add (local.get $slot1) (i32.const 12)) (local.get $packed))
              )
              (else
                ;; Both ways occupied: shift Way 0 -> Way 1, write new entry to Way 0
                (i32.store (local.get $slot1) (i32.load (local.get $slot0)))
                (i32.store (i32.add (local.get $slot1) (i32.const 4)) (i32.load (i32.add (local.get $slot0) (i32.const 4))))
                (i32.store (i32.add (local.get $slot1) (i32.const 8)) (i32.load (i32.add (local.get $slot0) (i32.const 8))))
                (i32.store (i32.add (local.get $slot1) (i32.const 12)) (i32.load (i32.add (local.get $slot0) (i32.const 12))))
                (i32.store (local.get $slot0) (local.get $e1))
                (i32.store (i32.add (local.get $slot0) (i32.const 4)) (local.get $e2))
                (i32.store (i32.add (local.get $slot0) (i32.const 8)) (local.get $ctx_key))
                (i32.store (i32.add (local.get $slot0) (i32.const 12)) (local.get $packed))
              )
            )
          )
        )
      )
    )

    (local.get $res)
  )
