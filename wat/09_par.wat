  ;; ===========================================================================
  ;; 09_par.wat — Parallel Declaration Verification Helpers (Track 2, Wave 11)
  ;; ===========================================================================
  ;; All internal helpers/globals are prefixed $par_ to avoid collisions.
  ;; Exports:
  ;;   par_get_decl_cnt() -> i32
  ;;   par_set_phase2_base()
  ;;   par_register_decl(kind, name_in, type_ie, val_ie, hints, lp_ptr, lp_len) -> i32
  ;;   par_verify_decl(decl_id: i32) -> i32
  ;; ===========================================================================

  (global $g_par_decl_epoch (mut i32) (i32.const 1))
  (global $g_par_base_expr_cnt (mut i32) (i32.const 0))
  (global $g_par_base_aux_ptr (mut i32) (i32.const 0))

  (func $par_get_decl_cnt (export "par_get_decl_cnt") (result i32)
    (global.get $g_decl_cnt)
  )

  ;; Pre-size global Expr/Name HTs before Phase 1 ingestion when input file size is known
  ;; (fresh anonymous zero-filled pages -> zero memory.fill cost, eliminates Phase 1 rehashes).
  (func $par_presize_hts (export "par_presize_hts") (param $expr_mask i32) (param $name_mask i32)
    (if (i32.and (i32.le_u (global.get $g_expr_cnt) (i32.const 1))
                 (i32.gt_u (local.get $expr_mask) (global.get $g_expr_ht_mask)))
      (then
        (if (i32.gt_u (local.get $expr_mask) (i32.const 0xFFFFFF))
          (then (local.set $expr_mask (i32.const 0xFFFFFF)))
        )
        (global.set $g_expr_ht_mask (local.get $expr_mask))
      )
    )
    (if (i32.and (i32.le_u (global.get $g_name_cnt) (i32.const 1))
                 (i32.gt_u (local.get $name_mask) (global.get $g_name_ht_mask)))
      (then
        (if (i32.gt_u (local.get $name_mask) (i32.const 0x3FFFFF))
          (then (local.set $name_mask (i32.const 0x3FFFFF)))
        )
        (global.set $g_name_ht_mask (local.get $name_mask))
      )
    )
  )

  (func $par_get_c_state (export "par_get_c_state") (param $hdr i32)
    (i32.store (local.get $hdr) (global.get $g_expr_cnt))
    (i32.store offset=4 (local.get $hdr) (global.get $g_expr_ht_mask))
    (i32.store offset=8 (local.get $hdr) (global.get $g_ndj_max_ie))
    (i32.store offset=12 (local.get $hdr) (global.get $g_str_ptr))
    (i32.store offset=16 (local.get $hdr) (global.get $g_name_cnt))
    (i32.store offset=20 (local.get $hdr) (global.get $g_name_ht_mask))
    (i32.store offset=24 (local.get $hdr) (global.get $g_aux_ptr))
  )

  (func $par_set_c_state (export "par_set_c_state") (param $hdr i32)
    (global.set $g_expr_cnt (i32.load (local.get $hdr)))
    (global.set $g_ndj_max_ie (i32.load offset=8 (local.get $hdr)))
    (global.set $g_str_ptr (i32.load offset=12 (local.get $hdr)))
    (global.set $g_name_cnt (i32.load offset=16 (local.get $hdr)))
    (global.set $g_aux_ptr (i32.load offset=24 (local.get $hdr)))
  )

  (func $par_rehash_expr_ht (export "par_rehash_expr_ht")
    (call $rehash_expr_ht)
  )

  (func $par_rehash_name_ht (export "par_rehash_name_ht")
    (call $rehash_name_ht)
  )

  (func $par_set_expr_ht_mask (export "par_set_expr_ht_mask") (param $mask i32)
    (if (i32.gt_u (local.get $mask) (i32.const 0xFFFFFF))
      (then (local.set $mask (i32.const 0xFFFFFF)))
    )
    (global.set $g_expr_ht_mask (local.get $mask))
  )

  ;; Batched direct-C Phase 1 NDJSON executor (16B/cmd at $ptr, $cnt commands).
  ;; Avoids per-line wasm2c segue/prologue overhead (1 call per 1,024 lines!).
  ;; Command layout (16B):
  ;;   w0 = (op << 29) | id   (op: 0=App, 1=Lam, 2=Forall, 3=NameStr, 4=NameNum, 5=Const0)
  ;;   op 0 (App):     w1=fn_ie,  w2=arg_ie
  ;;   op 1/2 (Bind):  w1=(binfo<<29)|name_in, w2=dom_ie, w3=body_ie
  ;;   op 3 (NameStr): w1=pre_in, w2=str_ptr, w3=str_len
  ;;   op 4 (NameNum): w1=pre_in, w2=num
  ;;   op 5 (Const0):  w1=name_in
  (func $par_ndj_exec_batch (export "par_ndj_exec_batch") (param $ptr i32) (param $cnt i32) (result i32)
    (local $end i32)
    (local $w0 i32)
    (local $op i32)
    (local $id i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $w1 i32)
    (local $res i32)
    (local.set $end (i32.add (local.get $ptr) (i32.shl (local.get $cnt) (i32.const 4))))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $ptr) (local.get $end)))
        (local.set $w0 (i32.load (local.get $ptr)))
        (local.set $op (i32.shr_u (local.get $w0) (i32.const 29)))
        (local.set $id (i32.and (local.get $w0) (i32.const 0x1FFFFFFF)))
        ;; op 0: App (~78% of all batch items!)
        (if (i32.eqz (local.get $op))
          (then
            (local.set $a (i32.load offset=4 (local.get $ptr)))
            (local.set $b (i32.load offset=8 (local.get $ptr)))
            (if (i32.or (i32.ge_u (local.get $a) (i32.const 33554431))
                        (i32.ge_u (local.get $b) (i32.const 33554431)))
              (then (call $set_error (i32.const 12) (i32.const 205) (local.get $a)) (return (i32.const 0)))
            )
            (local.set $a (i32.load offset=0x54000000 (i32.shl (local.get $a) (i32.const 2))))
            (local.set $b (i32.load offset=0x54000000 (i32.shl (local.get $b) (i32.const 2))))
            (if (i32.or (i32.eqz (local.get $a)) (i32.eqz (local.get $b)))
              (then (call $set_error (i32.const 12) (i32.const 206) (local.get $id)) (return (i32.const 0)))
            )
            (local.set $res (call $expr_mk_app_ndj (local.get $a) (local.get $b)))
            (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
            (if (i32.ge_u (local.get $id) (i32.const 33554431))
              (then (call $set_error (i32.const 12) (i32.const 207) (local.get $id)) (return (i32.const 0)))
            )
            (if (i32.gt_u (local.get $id) (global.get $g_ndj_max_ie))
              (then (global.set $g_ndj_max_ie (local.get $id)))
            )
            (i32.store offset=0x54000000 (i32.shl (local.get $id) (i32.const 2)) (local.get $res))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (br $lp)
          )
        )
        ;; op 1 (Lam) / op 2 (Forall)
        (if (i32.le_u (local.get $op) (i32.const 2))
          (then
            (local.set $w1 (i32.load offset=4 (local.get $ptr)))
            (local.set $a (call $ndj_name_get (i32.and (local.get $w1) (i32.const 0x1FFFFFFF))))
            (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
            (local.set $b (call $ndj_expr_get (i32.load offset=8 (local.get $ptr))))
            (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
            (local.set $c (call $ndj_expr_get (i32.load offset=12 (local.get $ptr))))
            (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
            (if (i32.eq (local.get $op) (i32.const 1))
              (then (local.set $res (call $expr_mk_lam (local.get $a) (local.get $b) (local.get $c) (i32.shr_u (local.get $w1) (i32.const 29)))))
              (else (local.set $res (call $expr_mk_forall (local.get $a) (local.get $b) (local.get $c) (i32.shr_u (local.get $w1) (i32.const 29)))))
            )
            (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
            (if (i32.eqz (call $ndj_expr_set (local.get $id) (local.get $res))) (then (return (i32.const 0))))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (br $lp)
          )
        )
        ;; op 3 (NameStr)
        (if (i32.eq (local.get $op) (i32.const 3))
          (then
            (local.set $a (call $ndj_name_get (i32.load offset=4 (local.get $ptr))))
            (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
            (local.set $b (call $str_intern (i32.load offset=8 (local.get $ptr)) (i32.load offset=12 (local.get $ptr))))
            (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
            (local.set $res (call $name_mk_str (local.get $a) (local.get $b)))
            (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
            (if (i32.eqz (call $ndj_name_set (local.get $id) (local.get $res))) (then (return (i32.const 0))))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (br $lp)
          )
        )
        ;; op 4 (NameNum)
        (if (i32.eq (local.get $op) (i32.const 4))
          (then
            (local.set $a (call $ndj_name_get (i32.load offset=4 (local.get $ptr))))
            (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
            (local.set $res (call $name_mk_num (local.get $a) (i32.load offset=8 (local.get $ptr))))
            (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
            (if (i32.eqz (call $ndj_name_set (local.get $id) (local.get $res))) (then (return (i32.const 0))))
            (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
            (br $lp)
          )
        )
        ;; op 5 (Const0: us=[])
        (local.set $a (call $ndj_name_get (i32.load offset=4 (local.get $ptr))))
        (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
        (local.set $res (call $expr_mk_const (local.get $a) (i32.const 0) (i32.const 0)))
        (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
        (if (i32.eqz (call $ndj_expr_set (local.get $id) (local.get $res))) (then (return (i32.const 0))))
        (local.set $ptr (i32.add (local.get $ptr) (i32.const 16)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  (func $par_ndj_const (export "par_ndj_const")
    (param $ie i32) (param $name_in i32) (param $us_ptr i32) (param $us_len i32)
    (result i32)
    (local $name i32)
    (local $us_off i32)
    (local $i i32)
    (local $lv i32)
    (local $res i32)
    (local.set $name (call $ndj_name_get (local.get $name_in)))
    (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
    (local.set $us_off (i32.const 0))
    (if (local.get $us_len)
      (then
        (local.set $us_off (call $aux_alloc (local.get $us_len)))
        (if (i32.eqz (local.get $us_off)) (then (return (i32.const 0))))
        (local.set $i (i32.const 0))
        (block $ul_done
          (loop $ul_lp
            (br_if $ul_done (i32.ge_u (local.get $i) (local.get $us_len)))
            (local.set $lv
              (call $ndj_lvl_get
                (i32.load (i32.add (local.get $us_ptr) (i32.shl (local.get $i) (i32.const 2))))))
            (if (i32.eq (local.get $lv) (i32.const -1)) (then (return (i32.const 0))))
            (i32.store (i32.add (local.get $us_off) (i32.shl (local.get $i) (i32.const 2))) (local.get $lv))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $ul_lp)
          )
        )
      )
    )
    (local.set $res (call $expr_mk_const (local.get $name) (local.get $us_off) (local.get $us_len)))
    (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
    (call $ndj_expr_set (local.get $ie) (local.get $res))
  )

  (func $par_set_phase2_base (export "par_set_phase2_base")
    (global.set $g_par_base_expr_cnt (global.get $g_expr_cnt))
    (global.set $g_par_base_aux_ptr (global.get $g_aux_ptr))
    (global.set $g_decl_mark (global.get $g_expr_cnt))
    ;; Pre-size L2/L3-resident Transient Expr HT to 128 KiB (32,768 slots)
    (global.set $g_trans_ht_mask (i32.const 0x7FFF))
  )

  ;; Iterative DAG-memoized check that every Const (tag 3), Proj (tag 10),
  ;; LitNat (tag 8 -> Nat), and LitStr (tag 9 -> String) in $root refers to a
  ;; declaration with 0 < env_find(name) < $max_decl.
  ;; Prevents circular definitions/proofs and forward references when verifying
  ;; deferred declarations against the full pass-1 Env.
  ;; Uses Subst Cache 0x38000000 with sentinel offset 0xFFFFFFFE.
  (func $par_expr_decls_lt (param $root i32) (param $max_decl i32) (result i32)
    (local $sp_base i32)
    (local $e i32)
    (local $eoff i32)
    (local $caddr i32)
    (local $tag i32)
    (local $name i32)
    (local $d i32)
    (local $nat_d i32)
    (local $str_d i32)
    (if (i32.eqz (local.get $root)) (then (return (i32.const 1))))
    (local.set $sp_base (global.get $g_sp_b))
    (local.set $nat_d (i32.const -1))
    (local.set $str_d (i32.const -1))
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
          (local.set $eoff (i32.shl (local.get $e) (i32.const 5)))
          (local.set $tag (i32.load offset=0x06800000 (local.get $eoff)))
          ;; Fast leaf skip: BVar(0), FVar(1), Sort(2) have no Consts or children
          (br_if $lp (i32.le_u (local.get $tag) (i32.const 2)))
          ;; Dedicated 4 MiB monotonic DAG cache at 0x38400000..0x387FFFF0 (524,288 x 8B: [e, max_decl]).
          ;; Completely isolated from $r2_inst_rev_closed_rec (0x38000000..0x3800FFFF).
          ;; Valid for any future max_decl' >= cached max_decl; zeroed via memory.fill only on $fail.
          (local.set $caddr
            (i32.add
              (i32.const 0x38400000)
              (i32.shl
                (i32.and
                  (i32.mul (local.get $e) (i32.const 0x9E3779B1))
                  (i32.const 0x7FFFF))
                (i32.const 3))))
          (if (i32.and
                (i32.eq (i32.load (local.get $caddr)) (local.get $e))
                (i32.le_u (i32.load offset=4 (local.get $caddr)) (local.get $max_decl)))
            (then (br $lp))
          )
          (i32.store (local.get $caddr) (local.get $e))
          (i32.store offset=4 (local.get $caddr) (local.get $max_decl))
          ;; App (tag 4, most frequent): a = fn, b = arg
          (if (i32.eq (local.get $tag) (i32.const 4))
            (then
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x06800008 (local.get $eoff)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x06800004 (local.get $eoff)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; Const (tag 3): a = name
          (if (i32.eq (local.get $tag) (i32.const 3))
            (then
              (local.set $name (i32.load offset=0x06800004 (local.get $eoff)))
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
          ;; Lam (tag 5) / ForallE (tag 6): b = dom, c = body
          (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
            (then
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x0680000C (local.get $eoff)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x06800008 (local.get $eoff)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; LetE (tag 7): b = ty, c = val, d = body
          (if (i32.eq (local.get $tag) (i32.const 7))
            (then
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x06800010 (local.get $eoff)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x0680000C (local.get $eoff)))) (then (br $fail)))
              (if (i32.eqz (call $chk_spb_push (i32.load offset=0x06800008 (local.get $eoff)))) (then (br $fail)))
              (br $lp)
            )
          )
          ;; LitNat (tag 8): requires Nat declared before $max_decl
          (if (i32.eq (local.get $tag) (i32.const 8))
            (then
              (if (i32.eq (local.get $nat_d) (i32.const -1))
                (then
                  (local.set $name (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x0074614E) (i32.const 0) (i32.const 3)))
                  (local.set $nat_d (call $env_find (local.get $name)))
                )
              )
              (if (i32.or (i32.eqz (local.get $nat_d)) (i32.ge_u (local.get $nat_d) (local.get $max_decl)))
                (then
                  (call $set_error (i32.const 2) (local.get $e) (local.get $max_decl))
                  (br $fail)
                )
              )
              (br $lp)
            )
          )
          ;; LitStr (tag 9): requires String declared before $max_decl
          (if (i32.eq (local.get $tag) (i32.const 9))
            (then
              (if (i32.eq (local.get $str_d) (i32.const -1))
                (then
                  (local.set $name (call $chk_mk_name_u32x2 (i32.const 0) (i32.const 0x69727453) (i32.const 0x0000676E) (i32.const 6)))
                  (local.set $str_d (call $env_find (local.get $name)))
                )
              )
              (if (i32.or (i32.eqz (local.get $str_d)) (i32.ge_u (local.get $str_d) (local.get $max_decl)))
                (then
                  (call $set_error (i32.const 2) (local.get $e) (local.get $max_decl))
                  (br $fail)
                )
              )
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
    ;; Invalidate monotonic cache entries written during failed traversal
    (memory.fill (i32.const 0x38400000) (i32.const 0) (i32.const 0x00400000))
    (global.set $g_sp_b (local.get $sp_base))
    (i32.const 0)
  )

  ;; Register a Def (kind=2), Thm (kind=3), or Opaque (kind=4) in Phase 1
  ;; without running $infer_type / $is_def_eq (deferred to Phase 2 workers).
  ;; Enforces duplicate-name, closedness, lparam uniqueness/scope, and for Def
  ;; enforces strict acyclicity ($par_expr_decls_lt) before env_insert so no
  ;; Phase-1 inductive can ever unfold a circular/forward-referencing Def.
  ;; Returns new decl_id (> 0) on success, 0 on error.
  (func $par_register_decl (export "par_register_decl")
    (param $kind i32)
    (param $name_in i32)
    (param $type_ie i32)
    (param $val_ie i32)
    (param $hints i32)
    (param $lp_ptr i32)
    (param $lp_len i32)
    (result i32)
    (local $name i32)
    (local $type i32)
    (local $val i32)
    (local $lp_off i32)
    (local $i i32)
    (local $nm i32)
    (local $id i32)
    (local $addr i32)

    (local.set $name (call $ndj_name_get (local.get $name_in)))
    (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
    (local.set $type (call $ndj_expr_get (local.get $type_ie)))
    (if (i32.eqz (local.get $type)) (then (return (i32.const 0))))
    (local.set $val (call $ndj_expr_get (local.get $val_ie)))
    (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))

    (local.set $lp_off (i32.const 0))
    (if (local.get $lp_len)
      (then
        (local.set $lp_off (call $aux_alloc (local.get $lp_len)))
        (if (i32.eqz (local.get $lp_off)) (then (return (i32.const 0))))
        (local.set $i (i32.const 0))
        (block $lp_done
          (loop $lp_loop
            (br_if $lp_done (i32.ge_u (local.get $i) (local.get $lp_len)))
            (local.set $nm
              (call $ndj_name_get
                (i32.load (i32.add (local.get $lp_ptr) (i32.shl (local.get $i) (i32.const 2))))))
            (if (i32.eq (local.get $nm) (i32.const -1)) (then (return (i32.const 0))))
            (i32.store
              (i32.add (local.get $lp_off) (i32.shl (local.get $i) (i32.const 2)))
              (local.get $nm))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp_loop)
          )
        )
      )
    )

    ;; Duplicate declaration check
    (if (call $env_find (local.get $name))
      (then
        (call $set_error (i32.const 8) (local.get $name) (i32.const 0))
        (return (i32.const 0))
      )
    )
    ;; Structural checks (closedness & lparam uniqueness are O(1); lparam scope deferred to Phase 2)
    (if (i32.eqz (call $chk_is_closed (local.get $type))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_is_closed (local.get $val))) (then (return (i32.const 0))))
    (if (i32.eqz (call $chk_lparams_unique (local.get $lp_off) (local.get $lp_len))) (then (return (i32.const 0))))

    ;; For Def (kind=2), verify strict declaration-order acyclicity BEFORE env_insert
    ;; so no subsequent Phase-1 inductive can unfold a circular or forward-ref Def.
    ;; Bit 31 of $kind = precheck_acyclic_ok (verified O(1) via live dep_lp[] in C shim).
    (if (i32.eq (local.get $kind) (i32.const 2))
      (then
        (if (i32.eqz (call $par_expr_decls_lt (local.get $type) (global.get $g_decl_cnt)))
          (then (return (i32.const 0)))
        )
        (if (i32.eqz (call $par_expr_decls_lt (local.get $val) (global.get $g_decl_cnt)))
          (then (return (i32.const 0)))
        )
      )
    )
    (local.set $kind (i32.and (local.get $kind) (i32.const 0x7FFFFFFF)))

    (local.set $id (call $chk_decl_alloc))
    (if (i32.eqz (local.get $id)) (then (return (i32.const 0))))
    (local.set $addr (call $chk_decl_addr (local.get $id)))
    (i32.store (local.get $addr) (local.get $kind))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $lp_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $lp_len))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $type))
    (i32.store (i32.add (local.get $addr) (i32.const 20)) (local.get $val))
    (i32.store (i32.add (local.get $addr) (i32.const 24))
      (select (local.get $hints) (i32.const 0) (i32.eq (local.get $kind) (i32.const 2))))

    (if (i32.eqz (call $env_insert (local.get $id))) (then (return (i32.const 0))))
    (if (i32.load (i32.const 0x3C))
      (then
        (i32.store (i32.const 0x3C) (i32.const 0))
        (call $bump_cache_epoch)
      )
    )
    (global.set $g_ndj_decls (i32.add (global.get $g_ndj_decls) (i32.const 1)))
    (local.get $id)
  )

  ;; Verify a deferred Def (kind=2), Thm (kind=3), or Opaque (kind=4) registered
  ;; at $decl_id in Phase 1.
  ;; Returns 1 on success, 0 on error (error code recorded via $set_error).
  (func $par_verify_decl (export "par_verify_decl") (param $decl_id i32) (result i32)
    (call $par_verify_decl_ex (local.get $decl_id) (i32.const 0))
  )

  (func $par_verify_decl_ex (export "par_verify_decl_ex") (param $decl_id i32) (param $skip_flags i32) (result i32)
    (local $addr i32)
    (local $kind i32)
    (local $type i32)
    (local $val i32)
    (local $base i32)
    (local $base_aux i32)
    (local $reclaim_lim i32)
    (local $aux_lim i32)

    (if (i32.or (i32.eqz (local.get $decl_id)) (i32.ge_u (local.get $decl_id) (global.get $g_decl_cnt)))
      (then
        (call $set_error (i32.const 12) (i32.const 295) (local.get $decl_id))
        (return (i32.const 0))
      )
    )
    (local.set $addr (call $chk_decl_addr (local.get $decl_id)))
    (local.set $kind (i32.load (local.get $addr)))
    (local.set $type (i32.load (i32.add (local.get $addr) (i32.const 16))))
    (local.set $val  (i32.load (i32.add (local.get $addr) (i32.const 20))))

    ;; Universe-parameter scope check (skip if pre-verified in Phase 1: bit 0 of $skip_flags)
    (if (i32.eqz (i32.and (local.get $skip_flags) (i32.const 1)))
      (then
        (if (i32.eqz (call $chk_expr_lparams_ok
                       (local.get $type)
                       (i32.load offset=8 (local.get $addr))
                       (i32.load offset=12 (local.get $addr))))
          (then (return (i32.const 0)))
        )
        (if (i32.eqz (call $chk_expr_lparams_ok
                       (local.get $val)
                       (i32.load offset=8 (local.get $addr))
                       (i32.load offset=12 (local.get $addr))))
          (then (return (i32.const 0)))
        )
      )
    )

    ;; For Thm (3) and Opaque (4), verify strict declaration-order acyclicity here
    ;; (Def (2) was already verified in Phase 1 before env_insert; skip if bit 1 of $skip_flags).
    (if (i32.and (i32.ne (local.get $kind) (i32.const 2)) (i32.eqz (i32.and (local.get $skip_flags) (i32.const 2))))
      (then
        (if (i32.eqz (call $par_expr_decls_lt (local.get $type) (local.get $decl_id)))
          (then (return (i32.const 0)))
        )
        (if (i32.eqz (call $par_expr_decls_lt (local.get $val) (local.get $decl_id)))
          (then (return (i32.const 0)))
        )
      )
    )

    ;; Fused type + value verification (peels matching Lam/ForallE prefix ONCE!)
    (if (i32.eqz (call $chk_verify_decl_pair
                   (local.get $val)
                   (local.get $type)
                   (i32.eq (local.get $kind) (i32.const 3))))
      (then (return (i32.const 0)))
    )

    ;; O(1) transient Expr + Aux reclaim:
    ;; Since transient Phase-2 Exprs (>= $g_decl_mark) never enter global Expr HT
    ;; (0x44000000), $expr_reclaim_fast is O(1) (3 instructions!). Reclaiming at
    ;; base + 12,288 (384 KiB Expr Arena) keeps each worker's transient working set
    ;; inside L2 cache and eliminates ~95% of minor page faults!
    (local.set $base (global.get $g_par_base_expr_cnt))
    (local.set $base_aux (global.get $g_par_base_aux_ptr))
    (if (i32.ne (local.get $base) (i32.const 0))
      (then
        (local.set $reclaim_lim
          (i32.add (local.get $base)
            (select (i32.const 1048576) (i32.const 12288)
              (i32.and
                (i32.lt_u (local.get $base) (i32.const 0x02E00000))
                (i32.gt_u (global.get $g_trans_ht_mask) (i32.const 0x7FFF))))))
        (if (i32.lt_u (local.get $base) (i32.const 0x015FFFF0))
          (then
            (if (i32.gt_u (local.get $reclaim_lim) (i32.const 0x015F0000))
              (then (local.set $reclaim_lim (i32.const 0x015F0000)))
            )
          )
          (else
            (if (i32.lt_u (local.get $base) (i32.const 0x026BFFF0))
              (then
                (if (i32.gt_u (local.get $reclaim_lim) (i32.const 0x026B0000))
                  (then (local.set $reclaim_lim (i32.const 0x026B0000)))
                )
              )
              (else
                (if (i32.gt_u (local.get $reclaim_lim) (i32.const 0x03C00000))
                  (then (local.set $reclaim_lim (i32.const 0x03C00000)))
                )
              )
            )
          )
        )
        (local.set $aux_lim
          (i32.add (local.get $base_aux)
            (select (i32.const 0x01000000) (i32.const 0x00200000)
              (i32.gt_u (global.get $g_trans_ht_mask) (i32.const 0x7FFF)))))
        (if (i32.gt_u (local.get $aux_lim) (i32.const 0x61E00000))
          (then (local.set $aux_lim (i32.const 0x61E00000)))
        )
        (if (i32.or
              (i32.and
                (i32.gt_u (global.get $g_expr_cnt) (local.get $reclaim_lim))
                (i32.gt_u (global.get $g_expr_cnt) (local.get $base)))
              (i32.and
                (i32.gt_u (global.get $g_aux_ptr) (local.get $aux_lim))
                (i32.gt_u (global.get $g_aux_ptr) (local.get $base_aux))))
          (then
            (call $expr_reclaim_fast (local.get $base))
            (if (local.get $base_aux)
              (then (call $aux_reclaim (local.get $base_aux)))
            )
          )
        )
      )
    )

    (i32.const 1)
  )
