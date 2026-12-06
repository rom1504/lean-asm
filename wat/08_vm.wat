  ;; ===========================================================================
  ;; 08_vm.wat — Track 5 (Wave 7 Approach B): Lean-to-Bytecode Compiler &
  ;;             br_table Stack VM (Coq vm_compute-style)
  ;; ===========================================================================
  ;; Memory layout inside upper half of Work Stack B (0x3B800000..0x3BFFFFF0, 8 MiB;
  ;; strictly below canary at 0x3BFFFFFC):
  ;;   0x3B800000..0x3BAFFFF0 (3 MiB)   : Bytecode Arena (flat u32 instruction stream)
  ;;   0x3BB00000..0x3BC7FFF0 (1.5 MiB) : VM Value Stack (8B slots: [u32 tag, u32 val])
  ;;   0x3BC80000..0x3BCFFFF0 (512 KiB) : VM Env Stack   (8B slots: [u32 tag, u32 val])
  ;;   0x3BD00000..0x3BE7FFF0 (1.5 MiB) : VM Heap        (closures & ctor tuples)
  ;;   0x3BE80000..0x3BEEFFF0 (448 KiB) : VM Call Frame Stack (32B frames)
  ;;   0x3BEF0000..0x3BEFFFD0 (64 KiB)  : Compiler Spine Scratch + 32B temp str buf
  ;;   0x3BF00000..0x3BFFFFF0 (1 MiB)   : Compiled Def Cache (decl_id -> code_off)
  ;;
  ;; Tagged Value Representation (8 bytes: [u32 tag, u32 payload]):
  ;;   0 = VAL_NAT32    : unboxed unsigned i32 small Nat
  ;;   1 = VAL_NAT_EXPR : LitNat ExprId (arbitrary-precision bignum)
  ;;   2 = VAL_BOOL     : 0 = Bool.false, 1 = Bool.true
  ;;   3 = VAL_CLOS     : heap ptr [code_off, arity, n_captures, lam_expr, caps...]
  ;;   4 = VAL_CTOR     : heap ptr [ctor_const_expr, num_params, num_fields, slots...]
  ;;   5 = VAL_EXPR     : fallback / symbolic ExprId
  ;;
  ;; Bytecode Opcodes (dispatched via single Wasm br_table):
  ;;    0 = OP_HALT
  ;;    1 = OP_PUSH_NAT     <u32 val>
  ;;    2 = OP_PUSH_EXPR    <ExprId>
  ;;    3 = OP_GET_LOCAL    <u32 idx>
  ;;    4 = OP_MAKE_CLOS    <u32 code_off> <u32 n_captures> <u32 arity> <u32 lam_expr>
  ;;    5 = OP_CALL         <u32 nargs>
  ;;    6 = OP_RET
  ;;    7 = OP_CALL_DEF     <u32 decl_id>
  ;;    8 = OP_NAT_ADD
  ;;    9 = OP_NAT_SUB
  ;;   10 = OP_NAT_MUL
  ;;   11 = OP_NAT_DIV
  ;;   12 = OP_NAT_MOD
  ;;   13 = OP_NAT_BEQ
  ;;   14 = OP_NAT_BLE
  ;;   15 = OP_NAT_SUCC
  ;;   16 = OP_NAT_PRED
  ;;   17 = OP_NAT_REC
  ;;   18 = OP_BOOL_SWITCH  <u32 else_off>
  ;;   19 = OP_MAKE_CTOR    <u32 ctor_const_expr> <u32 (num_params<<16)|num_fields>
  ;;   20 = OP_PROJ         <u32 idx>
  ;;   21 = OP_LET_BIND
  ;;   22 = OP_POP
  ;;   23 = OP_JMP          <u32 target_off>
  ;;   24 = OP_PUSH_BOOL    <u32 0|1>
  ;;   25 = OP_END_LET
  ;;   26 = OP_NAT_POW
  ;;   27 = OP_NAT_GCD
  ;;   28 = OP_NAT_LAND
  ;;   29 = OP_NAT_LOR
  ;;   30 = OP_NAT_XOR
  ;;   31 = OP_NAT_SHL
  ;;   32 = OP_NAT_SHR
  ;;   33 = OP_CTOR_SWITCH  <u32 num_rules> (<u32 ctor_name> <u32 branch_off>)...
  ;;   34 = OP_CTOR_BIND    <u32 nfields>
  ;;   35 = OP_SWAP
  ;; ===========================================================================

  ;; VM Globals (all prefixed $vm_ or $g_vm_)
  (global $vm_code_ptr     (mut i32) (i32.const 0x3B800000))
  (global $vm_comp_sp      (mut i32) (i32.const 0x3BEF0000))
  (global $vm_cache_hi     (mut i32) (i32.const 0))
  ;; (Bool.false / Bool.true cached via $r2_get_bool_name in 02_reduce.wat)
  (global $vm_err          (mut i32) (i32.const 0))
  (global $g_vm_epoch      (mut i32) (i32.const 0))

  ;; ---------------------------------------------------------------------------
  ;; Reset VM state (bytecode arena, def cache, cached bool names, epoch)
  ;; ---------------------------------------------------------------------------
  (func $vm_reset (export "vm_reset")
    (local $hi i32)
    (global.set $vm_code_ptr (i32.const 0x3B800000))
    (global.set $vm_comp_sp (i32.const 0x3BEF0000))
    (global.set $vm_err (i32.const 0))
    (global.set $g_vm_epoch (global.get $g_cache_epoch))
    (local.set $hi (global.get $vm_cache_hi))
    (if (i32.gt_u (local.get $hi) (i32.const 0))
      (then
        (if (i32.gt_u (local.get $hi) (i32.const 262139))
          (then (local.set $hi (i32.const 262139)))
        )
        (memory.fill
          (i32.const 0x3BF00000)
          (i32.const 0)
          (i32.shl (i32.add (local.get $hi) (i32.const 1)) (i32.const 2)))
        (global.set $vm_cache_hi (i32.const 0))
      )
    )
  )

  ;; ---------------------------------------------------------------------------

  ;; If $nid is a 1-component Name.str(anonymous, s), return string ptr s, else 0.
  (func $vm_name_root_str (param $nid i32) (result i32)
    (local $addr i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.or (i32.ne (i32.load (local.get $addr)) (i32.const 1))
                (i32.ne (i32.load offset=4 (local.get $addr)) (i32.const 0)))
      (then (return (i32.const 0)))
    )
    (i32.load offset=8 (local.get $addr))
  )

  ;; Match Nat.<op>:
  ;;   1=zero, 2=succ, 3=pred, 4=add, 5=sub, 6=mul, 7=div, 8=mod, 9=beq, 10=ble, 11=rec
  ;;   12=pow, 13=gcd, 14=land, 15=lor, 16=xor, 17=shiftLeft, 18=shiftRight; 0=none
  (func $vm_match_nat_name (param $nid i32) (result i32)
    (local $addr i32)
    (local $s i32)
    (local $len i32)
    (local $w0 i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (local.set $s (call $vm_name_root_str (i32.load offset=4 (local.get $addr))))
    (if (i32.or (i32.eqz (local.get $s))
                (i32.or (i32.ne (i32.load (local.get $s)) (i32.const 3))
                        (i32.ne (i32.and (i32.load offset=4 align=1 (local.get $s)) (i32.const 0xFFFFFF)) (i32.const 0x74614E)))) ;; "Nat"
      (then (return (i32.const 0)))
    )
    (local.set $s (i32.load offset=8 (local.get $addr)))
    (local.set $len (i32.load (local.get $s)))
    (if (i32.eq (local.get $len) (i32.const 3))
      (then
        (local.set $w0 (i32.and (i32.load offset=4 align=1 (local.get $s)) (i32.const 0xFFFFFF)))
        (if (i32.eq (local.get $w0) (i32.const 0x646461)) (then (return (i32.const 4))))  ;; add
        (if (i32.eq (local.get $w0) (i32.const 0x627573)) (then (return (i32.const 5))))  ;; sub
        (if (i32.eq (local.get $w0) (i32.const 0x6C756D)) (then (return (i32.const 6))))  ;; mul
        (if (i32.eq (local.get $w0) (i32.const 0x766964)) (then (return (i32.const 7))))  ;; div
        (if (i32.eq (local.get $w0) (i32.const 0x646F6D)) (then (return (i32.const 8))))  ;; mod
        (if (i32.eq (local.get $w0) (i32.const 0x716562)) (then (return (i32.const 9))))  ;; beq
        (if (i32.eq (local.get $w0) (i32.const 0x656C62)) (then (return (i32.const 10)))) ;; ble
        (if (i32.eq (local.get $w0) (i32.const 0x636572)) (then (return (i32.const 11)))) ;; rec
        (if (i32.eq (local.get $w0) (i32.const 0x776F70)) (then (return (i32.const 12)))) ;; pow
        (if (i32.eq (local.get $w0) (i32.const 0x646367)) (then (return (i32.const 13)))) ;; gcd
        (if (i32.eq (local.get $w0) (i32.const 0x726F6C)) (then (return (i32.const 15)))) ;; lor
        (if (i32.eq (local.get $w0) (i32.const 0x726F78)) (then (return (i32.const 16)))) ;; xor
        (return (i32.const 0))
      )
    )
    (if (i32.eq (local.get $len) (i32.const 4))
      (then
        (local.set $w0 (i32.load offset=4 (local.get $s)))
        (if (i32.eq (local.get $w0) (i32.const 0x6F72657A)) (then (return (i32.const 1))))  ;; zero
        (if (i32.eq (local.get $w0) (i32.const 0x63637573)) (then (return (i32.const 2))))  ;; succ
        (if (i32.eq (local.get $w0) (i32.const 0x64657270)) (then (return (i32.const 3))))  ;; pred
        (if (i32.eq (local.get $w0) (i32.const 0x646E616C)) (then (return (i32.const 14)))) ;; land
        (return (i32.const 0))
      )
    )
    (if (i32.eq (local.get $len) (i32.const 9))
      (then
        (if (i32.and (i64.eq (i64.load offset=4 align=1 (local.get $s)) (i64.const 0x66654C7466696873))
                     (i32.eq (i32.load8_u offset=12 (local.get $s)) (i32.const 116))) ;; "shiftLeft"
          (then (return (i32.const 17)))
        )
        (return (i32.const 0))
      )
    )
    (if (i32.eq (local.get $len) (i32.const 10))
      (then
        (if (i32.and (i64.eq (i64.load offset=4 align=1 (local.get $s)) (i64.const 0x6769527466696873))
                     (i32.eq (i32.load16_u offset=12 align=1 (local.get $s)) (i32.const 0x7468))) ;; "shiftRight"
          (then (return (i32.const 18)))
        )
      )
    )
    (i32.const 0)
  )

  ;; Match Bool.<op>: 1=false, 2=true, 3=rec, 0=none
  (func $vm_match_bool_name (param $nid i32) (result i32)
    (local $addr i32)
    (local $s i32)
    (local $len i32)
    (if (i32.eqz (local.get $nid)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $nid) (i32.const 4))))
    (if (i32.ne (i32.load (local.get $addr)) (i32.const 1)) (then (return (i32.const 0))))
    (local.set $s (call $vm_name_root_str (i32.load offset=4 (local.get $addr))))
    (if (i32.or (i32.eqz (local.get $s))
                (i32.or (i32.ne (i32.load (local.get $s)) (i32.const 4))
                        (i32.ne (i32.load offset=4 (local.get $s)) (i32.const 0x6C6F6F42)))) ;; "Bool"
      (then (return (i32.const 0)))
    )
    (local.set $s (i32.load offset=8 (local.get $addr)))
    (local.set $len (i32.load (local.get $s)))
    (if (i32.and (i32.eq (local.get $len) (i32.const 5))
                 (i32.and (i32.eq (i32.load offset=4 (local.get $s)) (i32.const 0x736C6166))
                          (i32.eq (i32.load8_u offset=8 (local.get $s)) (i32.const 101))))
      (then (return (i32.const 1))) ;; "false"
    )
    (if (i32.and (i32.eq (local.get $len) (i32.const 4))
                 (i32.eq (i32.load offset=4 (local.get $s)) (i32.const 0x65757274)))
      (then (return (i32.const 2))) ;; "true"
    )
    (if (i32.and (i32.eq (local.get $len) (i32.const 3))
                 (i32.eq (i32.and (i32.load offset=4 align=1 (local.get $s)) (i32.const 0xFFFFFF)) (i32.const 0x636572)))
      (then (return (i32.const 3))) ;; "rec"
    )
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Bytecode emitter helpers
  ;; ---------------------------------------------------------------------------
  (func $vm_emit (param $w i32) (result i32)
    (local $p i32)
    (local.set $p (global.get $vm_code_ptr))
    (if (i32.ge_u (local.get $p) (i32.const 0x3BAFFFF0))
      (then
        (global.set $vm_err (i32.const 1))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $p) (local.get $w))
    (global.set $vm_code_ptr (i32.add (local.get $p) (i32.const 4)))
    (local.get $p)
  )

  (func $vm_emit2 (param $w0 i32) (param $w1 i32)
    (local $p i32)
    (local.set $p (global.get $vm_code_ptr))
    (if (i32.ge_u (local.get $p) (i32.const 0x3BAFFFE8))
      (then
        (global.set $vm_err (i32.const 1))
        (return)
      )
    )
    (i32.store (local.get $p) (local.get $w0))
    (i32.store offset=4 (local.get $p) (local.get $w1))
    (global.set $vm_code_ptr (i32.add (local.get $p) (i32.const 8)))
  )

  (func $vm_emit_end_lets (param $n i32)
    (local $i i32)
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
        (drop (call $vm_emit (i32.const 25))) ;; OP_END_LET
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
  )

  ;; Compile remaining args [start_idx .. nargs) at $sp_base and emit OP_CALL 1 for each
  (func $vm_compile_rem_args (param $sp_base i32) (param $start_idx i32) (param $nargs i32) (param $depth i32) (result i32)
    (local $idx i32)
    (local.set $idx (local.get $start_idx))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $idx) (local.get $nargs)))
        (if (i32.eqz (call $vm_compile_node
                       (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $idx) (i32.const 2))))
                       (local.get $depth)))
          (then (return (i32.const 0)))
        )
        (call $vm_emit2 (i32.const 5) (i32.const 1)) ;; OP_CALL 1
        (local.set $idx (i32.add (local.get $idx) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  ;; Compile a closure body with given arity (1 or 2) and emit OP_MAKE_CLOS. Returns 1 on ok, 0 on fail.
  (func $vm_compile_clos (param $body i32) (param $arity i32) (param $lam_expr i32) (param $depth i32) (result i32)
    (local $lbr i32)
    (local $ncap i32)
    (local $patch i32)
    (local $body_off i32)
    (local.set $lbr (call $r2_expr_lbr (local.get $body)))
    (if (i32.gt_u (local.get $lbr) (local.get $arity))
      (then
        (local.set $ncap (i32.sub (local.get $lbr) (local.get $arity)))
        (if (i32.gt_u (local.get $ncap) (local.get $depth))
          (then (local.set $ncap (local.get $depth)))
        )
      )
    )
    (drop (call $vm_emit (i32.const 23))) ;; OP_JMP <after_body>
    (local.set $patch (call $vm_emit (i32.const 0)))
    (local.set $body_off (global.get $vm_code_ptr))
    (if (i32.eqz (call $vm_compile_node (local.get $body) (i32.add (local.get $ncap) (local.get $arity))))
      (then (return (i32.const 0)))
    )
    (drop (call $vm_emit (i32.const 6))) ;; OP_RET
    (i32.store (local.get $patch) (global.get $vm_code_ptr))
    (call $vm_emit2 (i32.const 4) (local.get $body_off)) ;; OP_MAKE_CLOS <body_off> <ncap> <arity> <lam_expr>
    (call $vm_emit2 (local.get $ncap) (local.get $arity))
    (drop (call $vm_emit (local.get $lam_expr)))
    (i32.eqz (global.get $vm_err))
  )

  ;; ---------------------------------------------------------------------------
  ;; Compiler: Lean Expr -> flat stack-machine bytecode
  ;; ---------------------------------------------------------------------------
  ;; Compiles Expr $e at lexical depth $depth into Bytecode Arena.
  ;; Returns 1 on success, 0 on error/unsupported.
  (func $vm_compile_node (param $e i32) (param $depth i32) (result i32)
    (local $tag i32)
    (local $cur i32)
    (local $sp_base i32)
    (local $nargs i32)
    (local $i i32)
    (local $arg i32)
    (local $name i32)
    (local $lvls_len i32)
    (local $nat_k i32)
    (local $bool_k i32)
    (local $decl_id i32)
    (local $daddr i32)
    (local $dkind i32)
    (local $nparams i32)
    (local $nfields i32)
    (local $ntotal i32)
    (local $patch1 i32)
    (local $patch2 i32)
    (local $body i32)
    (local $nbound i32)
    (local $arg_idx i32)
    (local $false_idx i32)
    (local $true_idx i32)
    (local $bdecl i32)
    (local $inst_val i32)
    (local $num_indices i32)
    (local $num_motives i32)
    (local $num_minors i32)
    (local $rules_off i32)
    (local $num_rules i32)
    (local $major_idx i32)
    (local $ind_decl i32)
    (local $switch_base i32)
    (local $end_patches i32)
    (local $r_idx i32)
    (local $r_nfields i32)
    (local $r_minor i32)
    (local $lam_cnt i32)

    (if (i32.or (i32.eqz (local.get $e)) (global.get $vm_err))
      (then (return (i32.const 0)))
    )

    ;; Strip MData wrappers
    (block $mdata_done
      (loop $mdata_lp
        (local.set $tag (call $r2_expr_tag (local.get $e)))
        (br_if $mdata_done (i32.ne (local.get $tag) (i32.const 11)))
        (local.set $e (call $r2_expr_a (local.get $e)))
        (br $mdata_lp)
      )
    )

    ;; 0 = BVar
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then
        (call $vm_emit2 (i32.const 3) (call $r2_expr_a (local.get $e))) ;; OP_GET_LOCAL idx
        (return (i32.eqz (global.get $vm_err)))
      )
    )

    ;; 8 = LitNat
    (if (i32.eq (local.get $tag) (i32.const 8))
      (then
        ;; Fast unboxed u32 if hi == 0 and c == 0
        (if (i32.and (i32.eqz (call $r2_expr_b (local.get $e)))
                     (i32.eqz (call $r2_expr_c (local.get $e))))
          (then
            (call $vm_emit2 (i32.const 1) (call $r2_expr_a (local.get $e))) ;; OP_PUSH_NAT lo
          )
          (else
            (call $vm_emit2 (i32.const 2) (local.get $e)) ;; OP_PUSH_EXPR e (bignum)
          )
        )
        (return (i32.eqz (global.get $vm_err)))
      )
    )

    ;; 7 = LetE (name=a, ty=b, val=c, body=d)
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then
        (if (i32.eqz (call $vm_compile_node (call $r2_expr_c (local.get $e)) (local.get $depth)))
          (then (return (i32.const 0)))
        )
        (drop (call $vm_emit (i32.const 21))) ;; OP_LET_BIND
        (if (i32.eqz (call $vm_compile_node (call $r2_expr_d (local.get $e)) (i32.add (local.get $depth) (i32.const 1))))
          (then (return (i32.const 0)))
        )
        (drop (call $vm_emit (i32.const 25))) ;; OP_END_LET
        (return (i32.eqz (global.get $vm_err)))
      )
    )

    ;; 5 = Lam (name=a, dom=b, body=c, binfo=d)
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then
        (return (call $vm_compile_clos (call $r2_expr_c (local.get $e)) (i32.const 1) (local.get $e) (local.get $depth)))
      )
    )

    ;; 10 = Proj (sname=a, idx=b, expr=c)
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then
        (if (i32.eqz (call $vm_compile_node (call $r2_expr_c (local.get $e)) (local.get $depth)))
          (then (return (i32.const 0)))
        )
        (call $vm_emit2 (i32.const 20) (call $r2_expr_b (local.get $e))) ;; OP_PROJ idx
        (return (i32.eqz (global.get $vm_err)))
      )
    )

    ;; 3 = Const or 4 = App: flatten App spine onto Compiler Spine Scratch
    (if (i32.or (i32.eq (local.get $tag) (i32.const 3))
                (i32.eq (local.get $tag) (i32.const 4)))
      (then
        (local.set $sp_base (global.get $vm_comp_sp))
        (local.set $cur (local.get $e))
        (local.set $nargs (i32.const 0))
        ;; Collect args in reverse onto $vm_comp_sp
        (block $spine_done
          (loop $spine_lp
            (local.set $tag (call $r2_expr_tag (local.get $cur)))
            ;; Strip MData on head
            (if (i32.eq (local.get $tag) (i32.const 11))
              (then
                (local.set $cur (call $r2_expr_a (local.get $cur)))
                (br $spine_lp)
              )
            )
            (br_if $spine_done (i32.ne (local.get $tag) (i32.const 4)))
            (if (i32.ge_u (global.get $vm_comp_sp) (i32.const 0x3BEFFFC0))
              (then
                (global.set $vm_err (i32.const 1))
                (global.set $vm_comp_sp (local.get $sp_base))
                (return (i32.const 0))
              )
            )
            (i32.store (global.get $vm_comp_sp) (call $r2_expr_b (local.get $cur)))
            (global.set $vm_comp_sp (i32.add (global.get $vm_comp_sp) (i32.const 4)))
            (local.set $nargs (i32.add (local.get $nargs) (i32.const 1)))
            (local.set $cur (call $r2_expr_a (local.get $cur)))
            (br $spine_lp)
          )
        )
        ;; Reverse args in-place so sp_base[0] = arg0, sp_base[nargs-1] = last arg
        (if (i32.gt_u (local.get $nargs) (i32.const 1))
          (then
            (local.set $i (i32.const 0))
            (block $rev_done
              (loop $rev_lp
                (br_if $rev_done (i32.ge_u (local.get $i) (i32.shr_u (local.get $nargs) (i32.const 1))))
                (local.set $arg
                  (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))))
                (local.set $patch1
                  (i32.add (local.get $sp_base)
                    (i32.shl (i32.sub (i32.sub (local.get $nargs) (i32.const 1)) (local.get $i)) (i32.const 2))))
                (i32.store
                  (i32.add (local.get $sp_base) (i32.shl (local.get $i) (i32.const 2)))
                  (i32.load (local.get $patch1)))
                (i32.store (local.get $patch1) (local.get $arg))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $rev_lp)
              )
            )
          )
        )

        (block $app_fail
        (block $app_ok
          ;; Case A: Syntactic beta-redex head == Lam (tag 5) with nargs >= 1
          (if (i32.and (i32.eq (local.get $tag) (i32.const 5)) (i32.gt_u (local.get $nargs) (i32.const 0)))
            (then
              (local.set $nbound (i32.const 0))
              (local.set $arg_idx (i32.const 0))
              (block $beta_done
                (loop $beta_lp
                  (br_if $beta_done (i32.ge_u (local.get $arg_idx) (local.get $nargs)))
                  (br_if $beta_done (i32.ne (call $r2_expr_tag (local.get $cur)) (i32.const 5)))
                  (local.set $arg (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $arg_idx) (i32.const 2)))))
                  (if (i32.eqz (call $vm_compile_node (local.get $arg) (i32.add (local.get $depth) (local.get $nbound))))
                    (then (br $app_fail))
                  )
                  (drop (call $vm_emit (i32.const 21))) ;; OP_LET_BIND
                  (local.set $cur (call $r2_expr_c (local.get $cur)))
                  (local.set $nbound (i32.add (local.get $nbound) (i32.const 1)))
                  (local.set $arg_idx (i32.add (local.get $arg_idx) (i32.const 1)))
                  (br $beta_lp)
                )
              )
              (if (i32.eqz (call $vm_compile_node (local.get $cur) (i32.add (local.get $depth) (local.get $nbound))))
                (then (br $app_fail))
              )
              (call $vm_emit_end_lets (local.get $nbound))
              (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (local.get $arg_idx) (local.get $nargs) (local.get $depth)))
                (then (br $app_fail))
              )
              (br $app_ok)
            )
          )

          ;; Case B: Head == Const (tag 3)
          (if (i32.eq (local.get $tag) (i32.const 3))
            (then
              (local.set $name (call $r2_expr_a (local.get $cur)))
              (local.set $lvls_len (call $r2_expr_c (local.get $cur)))
              (local.set $nat_k (call $vm_match_nat_name (local.get $name)))

              ;; B1. Nat.zero (0-level, 0 args)
              (if (i32.and (i32.eq (local.get $nat_k) (i32.const 1))
                           (i32.and (i32.eqz (local.get $lvls_len)) (i32.eqz (local.get $nargs))))
                (then
                  (call $vm_emit2 (i32.const 1) (i32.const 0)) ;; OP_PUSH_NAT 0
                  (br $app_ok)
                )
              )

              ;; B2. Nat.succ (k=2) / Nat.pred (k=3) with nargs >= 1
              (if (i32.and (i32.eqz (local.get $lvls_len))
                           (i32.and (i32.ge_u (local.get $nargs) (i32.const 1))
                                    (i32.or (i32.eq (local.get $nat_k) (i32.const 2))
                                            (i32.eq (local.get $nat_k) (i32.const 3)))))
                (then
                  (if (i32.eqz (call $vm_compile_node (i32.load (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (drop (call $vm_emit (select (i32.const 15) (i32.const 16) (i32.eq (local.get $nat_k) (i32.const 2)))))
                  (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 1) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                  (br $app_ok)
                )
              )

              ;; B3. Binary Nat ops: add(4)->8..ble(10)->14, pow(12)->26..shr(18)->32
              (if (i32.and (i32.eqz (local.get $lvls_len))
                           (i32.and (i32.ge_u (local.get $nargs) (i32.const 2))
                                    (i32.or (i32.and (i32.ge_u (local.get $nat_k) (i32.const 4)) (i32.le_u (local.get $nat_k) (i32.const 10)))
                                            (i32.and (i32.ge_u (local.get $nat_k) (i32.const 12)) (i32.le_u (local.get $nat_k) (i32.const 18))))))
                (then
                  (if (i32.eqz (call $vm_compile_node (i32.load (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (if (i32.eqz (call $vm_compile_node (i32.load offset=4 (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (drop (call $vm_emit
                    (select (i32.add (local.get $nat_k) (i32.const 4))
                            (i32.add (local.get $nat_k) (i32.const 14))
                            (i32.le_u (local.get $nat_k) (i32.const 10)))))
                  (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 2) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                  (br $app_ok)
                )
              )

              ;; B4. Nat.rec (k=11) with nargs >= 4: motive(0), zero(1), succ(2), major(3)
              (if (i32.and (i32.eq (local.get $nat_k) (i32.const 11)) (i32.ge_u (local.get $nargs) (i32.const 4)))
                (then
                  (if (i32.eqz (call $vm_compile_node (i32.load offset=4 (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (local.set $arg (i32.load offset=8 (local.get $sp_base)))
                  (if (i32.and (i32.eq (call $r2_expr_tag (local.get $arg)) (i32.const 5))
                               (i32.eq (call $r2_expr_tag (call $r2_expr_c (local.get $arg))) (i32.const 5)))
                    (then
                      (if (i32.eqz (call $vm_compile_clos (call $r2_expr_c (call $r2_expr_c (local.get $arg))) (i32.const 2) (local.get $arg) (local.get $depth)))
                        (then (br $app_fail))
                      )
                    )
                    (else
                      (if (i32.eqz (call $vm_compile_node (local.get $arg) (local.get $depth))) (then (br $app_fail)))
                    )
                  )
                  (if (i32.eqz (call $vm_compile_node (i32.load offset=12 (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (drop (call $vm_emit (i32.const 17))) ;; OP_NAT_REC
                  (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 4) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                  (br $app_ok)
                )
              )

              ;; B5. Bool.false (1), Bool.true (2), Bool.rec (3)
              (local.set $bool_k (call $vm_match_bool_name (local.get $name)))
              (if (i32.and (i32.eqz (local.get $lvls_len))
                           (i32.and (i32.eqz (local.get $nargs))
                                    (i32.or (i32.eq (local.get $bool_k) (i32.const 1)) (i32.eq (local.get $bool_k) (i32.const 2)))))
                (then
                  (call $vm_emit2 (i32.const 24) (i32.sub (local.get $bool_k) (i32.const 1))) ;; OP_PUSH_BOOL 0|1
                  (br $app_ok)
                )
              )

              (if (i32.and (i32.eq (local.get $bool_k) (i32.const 3)) (i32.ge_u (local.get $nargs) (i32.const 4)))
                (then
                  (local.set $false_idx (i32.const 1))
                  (local.set $true_idx (i32.const 2))
                  (local.set $bdecl (call $env_find (call $r2_get_bool_name (i32.const 0))))
                  (if (local.get $bdecl)
                    (then
                      (if (i32.eq (i32.load offset=24 (call $chk_decl_addr (local.get $bdecl))) (i32.const 1))
                        (then (local.set $false_idx (i32.const 2)) (local.set $true_idx (i32.const 1)))
                      )
                    )
                  )
                  (if (i32.eqz (call $vm_compile_node (i32.load offset=12 (local.get $sp_base)) (local.get $depth))) (then (br $app_fail)))
                  (drop (call $vm_emit (i32.const 18))) ;; OP_BOOL_SWITCH <false_off>
                  (local.set $patch1 (call $vm_emit (i32.const 0)))
                  (if (i32.eqz (call $vm_compile_node (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $true_idx) (i32.const 2)))) (local.get $depth))) (then (br $app_fail)))
                  (drop (call $vm_emit (i32.const 23))) ;; OP_JMP <end_off>
                  (local.set $patch2 (call $vm_emit (i32.const 0)))
                  (i32.store (local.get $patch1) (global.get $vm_code_ptr))
                  (if (i32.eqz (call $vm_compile_node (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $false_idx) (i32.const 2)))) (local.get $depth))) (then (br $app_fail)))
                  (i32.store (local.get $patch2) (global.get $vm_code_ptr))
                  (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 4) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                  (br $app_ok)
                )
              )

              ;; Reject under-applied Nat.* primitives or Bool.rec so we never leave unreduced redexes
              (if (i32.or (i32.ne (local.get $nat_k) (i32.const 0)) (i32.eq (local.get $bool_k) (i32.const 3)))
                (then (br $app_fail))
              )

              ;; B6. Environment lookup: Def (kind=2), Ctor (kind=7), Rec (kind=8), Quot (kind=5)
              (local.set $decl_id (call $env_find (local.get $name)))
              (if (local.get $decl_id)
                (then
                  (local.set $daddr (call $chk_decl_addr (local.get $decl_id)))
                  (local.set $dkind (i32.load (local.get $daddr)))

                  ;; Def (kind == 2) with non-opaque hints (!= 0)
                  (if (i32.and (i32.eq (local.get $dkind) (i32.const 2)) (i32.ne (i32.load offset=24 (local.get $daddr)) (i32.const 0)))
                    (then
                      (if (i32.and (i32.eqz (local.get $lvls_len)) (i32.eqz (i32.load offset=12 (local.get $daddr))))
                        (then (call $vm_emit2 (i32.const 7) (local.get $decl_id)))
                        (else
                          (if (i32.eq (local.get $lvls_len) (i32.load offset=12 (local.get $daddr)))
                            (then
                              (local.set $inst_val
                                (call $expr_subst_levels
                                  (i32.load offset=20 (local.get $daddr))
                                  (i32.load offset=8 (local.get $daddr))
                                  (call $r2_expr_b (local.get $cur))
                                  (local.get $lvls_len)))
                              (if (i32.eqz (call $vm_compile_node (local.get $inst_val) (local.get $depth))) (then (br $app_fail)))
                            )
                            (else (call $vm_emit2 (i32.const 2) (local.get $cur)))
                          )
                        )
                      )
                      (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 0) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                      (br $app_ok)
                    )
                  )

                  ;; Ctor (kind == 7) fully applied -> OP_MAKE_CTOR
                  (if (i32.eq (local.get $dkind) (i32.const 7))
                    (then
                      (local.set $nparams (i32.load offset=28 (local.get $daddr)))
                      (local.set $nfields (i32.load offset=32 (local.get $daddr)))
                      (local.set $ntotal (i32.add (local.get $nparams) (local.get $nfields)))
                      (if (i32.and (i32.ge_u (local.get $nargs) (local.get $ntotal)) (i32.le_u (local.get $ntotal) (i32.const 255)))
                        (then
                          (local.set $arg_idx (i32.const 0))
                          (block $ct_args_done
                            (loop $ct_args_lp
                              (br_if $ct_args_done (i32.ge_u (local.get $arg_idx) (local.get $ntotal)))
                              (if (i32.eqz (call $vm_compile_node (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $arg_idx) (i32.const 2)))) (local.get $depth)))
                                (then (br $app_fail))
                              )
                              (local.set $arg_idx (i32.add (local.get $arg_idx) (i32.const 1)))
                              (br $ct_args_lp)
                            )
                          )
                          (call $vm_emit2 (i32.const 19) (local.get $cur))
                          (drop (call $vm_emit (i32.or (i32.shl (local.get $nparams) (i32.const 16)) (local.get $nfields))))
                          (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (local.get $arg_idx) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
                          (br $app_ok)
                        )
                      )
                    )
                  )

                  ;; Non-recursive Rec (kind == 8): Prod.rec, Option.rec, Sum.rec, & general 1..8-ctor non-rec inductives
                  (if (i32.eq (local.get $dkind) (i32.const 8))
                    (then
                      (local.set $nparams     (i32.load offset=24 (local.get $daddr)))
                      (local.set $num_indices (i32.load offset=28 (local.get $daddr)))
                      (local.set $num_motives (i32.load offset=32 (local.get $daddr)))
                      (local.set $num_minors  (i32.load offset=36 (local.get $daddr)))
                      (local.set $rules_off   (i32.load offset=40 (local.get $daddr)))
                      (local.set $num_rules   (i32.load offset=44 (local.get $daddr)))
                      (local.set $major_idx (i32.add (i32.add (local.get $nparams) (local.get $num_motives)) (i32.add (local.get $num_minors) (local.get $num_indices))))
                      (local.set $ind_decl (call $env_find (i32.load offset=20 (local.get $daddr))))
                      (if (i32.and
                            (i32.and (i32.ne (local.get $ind_decl) (i32.const 0))
                                     (i32.and (i32.eq (i32.load (call $chk_decl_addr (local.get $ind_decl))) (i32.const 6))
                                              (i32.eqz (i32.load offset=40 (call $chk_decl_addr (local.get $ind_decl))))))
                            (i32.and
                              (i32.and (i32.eq (local.get $num_motives) (i32.const 1)) (i32.eq (local.get $num_rules) (local.get $num_minors)))
                              (i32.and (i32.and (i32.ge_u (local.get $num_rules) (i32.const 1)) (i32.le_u (local.get $num_rules) (i32.const 8)))
                                       (i32.gt_u (local.get $nargs) (local.get $major_idx)))))
                        (then
                          (if (i32.eqz (call $vm_compile_node (i32.load (i32.add (local.get $sp_base) (i32.shl (local.get $major_idx) (i32.const 2)))) (local.get $depth)))
                            (then (br $app_fail))
                          )
                          (call $vm_emit2 (i32.const 33) (local.get $num_rules))
                          (local.set $switch_base (global.get $vm_code_ptr))
                          (local.set $r_idx (i32.const 0))
                          (block $sw_hdr_done
                            (loop $sw_hdr_lp
                              (br_if $sw_hdr_done (i32.ge_u (local.get $r_idx) (local.get $num_rules)))
                              (call $vm_emit2 (i32.load (i32.add (local.get $rules_off) (i32.mul (local.get $r_idx) (i32.const 12)))) (i32.const 0))
                              (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                              (br $sw_hdr_lp)
                            )
                          )
                          (local.set $end_patches (global.get $vm_comp_sp))
                          (if (i32.ge_u (i32.add (local.get $end_patches) (i32.shl (local.get $num_rules) (i32.const 2))) (i32.const 0x3BEFFFC0))
                            (then (global.set $vm_err (i32.const 1)) (br $app_fail))
                          )
                          (global.set $vm_comp_sp (i32.add (local.get $end_patches) (i32.shl (local.get $num_rules) (i32.const 2))))
                          (local.set $r_idx (i32.const 0))
                          (block $sw_br_done
                            (loop $sw_br_lp
                              (br_if $sw_br_done (i32.ge_u (local.get $r_idx) (local.get $num_rules)))
                              (i32.store offset=4 (i32.add (local.get $switch_base) (i32.shl (local.get $r_idx) (i32.const 3))) (global.get $vm_code_ptr))
                              (local.set $r_nfields (i32.load offset=4 (i32.add (local.get $rules_off) (i32.mul (local.get $r_idx) (i32.const 12)))))
                              (local.set $r_minor
                                (i32.load (i32.add (local.get $sp_base)
                                  (i32.shl (i32.add (i32.add (local.get $nparams) (i32.const 1)) (local.get $r_idx)) (i32.const 2)))))
                              (if (i32.eqz (local.get $r_nfields))
                                (then
                                  (drop (call $vm_emit (i32.const 22))) ;; OP_POP
                                  (if (i32.eqz (call $vm_compile_node (local.get $r_minor) (local.get $depth))) (then (br $app_fail)))
                                )
                                (else
                                  (local.set $body (local.get $r_minor))
                                  (local.set $lam_cnt (i32.const 0))
                                  (block $lam_chk_done
                                    (loop $lam_chk_lp
                                      (br_if $lam_chk_done (i32.ge_u (local.get $lam_cnt) (local.get $r_nfields)))
                                      (block $lm_done
                                        (loop $lm_lp
                                          (br_if $lm_done (i32.ne (call $r2_expr_tag (local.get $body)) (i32.const 11)))
                                          (local.set $body (call $r2_expr_a (local.get $body)))
                                          (br $lm_lp)
                                        )
                                      )
                                      (br_if $lam_chk_done (i32.ne (call $r2_expr_tag (local.get $body)) (i32.const 5)))
                                      (local.set $body (call $r2_expr_c (local.get $body)))
                                      (local.set $lam_cnt (i32.add (local.get $lam_cnt) (i32.const 1)))
                                      (br $lam_chk_lp)
                                    )
                                  )
                                  (if (i32.eq (local.get $lam_cnt) (local.get $r_nfields))
                                    (then
                                      (call $vm_emit2 (i32.const 34) (local.get $r_nfields)) ;; OP_CTOR_BIND nfields
                                      (if (i32.eqz (call $vm_compile_node (local.get $body) (i32.add (local.get $depth) (local.get $r_nfields)))) (then (br $app_fail)))
                                      (call $vm_emit_end_lets (local.get $r_nfields))
                                    )
                                    (else
                                      (if (i32.eqz (call $r2_expr_lbr (local.get $r_minor)))
                                        (then
                                          (call $vm_emit2 (i32.const 34) (local.get $r_nfields))
                                          (if (i32.eqz (call $vm_compile_node (local.get $r_minor) (local.get $depth))) (then (br $app_fail)))
                                          (local.set $i (i32.const 0))
                                          (block $cf_done
                                            (loop $cf_lp
                                              (br_if $cf_done (i32.ge_u (local.get $i) (local.get $r_nfields)))
                                              (call $vm_emit2 (i32.const 3) (i32.sub (i32.sub (local.get $r_nfields) (i32.const 1)) (local.get $i)))
                                              (call $vm_emit2 (i32.const 5) (i32.const 1))
                                              (local.set $i (i32.add (local.get $i) (i32.const 1)))
                                              (br $cf_lp)
                                            )
                                          )
                                          (call $vm_emit_end_lets (local.get $r_nfields))
                                        )
                                        (else
                                          (if (i32.eq (local.get $r_nfields) (i32.const 1))
                                            (then
                                              (if (i32.eqz (call $vm_compile_node (local.get $r_minor) (local.get $depth))) (then (br $app_fail)))
                                              (drop (call $vm_emit (i32.const 35)))  ;; OP_SWAP
                                              (call $vm_emit2 (i32.const 20) (i32.const 0)) ;; OP_PROJ 0
                                              (call $vm_emit2 (i32.const 5) (i32.const 1))  ;; OP_CALL 1
                                            )
                                            (else (br $app_fail))
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                              (if (i32.lt_u (i32.add (local.get $r_idx) (i32.const 1)) (local.get $num_rules))
                                (then
                                  (drop (call $vm_emit (i32.const 23)))
                                  (i32.store (i32.add (local.get $end_patches) (i32.shl (local.get $r_idx) (i32.const 2))) (call $vm_emit (i32.const 0)))
                                )
                              )
                              (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                              (br $sw_br_lp)
                            )
                          )
                          (local.set $r_idx (i32.const 0))
                          (block $ep_done
                            (loop $ep_lp
                              (br_if $ep_done (i32.ge_u (i32.add (local.get $r_idx) (i32.const 1)) (local.get $num_rules)))
                              (i32.store (i32.load (i32.add (local.get $end_patches) (i32.shl (local.get $r_idx) (i32.const 2)))) (global.get $vm_code_ptr))
                              (local.set $r_idx (i32.add (local.get $r_idx) (i32.const 1)))
                              (br $ep_lp)
                            )
                          )
                          (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.add (local.get $major_idx) (i32.const 1)) (local.get $nargs) (local.get $depth)))
                            (then (br $app_fail))
                          )
                          (br $app_ok)
                        )
                      )
                      (br $app_fail)
                    )
                  )

                  ;; Quot (kind == 5) -> clean fallback so we never leave unreduced Quot.lift/ind
                  (if (i32.eq (local.get $dkind) (i32.const 5)) (then (br $app_fail)))
                )
              )

              ;; B7. Fallback Const (Axiom, Induct, Thm, Opaque, under-applied Ctor, etc.)
              (call $vm_emit2 (i32.const 2) (local.get $cur)) ;; OP_PUSH_EXPR cur
              (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 0) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
              (br $app_ok)
            )
          )

          ;; Case C: General head (BVar, LetE, Proj, etc.) applied to nargs
          (if (i32.eqz (call $vm_compile_node (local.get $cur) (local.get $depth))) (then (br $app_fail)))
          (if (i32.eqz (call $vm_compile_rem_args (local.get $sp_base) (i32.const 0) (local.get $nargs) (local.get $depth))) (then (br $app_fail)))
        ) ;; $app_ok
        (global.set $vm_comp_sp (local.get $sp_base))
        (return (i32.eqz (global.get $vm_err)))
        ) ;; $app_fail
        (global.set $vm_comp_sp (local.get $sp_base))
        (return (i32.const 0))
      )
    )

    ;; Other Expr tags (FVar=1, Sort=2, ForallE=6, LitStr=9): push as symbolic Expr
    (call $vm_emit2 (i32.const 2) (local.get $e))
    (i32.eqz (global.get $vm_err))
  )

  ;; Compile a closed Def body as a callable bytecode function (ends with OP_RET).
  ;; Returns code_off (or 0 on error).
  (func $vm_compile_def (param $decl_id i32) (result i32)
    (local $daddr i32)
    (local $val i32)
    (local $code_off i32)
    (local $saved_ptr i32)
    (if (i32.ge_u (local.get $decl_id) (i32.const 262140))
      (then (return (i32.const 0)))
    )
    (local.set $daddr (call $chk_decl_addr (local.get $decl_id)))
    (local.set $val (i32.load offset=20 (local.get $daddr)))
    (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))
    (local.set $saved_ptr (global.get $vm_code_ptr))
    (local.set $code_off (local.get $saved_ptr))
    (global.set $vm_err (i32.const 0))
    (if (i32.eqz (call $vm_compile_node (local.get $val) (i32.const 0)))
      (then
        (global.set $vm_code_ptr (local.get $saved_ptr))
        (return (i32.const 0))
      )
    )
    (drop (call $vm_emit (i32.const 6))) ;; OP_RET
    (if (global.get $vm_err)
      (then
        (global.set $vm_code_ptr (local.get $saved_ptr))
        (return (i32.const 0))
      )
    )
    ;; Store in Compiled Def Cache
    (i32.store (i32.add (i32.const 0x3BF00000) (i32.shl (local.get $decl_id) (i32.const 2))) (local.get $code_off))
    (if (i32.gt_u (local.get $decl_id) (global.get $vm_cache_hi))
      (then (global.set $vm_cache_hi (local.get $decl_id)))
    )
    (local.get $code_off)
  )

  ;; Exported: compile a top-level closed Expr into bytecode ending in OP_HALT.
  ;; Returns code_off (>= 0x3B800000) on success, or -1 if unsupported / error.
  (func $vm_compile_expr (export "vm_compile_expr") (param $e i32) (result i32)
    (local $code_off i32)
    (if (i32.eqz (local.get $e)) (then (return (i32.const -1))))
    ;; Require closed expression (no loose bvars, no fvars)
    (if (call $r2_expr_lbr (local.get $e)) (then (return (i32.const -1))))
    (if (i32.and (call $r2_expr_flags (local.get $e)) (i32.const 1)) (then (return (i32.const -1))))
    (local.set $code_off (global.get $vm_code_ptr))
    (global.set $vm_err (i32.const 0))
    (global.set $vm_comp_sp (i32.const 0x3BEF0000))
    (if (i32.eqz (call $vm_compile_node (local.get $e) (i32.const 0)))
      (then
        (global.set $vm_code_ptr (local.get $code_off))
        (return (i32.const -1))
      )
    )
    (drop (call $vm_emit (i32.const 0))) ;; OP_HALT
    (if (global.get $vm_err)
      (then
        (global.set $vm_code_ptr (local.get $code_off))
        (return (i32.const -1))
      )
    )
    (local.get $code_off)
  )

  ;; ---------------------------------------------------------------------------
  ;; Value conversion & Quoting helpers
  ;; ---------------------------------------------------------------------------
  ;; Convert a VM Nat value (VAL_NAT32 or VAL_NAT_EXPR) to a LitNat ExprId (0 if not nat)
  (func $vm_val_to_nat_expr (param $tag i32) (param $val i32) (result i32)
    (if (i32.eqz (local.get $tag))
      (then (return (call $expr_mk_lit_nat (local.get $val) (i32.const 0))))
    )
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then (return (local.get $val)))
    )
    (i32.const 0)
  )

  ;; Quote a VM tagged value (tag, val) back to a Lean ExprId
  (func $vm_quote (param $tag i32) (param $val i32) (result i32)
    (local $res i32)
    (local $nparams i32)
    (local $nfields i32)
    (local $ntotal i32)
    (local $i i32)
    (local $slot i32)
    (local $ncap i32)
    (local $lam_e i32)
    (local $sp_save i32)

    ;; 0 = VAL_NAT32
    (if (i32.eqz (local.get $tag))
      (then (return (call $expr_mk_lit_nat (local.get $val) (i32.const 0))))
    )
    ;; 1 = VAL_NAT_EXPR
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then (return (local.get $val)))
    )
    ;; 2 = VAL_BOOL
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then (return (call $expr_mk_const (call $r2_get_bool_name (local.get $val)) (i32.const 0) (i32.const 0))))
    )
    ;; 5 = VAL_EXPR
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (local.get $val)))
    )
    ;; 4 = VAL_CTOR: [ctor_const_expr, num_params, num_fields, slots...]
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $res (i32.load (local.get $val)))
        (local.set $nparams (i32.load offset=4 (local.get $val)))
        (local.set $nfields (i32.load offset=8 (local.get $val)))
        (local.set $ntotal (i32.add (local.get $nparams) (local.get $nfields)))
        (local.set $i (i32.const 0))
        (block $q_done
          (loop $q_lp
            (br_if $q_done (i32.ge_u (local.get $i) (local.get $ntotal)))
            (local.set $slot (i32.add (i32.add (local.get $val) (i32.const 12)) (i32.shl (local.get $i) (i32.const 3))))
            (local.set $res
              (call $expr_mk_app
                (local.get $res)
                (call $vm_quote (i32.load (local.get $slot)) (i32.load offset=4 (local.get $slot)))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $q_lp)
          )
        )
        (return (local.get $res))
      )
    )
    ;; 3 = VAL_CLOS: [code_off, arity, n_captures, lam_expr, captures...]
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (local.set $ncap (i32.load offset=8 (local.get $val)))
        (local.set $lam_e (i32.load offset=12 (local.get $val)))
        (if (i32.eqz (local.get $ncap))
          (then (return (local.get $lam_e)))
        )
        ;; Quote captures into temp scratch at $vm_comp_sp and instantiate
        (local.set $sp_save (global.get $vm_comp_sp))
        (local.set $i (i32.const 0))
        (block $c_done
          (loop $c_lp
            (br_if $c_done (i32.ge_u (local.get $i) (local.get $ncap)))
            (local.set $slot (i32.add (i32.add (local.get $val) (i32.const 16)) (i32.shl (local.get $i) (i32.const 3))))
            (i32.store
              (i32.add (local.get $sp_save) (i32.shl (local.get $i) (i32.const 2)))
              (call $vm_quote (i32.load (local.get $slot)) (i32.load offset=4 (local.get $slot))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $c_lp)
          )
        )
        (global.set $vm_comp_sp (i32.add (local.get $sp_save) (i32.shl (local.get $ncap) (i32.const 2))))
        (local.set $res (call $expr_instantiate_rev (local.get $lam_e) (local.get $sp_save) (local.get $ncap)))
        (global.set $vm_comp_sp (local.get $sp_save))
        (return (local.get $res))
      )
    )
    (i32.const 0)
  )

  ;; Cold bignat fallback for VM binary Nat ops (8..14, 26..32); stores result at [sp-8..sp-4]
  (func $vm_nat_binop_slow (param $op i32) (param $sp i32) (param $t1 i32) (param $v1 i32) (param $t2 i32) (param $v2 i32) (result i32)
    (local $e1 i32)
    (local $e2 i32)
    (local $res i32)
    (local.set $e1 (call $vm_val_to_nat_expr (local.get $t1) (local.get $v1)))
    (local.set $e2 (call $vm_val_to_nat_expr (local.get $t2) (local.get $v2)))
    (if (i32.or (i32.eqz (local.get $e1)) (i32.eqz (local.get $e2))) (then (return (i32.const 0))))
    (if (i32.or (i32.eq (local.get $op) (i32.const 13)) (i32.eq (local.get $op) (i32.const 14)))
      (then
        (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 2)) ;; VAL_BOOL
        (i32.store (i32.sub (local.get $sp) (i32.const 4))
          (if (result i32) (i32.eq (local.get $op) (i32.const 13))
            (then (call $nat_beq (local.get $e1) (local.get $e2)))
            (else (call $nat_ble (local.get $e1) (local.get $e2)))))
        (return (i32.const 1))
      )
    )
    (if (i32.eq (local.get $op) (i32.const 8)) (then (local.set $res (call $nat_add (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 9)) (then (local.set $res (call $nat_sub (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 10)) (then (local.set $res (call $nat_mul (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 11)) (then (local.set $res (call $nat_div (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 12)) (then (local.set $res (call $nat_mod (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 26)) (then (local.set $res (call $nat_pow (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 27)) (then (local.set $res (call $nat_gcd (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 28)) (then (local.set $res (call $nat_land (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 29)) (then (local.set $res (call $nat_lor (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 30)) (then (local.set $res (call $nat_xor (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 31)) (then (local.set $res (call $nat_shift_left (local.get $e1) (local.get $e2)))))
    (if (i32.eq (local.get $op) (i32.const 32)) (then (local.set $res (call $nat_shift_right (local.get $e1) (local.get $e2)))))
    (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
    (if (i32.and (i32.eqz (call $r2_expr_b (local.get $res))) (i32.eqz (call $r2_expr_c (local.get $res))))
      (then
        (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 0))
        (i32.store (i32.sub (local.get $sp) (i32.const 4)) (call $r2_expr_a (local.get $res)))
      )
      (else
        (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 1))
        (i32.store (i32.sub (local.get $sp) (i32.const 4)) (local.get $res))
      )
    )
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Tight br_table Stack VM Execution Engine (with step budget & stack guards)
  ;; ---------------------------------------------------------------------------
  ;; Copy closure captures from $clos onto Env Stack at $ep; return updated $ep.
  (func $vm_push_caps (param $ep i32) (param $clos i32) (result i32)
    (local $bytes i32)
    (local.set $bytes (i32.shl (i32.load offset=8 (local.get $clos)) (i32.const 3)))
    (if (local.get $bytes)
      (then
        (memory.copy (local.get $ep) (i32.add (local.get $clos) (i32.const 16)) (local.get $bytes))
        (local.set $ep (i32.add (local.get $ep) (local.get $bytes)))
      )
    )
    (local.get $ep)
  )

  (func $vm_run_code_budget (param $code_off i32) (param $budget i32) (result i32)
    (local $pc i32)
    (local $sp i32)
    (local $ep i32)
    (local $csp i32)
    (local $hp i32)
    (local $op i32)
    (local $t1 i32)
    (local $v1 i32)
    (local $t2 i32)
    (local $v2 i32)
    (local $t3 i32)
    (local $v3 i32)
    (local $tmp i32)
    (local $tmp2 i32)
    (local $tmp3 i32)
    (local $tmp4 i32)
    (local $prod i64)
    (local $e1 i32)
    (local $e2 i32)
    (local $res i32)

    (if (i32.lt_u (local.get $code_off) (i32.const 0x3B800000))
      (then (return (i32.const 0)))
    )

    ;; Initialize VM hardware-register locals (resets sp/ep/hp/csp every run)
    (local.set $pc  (local.get $code_off))
    (local.set $sp  (i32.const 0x3BB00000))
    (local.set $ep  (i32.const 0x3BC80000))
    (local.set $hp  (i32.const 0x3BD00000))
    (local.set $csp (i32.const 0x3BE80000))

    (block $halt
      (loop $dispatch
        (if (i32.eqz (local.get $budget)) (then (return (i32.const 0))))
        (local.set $budget (i32.sub (local.get $budget) (i32.const 1)))
        (if (i32.or (i32.ge_u (local.get $sp) (i32.const 0x3BC7FFE0))
                    (i32.ge_u (local.get $ep) (i32.const 0x3BCFFFE0)))
          (then (return (i32.const 0)))
        )
        (local.set $op (i32.load (local.get $pc)))
        (local.set $pc (i32.add (local.get $pc) (i32.const 4)))

        (block $op_swap
        (block $op_ctor_bind
        (block $op_ctor_switch
        (block $op_end_let
        (block $op_push_bool
        (block $op_jmp
        (block $op_pop
        (block $op_let_bind
        (block $op_proj
        (block $op_make_ctor
        (block $op_bool_switch
        (block $op_nat_rec
        (block $op_nat_pred
        (block $op_nat_succ
        (block $op_nat_binop
        (block $op_call_def
        (block $op_ret
        (block $op_call
        (block $op_make_clos
        (block $op_get_local
        (block $op_push_expr
        (block $op_push_nat
          (br_table
            $halt           ;;  0 = OP_HALT
            $op_push_nat    ;;  1 = OP_PUSH_NAT
            $op_push_expr   ;;  2 = OP_PUSH_EXPR
            $op_get_local   ;;  3 = OP_GET_LOCAL
            $op_make_clos   ;;  4 = OP_MAKE_CLOS
            $op_call        ;;  5 = OP_CALL
            $op_ret         ;;  6 = OP_RET
            $op_call_def    ;;  7 = OP_CALL_DEF
            $op_nat_binop   ;;  8 = OP_NAT_ADD
            $op_nat_binop   ;;  9 = OP_NAT_SUB
            $op_nat_binop   ;; 10 = OP_NAT_MUL
            $op_nat_binop   ;; 11 = OP_NAT_DIV
            $op_nat_binop   ;; 12 = OP_NAT_MOD
            $op_nat_binop   ;; 13 = OP_NAT_BEQ
            $op_nat_binop   ;; 14 = OP_NAT_BLE
            $op_nat_succ    ;; 15 = OP_NAT_SUCC
            $op_nat_pred    ;; 16 = OP_NAT_PRED
            $op_nat_rec     ;; 17 = OP_NAT_REC
            $op_bool_switch ;; 18 = OP_BOOL_SWITCH
            $op_make_ctor   ;; 19 = OP_MAKE_CTOR
            $op_proj        ;; 20 = OP_PROJ
            $op_let_bind    ;; 21 = OP_LET_BIND
            $op_pop         ;; 22 = OP_POP
            $op_jmp         ;; 23 = OP_JMP
            $op_push_bool   ;; 24 = OP_PUSH_BOOL
            $op_end_let     ;; 25 = OP_END_LET
            $op_nat_binop   ;; 26 = OP_NAT_POW
            $op_nat_binop   ;; 27 = OP_NAT_GCD
            $op_nat_binop   ;; 28 = OP_NAT_LAND
            $op_nat_binop   ;; 29 = OP_NAT_LOR
            $op_nat_binop   ;; 30 = OP_NAT_XOR
            $op_nat_binop   ;; 31 = OP_NAT_SHL
            $op_nat_binop   ;; 32 = OP_NAT_SHR
            $op_ctor_switch ;; 33 = OP_CTOR_SWITCH
            $op_ctor_bind   ;; 34 = OP_CTOR_BIND
            $op_swap        ;; 35 = OP_SWAP
            $halt           ;; default
            (local.get $op)
          )
        ) ;; 1 = OP_PUSH_NAT <u32 val>
          (i32.store (local.get $sp) (i32.const 0))
          (i32.store offset=4 (local.get $sp) (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 2 = OP_PUSH_EXPR <ExprId>
          (local.set $v1 (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          ;; Tag as VAL_NAT_EXPR (1) if LitNat, else VAL_EXPR (5)
          (i32.store (local.get $sp)
            (select (i32.const 1) (i32.const 5) (i32.eq (call $r2_expr_tag (local.get $v1)) (i32.const 8))))
          (i32.store offset=4 (local.get $sp) (local.get $v1))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 3 = OP_GET_LOCAL <u32 idx>
          (local.set $tmp (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $tmp (i32.sub (local.get $ep) (i32.shl (i32.add (local.get $tmp) (i32.const 1)) (i32.const 3))))
          (i64.store (local.get $sp) (i64.load (local.get $tmp)))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 4 = OP_MAKE_CLOS <code_off> <n_captures> <arity> <lam_expr>
          (local.set $tmp  (i32.load (local.get $pc)))
          (local.set $tmp2 (i32.load offset=4 (local.get $pc)))  ;; ncap
          (local.set $tmp3 (i32.load offset=8 (local.get $pc)))  ;; arity
          (local.set $tmp4 (i32.load offset=12 (local.get $pc))) ;; lam_expr
          (local.set $pc (i32.add (local.get $pc) (i32.const 16)))
          ;; Allocate closure on VM Heap: 16 + 8*ncap bytes
          (local.set $v1 (local.get $hp))
          (local.set $hp (i32.add (local.get $hp) (i32.add (i32.const 16) (i32.shl (local.get $tmp2) (i32.const 3)))))
          (if (i32.ge_u (local.get $hp) (i32.const 0x3BE7FFF0)) (then (return (i32.const 0))))
          (i32.store (local.get $v1) (local.get $tmp))
          (i32.store offset=4 (local.get $v1) (local.get $tmp3))
          (i32.store offset=8 (local.get $v1) (local.get $tmp2))
          (i32.store offset=12 (local.get $v1) (local.get $tmp4))
          (if (local.get $tmp2)
            (then
              (local.set $tmp (i32.shl (local.get $tmp2) (i32.const 3)))
              (memory.copy (i32.add (local.get $v1) (i32.const 16)) (i32.sub (local.get $ep) (local.get $tmp)) (local.get $tmp))
            )
          )
          (i32.store (local.get $sp) (i32.const 3)) ;; VAL_CLOS
          (i32.store offset=4 (local.get $sp) (local.get $v1))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 5 = OP_CALL <nargs>
          (local.set $pc (i32.add (local.get $pc) (i32.const 4))) ;; skip nargs (=1)
          (local.set $sp (i32.sub (local.get $sp) (i32.const 16)))
          (local.set $t1 (i32.load (local.get $sp)))
          (local.set $v1 (i32.load offset=4 (local.get $sp)))
          (local.set $t2 (i32.load offset=8 (local.get $sp)))
          (local.set $v2 (i32.load offset=12 (local.get $sp)))
          (if (i32.eq (local.get $t1) (i32.const 3)) ;; VAL_CLOS
            (then
              (if (i32.ge_u (local.get $csp) (i32.const 0x3BEEFFE0)) (then (return (i32.const 0))))
              (i32.store (local.get $csp) (i32.const 0)) ;; kind = NORMAL_CALL
              (i32.store offset=4 (local.get $csp) (local.get $pc))
              (i32.store offset=8 (local.get $csp) (local.get $ep))
              (local.set $csp (i32.add (local.get $csp) (i32.const 32)))
              (local.set $ep (call $vm_push_caps (local.get $ep) (local.get $v1)))
              (i32.store (local.get $ep) (local.get $t2))
              (i32.store offset=4 (local.get $ep) (local.get $v2))
              (local.set $ep (i32.add (local.get $ep) (i32.const 8)))
              (local.set $pc (i32.load (local.get $v1)))
              (br $dispatch)
            )
          )
          ;; Symbolic fallback: quote fn and arg, build App
          (local.set $e1 (call $vm_quote (local.get $t1) (local.get $v1)))
          (local.set $e2 (call $vm_quote (local.get $t2) (local.get $v2)))
          (i32.store (local.get $sp) (i32.const 5))
          (i32.store offset=4 (local.get $sp) (call $expr_mk_app (local.get $e1) (local.get $e2)))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 6 = OP_RET
          (if (i32.le_u (local.get $csp) (i32.const 0x3BE80000)) (then (br $halt)))
          (local.set $tmp (i32.sub (local.get $csp) (i32.const 32)))
          (local.set $tmp2 (i32.load (local.get $tmp))) ;; frame.kind
          (local.set $ep (i32.load offset=8 (local.get $tmp)))

          ;; Fast path: kind == 0 (NORMAL_CALL)
          (if (i32.eqz (local.get $tmp2))
            (then
              (local.set $pc  (i32.load offset=4 (local.get $tmp)))
              (local.set $csp (local.get $tmp))
              (br $dispatch)
            )
          )

          ;; Fast path: kind == 3 (NAT_REC_FAST_NEXT — 2-arg uncurried step, ZERO alloc!)
          (if (i32.eq (local.get $tmp2) (i32.const 3))
            (then
              (local.set $tmp3 (i32.add (i32.load offset=16 (local.get $tmp)) (i32.const 1))) ;; i + 1
              (if (i32.ge_u (local.get $tmp3) (i32.load offset=20 (local.get $tmp)))
                (then
                  (local.set $pc  (i32.load offset=4 (local.get $tmp)))
                  (local.set $csp (local.get $tmp))
                  (br $dispatch)
                )
              )
              (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
              (local.set $t2 (i32.load (local.get $sp)))
              (local.set $v2 (i32.load offset=4 (local.get $sp)))
              (i32.store offset=16 (local.get $tmp) (local.get $tmp3))
              (local.set $v1 (i32.load offset=12 (local.get $tmp))) ;; s_clos ptr
              (local.set $ep (call $vm_push_caps (local.get $ep) (local.get $v1)))
              (i32.store (local.get $ep) (i32.const 0))
              (i32.store offset=4 (local.get $ep) (local.get $tmp3))
              (i32.store offset=8 (local.get $ep) (local.get $t2))
              (i32.store offset=12 (local.get $ep) (local.get $v2))
              (local.set $ep (i32.add (local.get $ep) (i32.const 16)))
              (local.set $pc (i32.load (local.get $v1)))
              (br $dispatch)
            )
          )

          ;; General curried Nat.rec phase 1: kind == 1 (NAT_REC_APPLY_IH)
          (if (i32.eq (local.get $tmp2) (i32.const 1))
            (then
              (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
              (if (i32.ne (i32.load (local.get $sp)) (i32.const 3)) (then (return (i32.const 0))))
              (local.set $v1 (i32.load offset=4 (local.get $sp)))
              (i32.store (local.get $tmp) (i32.const 2)) ;; kind = NAT_REC_NEXT
              (local.set $ep (call $vm_push_caps (local.get $ep) (local.get $v1)))
              (i64.store (local.get $ep) (i64.load offset=24 (local.get $tmp)))
              (local.set $ep (i32.add (local.get $ep) (i32.const 8)))
              (local.set $pc (i32.load (local.get $v1)))
              (br $dispatch)
            )
          )

          ;; General curried Nat.rec phase 2: kind == 2 (NAT_REC_NEXT)
          (local.set $tmp3 (i32.add (i32.load offset=16 (local.get $tmp)) (i32.const 1)))
          (if (i32.ge_u (local.get $tmp3) (i32.load offset=20 (local.get $tmp)))
            (then
              (local.set $pc  (i32.load offset=4 (local.get $tmp)))
              (local.set $csp (local.get $tmp))
              (br $dispatch)
            )
          )
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (i64.store offset=24 (local.get $tmp) (i64.load (local.get $sp)))
          (i32.store offset=16 (local.get $tmp) (local.get $tmp3))
          (i32.store (local.get $tmp) (i32.const 1)) ;; kind = NAT_REC_APPLY_IH
          (local.set $v1 (i32.load offset=12 (local.get $tmp)))
          (local.set $ep (call $vm_push_caps (local.get $ep) (local.get $v1)))
          (i32.store (local.get $ep) (i32.const 0))
          (i32.store offset=4 (local.get $ep) (local.get $tmp3))
          (local.set $ep (i32.add (local.get $ep) (i32.const 8)))
          (local.set $pc (i32.load (local.get $v1)))
          (br $dispatch)

        ) ;; 7 = OP_CALL_DEF <decl_id>
          (local.set $tmp (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $tmp2 (i32.load (i32.add (i32.const 0x3BF00000) (i32.shl (local.get $tmp) (i32.const 2)))))
          (if (i32.eqz (local.get $tmp2))
            (then
              (local.set $tmp2 (call $vm_compile_def (local.get $tmp)))
              (if (i32.eqz (local.get $tmp2)) (then (return (i32.const 0))))
            )
          )
          (if (i32.ge_u (local.get $csp) (i32.const 0x3BEEFFE0)) (then (return (i32.const 0))))
          (i32.store (local.get $csp) (i32.const 0))
          (i32.store offset=4 (local.get $csp) (local.get $pc))
          (i32.store offset=8 (local.get $csp) (local.get $ep))
          (local.set $csp (i32.add (local.get $csp) (i32.const 32)))
          (local.set $pc (local.get $tmp2))
          (br $dispatch)

        ) ;; 8..14 & 26..32 = Unified Nat binops (fast u32 path + shared $vm_nat_binop_slow)
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (local.set $t2 (i32.load (local.get $sp)))
          (local.set $v2 (i32.load offset=4 (local.get $sp)))
          (local.set $t1 (i32.load (i32.sub (local.get $sp) (i32.const 8))))
          (local.set $v1 (i32.load (i32.sub (local.get $sp) (i32.const 4))))
          (if (i32.and (i32.eqz (i32.or (local.get $t1) (local.get $t2))) (i32.ne (local.get $op) (i32.const 26)))
            (then
              (block $bin_slow
                (if (i32.eq (local.get $op) (i32.const 8)) ;; ADD
                  (then
                    (local.set $tmp (i32.add (local.get $v1) (local.get $v2)))
                    (if (i32.lt_u (local.get $tmp) (local.get $v1))
                      (then
                        (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 1))
                        (i32.store (i32.sub (local.get $sp) (i32.const 4)) (call $expr_mk_lit_nat (local.get $tmp) (i32.const 1)))
                      )
                      (else (i32.store (i32.sub (local.get $sp) (i32.const 4)) (local.get $tmp)))
                    )
                    (br $dispatch)
                  )
                )
                (if (i32.eq (local.get $op) (i32.const 9)) ;; SUB
                  (then
                    (i32.store (i32.sub (local.get $sp) (i32.const 4))
                      (select (i32.sub (local.get $v1) (local.get $v2)) (i32.const 0) (i32.ge_u (local.get $v1) (local.get $v2))))
                    (br $dispatch)
                  )
                )
                (if (i32.or (i32.eq (local.get $op) (i32.const 10)) (i32.eq (local.get $op) (i32.const 31))) ;; MUL / SHL
                  (then
                    (if (i32.eq (local.get $op) (i32.const 10))
                      (then (local.set $prod (i64.mul (i64.extend_i32_u (local.get $v1)) (i64.extend_i32_u (local.get $v2)))))
                      (else
                        (br_if $bin_slow (i32.ge_u (local.get $v2) (i32.const 32)))
                        (local.set $prod (i64.shl (i64.extend_i32_u (local.get $v1)) (i64.extend_i32_u (local.get $v2))))
                      )
                    )
                    (local.set $tmp (i32.wrap_i64 (i64.shr_u (local.get $prod) (i64.const 32))))
                    (if (local.get $tmp)
                      (then
                        (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 1))
                        (i32.store (i32.sub (local.get $sp) (i32.const 4)) (call $expr_mk_lit_nat (i32.wrap_i64 (local.get $prod)) (local.get $tmp)))
                      )
                      (else (i32.store (i32.sub (local.get $sp) (i32.const 4)) (i32.wrap_i64 (local.get $prod))))
                    )
                    (br $dispatch)
                  )
                )
                (if (i32.or (i32.eq (local.get $op) (i32.const 13)) (i32.eq (local.get $op) (i32.const 14))) ;; BEQ / BLE
                  (then
                    (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 2))
                    (i32.store (i32.sub (local.get $sp) (i32.const 4))
                      (if (result i32) (i32.eq (local.get $op) (i32.const 13))
                        (then (i32.eq (local.get $v1) (local.get $v2)))
                        (else (i32.le_u (local.get $v1) (local.get $v2)))))
                    (br $dispatch)
                  )
                )
                (if (i32.eq (local.get $op) (i32.const 11)) ;; DIV
                  (then
                    (i32.store (i32.sub (local.get $sp) (i32.const 4))
                      (if (result i32) (i32.eqz (local.get $v2)) (then (i32.const 0)) (else (i32.div_u (local.get $v1) (local.get $v2)))))
                    (br $dispatch)
                  )
                )
                (if (i32.eq (local.get $op) (i32.const 12)) ;; MOD
                  (then
                    (i32.store (i32.sub (local.get $sp) (i32.const 4))
                      (if (result i32) (i32.eqz (local.get $v2)) (then (local.get $v1)) (else (i32.rem_u (local.get $v1) (local.get $v2)))))
                    (br $dispatch)
                  )
                )
                (if (i32.eq (local.get $op) (i32.const 27)) ;; GCD
                  (then
                    (block $gcd_done
                      (loop $gcd_lp
                        (br_if $gcd_done (i32.eqz (local.get $v2)))
                        (local.set $tmp (i32.rem_u (local.get $v1) (local.get $v2)))
                        (local.set $v1 (local.get $v2))
                        (local.set $v2 (local.get $tmp))
                        (br $gcd_lp)
                      )
                    )
                    (i32.store (i32.sub (local.get $sp) (i32.const 4)) (local.get $v1))
                    (br $dispatch)
                  )
                )
                ;; 28=LAND, 29=LOR, 30=XOR, 32=SHR
                (i32.store (i32.sub (local.get $sp) (i32.const 4))
                  (if (result i32) (i32.eq (local.get $op) (i32.const 28)) (then (i32.and (local.get $v1) (local.get $v2)))
                  (else (if (result i32) (i32.eq (local.get $op) (i32.const 29)) (then (i32.or (local.get $v1) (local.get $v2)))
                  (else (if (result i32) (i32.eq (local.get $op) (i32.const 30)) (then (i32.xor (local.get $v1) (local.get $v2)))
                  (else (select (i32.const 0) (i32.shr_u (local.get $v1) (local.get $v2)) (i32.ge_u (local.get $v2) (i32.const 32))))))))))
                (br $dispatch)
              )
            )
          )
          (if (i32.eqz (call $vm_nat_binop_slow (local.get $op) (local.get $sp) (local.get $t1) (local.get $v1) (local.get $t2) (local.get $v2))) (then (return (i32.const 0))))
          (br $dispatch)

        ) ;; 15 = OP_NAT_SUCC
          (local.set $t1 (i32.load (i32.sub (local.get $sp) (i32.const 8))))
          (local.set $v1 (i32.load (i32.sub (local.get $sp) (i32.const 4))))
          (if (i32.and (i32.eqz (local.get $t1)) (i32.ne (local.get $v1) (i32.const 0xFFFFFFFF)))
            (then
              (i32.store (i32.sub (local.get $sp) (i32.const 4)) (i32.add (local.get $v1) (i32.const 1)))
              (br $dispatch)
            )
          )
          (local.set $e1 (call $vm_val_to_nat_expr (local.get $t1) (local.get $v1)))
          (if (i32.eqz (local.get $e1)) (then (return (i32.const 0))))
          (local.set $res (call $nat_succ (local.get $e1)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 1))
          (i32.store (i32.sub (local.get $sp) (i32.const 4)) (local.get $res))
          (br $dispatch)

        ) ;; 16 = OP_NAT_PRED
          (local.set $t1 (i32.load (i32.sub (local.get $sp) (i32.const 8))))
          (local.set $v1 (i32.load (i32.sub (local.get $sp) (i32.const 4))))
          (if (i32.eqz (local.get $t1))
            (then
              (if (local.get $v1)
                (then (i32.store (i32.sub (local.get $sp) (i32.const 4)) (i32.sub (local.get $v1) (i32.const 1))))
              )
              (br $dispatch)
            )
          )
          (local.set $e1 (call $vm_val_to_nat_expr (local.get $t1) (local.get $v1)))
          (if (i32.eqz (local.get $e1)) (then (return (i32.const 0))))
          (local.set $res (call $nat_pred (local.get $e1)))
          (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
          (if (i32.and (i32.eqz (call $r2_expr_b (local.get $res))) (i32.eqz (call $r2_expr_c (local.get $res))))
            (then
              (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 0))
              (i32.store (i32.sub (local.get $sp) (i32.const 4)) (call $r2_expr_a (local.get $res)))
            )
            (else
              (i32.store (i32.sub (local.get $sp) (i32.const 8)) (i32.const 1))
              (i32.store (i32.sub (local.get $sp) (i32.const 4)) (local.get $res))
            )
          )
          (br $dispatch)

        ) ;; 17 = OP_NAT_REC  (stack: [..., z_val, s_clos, major_nat])
          (local.set $sp (i32.sub (local.get $sp) (i32.const 24)))
          (local.set $t1 (i32.load (local.get $sp)))
          (local.set $v1 (i32.load offset=4 (local.get $sp)))
          (local.set $t2 (i32.load offset=8 (local.get $sp)))
          (local.set $v2 (i32.load offset=12 (local.get $sp)))
          (local.set $t3 (i32.load offset=16 (local.get $sp)))
          (local.set $v3 (i32.load offset=20 (local.get $sp)))
          (if (i32.eq (local.get $t3) (i32.const 1))
            (then
              (if (i32.or (call $r2_expr_b (local.get $v3)) (call $r2_expr_c (local.get $v3))) (then (return (i32.const 0))))
              (local.set $v3 (call $r2_expr_a (local.get $v3)))
            )
            (else (if (i32.ne (local.get $t3) (i32.const 0)) (then (return (i32.const 0)))))
          )
          (if (i32.eqz (local.get $v3))
            (then
              (i32.store (local.get $sp) (local.get $t1))
              (i32.store offset=4 (local.get $sp) (local.get $v1))
              (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
              (br $dispatch)
            )
          )
          (if (i32.ne (local.get $t2) (i32.const 3)) (then (return (i32.const 0))))
          (if (i32.ge_u (local.get $csp) (i32.const 0x3BEEFFE0)) (then (return (i32.const 0))))
          (i32.store offset=4  (local.get $csp) (local.get $pc))
          (i32.store offset=8  (local.get $csp) (local.get $ep))
          (i32.store offset=12 (local.get $csp) (local.get $v2)) ;; s_clos
          (i32.store offset=16 (local.get $csp) (i32.const 0))   ;; i = 0
          (i32.store offset=20 (local.get $csp) (local.get $v3)) ;; N
          (local.set $ep (call $vm_push_caps (local.get $ep) (local.get $v2)))
          (if (i32.eq (i32.load offset=4 (local.get $v2)) (i32.const 2))
            (then
              (i32.store (local.get $csp) (i32.const 3)) ;; kind = NAT_REC_FAST_NEXT
              (local.set $csp (i32.add (local.get $csp) (i32.const 32)))
              (i64.store (local.get $ep) (i64.const 0))
              (i32.store offset=8 (local.get $ep) (local.get $t1))
              (i32.store offset=12 (local.get $ep) (local.get $v1))
              (local.set $ep (i32.add (local.get $ep) (i32.const 16)))
            )
            (else
              (i32.store (local.get $csp) (i32.const 1)) ;; kind = NAT_REC_APPLY_IH
              (i32.store offset=24 (local.get $csp) (local.get $t1))
              (i32.store offset=28 (local.get $csp) (local.get $v1))
              (local.set $csp (i32.add (local.get $csp) (i32.const 32)))
              (i64.store (local.get $ep) (i64.const 0))
              (local.set $ep (i32.add (local.get $ep) (i32.const 8)))
            )
          )
          (local.set $pc (i32.load (local.get $v2)))
          (br $dispatch)

        ) ;; 18 = OP_BOOL_SWITCH <else_off>
          (local.set $tmp (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (local.set $t1 (i32.load (local.get $sp)))
          (local.set $v1 (i32.load offset=4 (local.get $sp)))
          (if (i32.ne (local.get $t1) (i32.const 2)) (then (return (i32.const 0))))
          (if (i32.eqz (local.get $v1)) (then (local.set $pc (local.get $tmp))))
          (br $dispatch)

        ) ;; 19 = OP_MAKE_CTOR <ctor_const_expr> <(nparams<<16)|nfields>
          (local.set $tmp  (i32.load (local.get $pc)))
          (local.set $tmp2 (i32.load offset=4 (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 8)))
          (local.set $tmp3 (i32.shr_u (local.get $tmp2) (i32.const 16)))       ;; nparams
          (local.set $tmp4 (i32.and (local.get $tmp2) (i32.const 0xFFFF)))     ;; nfields
          (local.set $tmp2 (i32.shl (i32.add (local.get $tmp3) (local.get $tmp4)) (i32.const 3))) ;; bytes
          (local.set $sp (i32.sub (local.get $sp) (local.get $tmp2)))
          (local.set $v1 (local.get $hp))
          (local.set $hp (i32.add (local.get $hp) (i32.add (i32.const 12) (local.get $tmp2))))
          (if (i32.ge_u (local.get $hp) (i32.const 0x3BE7FFF0)) (then (return (i32.const 0))))
          (i32.store (local.get $v1) (local.get $tmp))
          (i32.store offset=4 (local.get $v1) (local.get $tmp3))
          (i32.store offset=8 (local.get $v1) (local.get $tmp4))
          (if (local.get $tmp2)
            (then (memory.copy (i32.add (local.get $v1) (i32.const 12)) (local.get $sp) (local.get $tmp2)))
          )
          (i32.store (local.get $sp) (i32.const 4)) ;; VAL_CTOR
          (i32.store offset=4 (local.get $sp) (local.get $v1))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 20 = OP_PROJ <idx>
          (local.set $tmp (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $t1 (i32.load (i32.sub (local.get $sp) (i32.const 8))))
          (local.set $v1 (i32.load (i32.sub (local.get $sp) (i32.const 4))))
          (if (i32.ne (local.get $t1) (i32.const 4)) (then (return (i32.const 0))))
          (local.set $tmp2 (i32.load offset=4 (local.get $v1))) ;; nparams
          (local.set $tmp3
            (i32.add (i32.add (local.get $v1) (i32.const 12))
                     (i32.shl (i32.add (local.get $tmp2) (local.get $tmp)) (i32.const 3))))
          (i64.store (i32.sub (local.get $sp) (i32.const 8)) (i64.load (local.get $tmp3)))
          (br $dispatch)

        ) ;; 21 = OP_LET_BIND
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (i64.store (local.get $ep) (i64.load (local.get $sp)))
          (local.set $ep (i32.add (local.get $ep) (i32.const 8)))
          (br $dispatch)

        ) ;; 22 = OP_POP
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 23 = OP_JMP <target_off>
          (local.set $pc (i32.load (local.get $pc)))
          (br $dispatch)

        ) ;; 24 = OP_PUSH_BOOL <0|1>
          (i32.store (local.get $sp) (i32.const 2))
          (i32.store offset=4 (local.get $sp) (i32.load (local.get $pc)))
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $sp (i32.add (local.get $sp) (i32.const 8)))
          (br $dispatch)

        ) ;; 25 = OP_END_LET
          (local.set $ep (i32.sub (local.get $ep) (i32.const 8)))
          (br $dispatch)

        ) ;; 33 = OP_CTOR_SWITCH <num_rules> (<ctor_name> <branch_off>)...
          (local.set $tmp (i32.load (local.get $pc))) ;; num_rules
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          ;; Peek major on top of Value Stack (do not pop yet)
          (local.set $t1 (i32.load (i32.sub (local.get $sp) (i32.const 8))))
          (local.set $v1 (i32.load (i32.sub (local.get $sp) (i32.const 4))))
          (if (i32.ne (local.get $t1) (i32.const 4)) (then (return (i32.const 0)))) ;; must be VAL_CTOR
          (local.set $tmp2 (call $r2_expr_a (i32.load (local.get $v1)))) ;; major ctor NameId
          (local.set $tmp3 (i32.const 0)) ;; r = 0
          (block $cs_miss
            (loop $cs_lp
              (br_if $cs_miss (i32.ge_u (local.get $tmp3) (local.get $tmp)))
              (local.set $tmp4 (i32.add (local.get $pc) (i32.shl (local.get $tmp3) (i32.const 3))))
              (if (i32.eq (i32.load (local.get $tmp4)) (local.get $tmp2))
                (then
                  (local.set $pc (i32.load offset=4 (local.get $tmp4)))
                  (br $dispatch)
                )
              )
              (local.set $tmp3 (i32.add (local.get $tmp3) (i32.const 1)))
              (br $cs_lp)
            )
          )
          (return (i32.const 0))

        ) ;; 34 = OP_CTOR_BIND <nfields>
          (local.set $tmp (i32.load (local.get $pc))) ;; nfields
          (local.set $pc (i32.add (local.get $pc) (i32.const 4)))
          (local.set $sp (i32.sub (local.get $sp) (i32.const 8)))
          (local.set $t1 (i32.load (local.get $sp)))
          (local.set $v1 (i32.load offset=4 (local.get $sp)))
          (if (i32.ne (local.get $t1) (i32.const 4)) (then (return (i32.const 0))))
          (if (i32.ne (i32.load offset=8 (local.get $v1)) (local.get $tmp))
            (then (return (i32.const 0)))
          )
          (local.set $tmp2 (i32.load offset=4 (local.get $v1))) ;; nparams
          (local.set $tmp3 (i32.shl (local.get $tmp) (i32.const 3))) ;; bytes = nfields * 8
          (if (i32.ge_u (i32.add (local.get $ep) (local.get $tmp3)) (i32.const 0x3BCFFFE0))
            (then (return (i32.const 0)))
          )
          (memory.copy
            (local.get $ep)
            (i32.add (i32.add (local.get $v1) (i32.const 12)) (i32.shl (local.get $tmp2) (i32.const 3)))
            (local.get $tmp3))
          (local.set $ep (i32.add (local.get $ep) (local.get $tmp3)))
          (br $dispatch)

        ) ;; 35 = OP_SWAP
          (local.set $prod (i64.load (i32.sub (local.get $sp) (i32.const 8))))
          (i64.store (i32.sub (local.get $sp) (i32.const 8)) (i64.load (i32.sub (local.get $sp) (i32.const 16))))
          (i64.store (i32.sub (local.get $sp) (i32.const 16)) (local.get $prod))
          (br $dispatch)
      ) ;; loop $dispatch
    ) ;; block $halt

    ;; Must have at least 1 value on Value Stack
    (if (i32.le_u (local.get $sp) (i32.const 0x3BB00000))
      (then (return (i32.const 0)))
    )
    (call $vm_quote
      (i32.load (i32.sub (local.get $sp) (i32.const 8)))
      (i32.load (i32.sub (local.get $sp) (i32.const 4))))
  )

  ;; Exported: run pre-compiled bytecode with large default budget
  (func $vm_run_code (export "vm_run_code") (param $code_off i32) (result i32)
    (call $vm_run_code_budget (local.get $code_off) (i32.const 0x7FFFFFFF))
  )

  ;; ---------------------------------------------------------------------------
  ;; Exported: safe, zero-side-effect live fast-path for $whnf_eval on closed
  ;; Nat.rec applications (and any closed VM-supported expression).
  ;; Returns quoted ExprId on success, or 0 for clean fallback to $whnf_eval.
  ;; ---------------------------------------------------------------------------
  (func $vm_try_eval_nat_rec (export "vm_try_eval_nat_rec") (param $e i32) (result i32)
    (local $saved_code_ptr i32)
    (local $after_compile_ptr i32)
    (local $code_off i32)
    (local $res i32)
    ;; 1. Must be non-null and strictly closed (loose_bvar_range == 0 && (flags & 1) == 0)
    (if (i32.eqz (local.get $e)) (then (return (i32.const 0))))
    (if (call $r2_expr_lbr (local.get $e)) (then (return (i32.const 0))))
    (if (i32.and (call $r2_expr_flags (local.get $e)) (i32.const 1)) (then (return (i32.const 0))))
    ;; 2. Auto-reset VM if cache epoch changed or Bytecode Arena > 2.5 MiB full
    ;;    (otherwise keeps Compiled Def Cache warm!)
    (if (i32.or (i32.ne (global.get $g_vm_epoch) (global.get $g_cache_epoch))
                (i32.ge_u (global.get $vm_code_ptr) (i32.const 0x3BA80000)))
      (then (call $vm_reset))
    )
    ;; 3. Compile $e into Bytecode Arena
    (local.set $saved_code_ptr (global.get $vm_code_ptr))
    (local.set $code_off (call $vm_compile_expr (local.get $e)))
    (if (i32.eq (local.get $code_off) (i32.const -1))
      (then
        (global.set $vm_err (i32.const 0))
        (return (i32.const 0))
      )
    )
    (local.set $after_compile_ptr (global.get $vm_code_ptr))
    ;; 4. Execute with 5,000,000 instruction step budget (resets sp/ep/csp/hp internally)
    (local.set $res (call $vm_run_code_budget (local.get $code_off) (i32.const 5000000)))
    ;; 5. Reclaim top-level bytecode if no new Defs were lazily compiled during run
    (if (i32.eq (global.get $vm_code_ptr) (local.get $after_compile_ptr))
      (then (global.set $vm_code_ptr (local.get $saved_code_ptr)))
    )
    (if (i32.eqz (local.get $res))
      (then
        (global.set $vm_err (i32.const 0))
        (return (i32.const 0))
      )
    )
    (local.get $res)
  )

  ;; ---------------------------------------------------------------------------
  ;; Exported: compile + execute on br_table VM + quote back to Lean ExprId
  ;; Falls back to $whnf on unsupported / runtime-unsupported expressions.
  ;; ---------------------------------------------------------------------------
  (func $vm_eval_expr (export "vm_eval_expr") (param $e i32) (result i32)
    (local $code_off i32)
    (local $res i32)
    (if (i32.ne (global.get $g_vm_epoch) (global.get $g_cache_epoch))
      (then (call $vm_reset))
    )
    (local.set $code_off (call $vm_compile_expr (local.get $e)))
    (if (i32.eq (local.get $code_off) (i32.const -1))
      (then
        (global.set $vm_err (i32.const 0))
        (return (call $whnf (local.get $e)))
      )
    )
    (local.set $res (call $vm_run_code (local.get $code_off)))
    (if (i32.eqz (local.get $res))
      (then
        (global.set $vm_err (i32.const 0))
        (return (call $whnf (local.get $e)))
      )
    )
    (local.get $res)
  )
