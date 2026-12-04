  ;; ===========================================================================
  ;; 04_io.wat — Compact Binary Export Decoder & Public Wasm ABI Exports
  ;; ===========================================================================
  ;;
  ;; IO Scratch region: 0x3C000000 .. 0x41FFFFF0 (96 MiB; canary at 0x41FFFFFC)
  ;;   0x3C000000 .. 0x3C7FFFFF : Name map  (2,097,152 u32s = 8 MiB; [0] = 0 = Name.anonymous)
  ;;   0x3C800000 .. 0x3CBFFFFF : Level map (1,048,576 u32s = 4 MiB; [0] = 0 = Level.zero)
  ;;   0x3CC00000 .. 0x40BFFFFF : Expr map  (16,777,216 u32s = 64 MiB; 0 = unset)
  ;;   0x40C00000 .. 0x41FFFFF0 : Temp scratch (20 MiB)
  ;;
  ;; Input / Stream Buffer: 0x42000000 .. 0x43FFFFF0 (32 MiB)
  ;; ===========================================================================

  ;; Tracks whether IO ID maps (0x3C000000..0x40BFFFFF, 76 MiB) have been dirtied.
  ;; On fresh Wasm memory, pages are already zeroed by demand-paging (skip memory.fill!).
  (global $g_io_dirty (mut i32) (i32.const 0))

  ;; ---------------------------------------------------------------------------
  ;; IO ID-map helpers
  ;; ---------------------------------------------------------------------------
  (func $io_name_get (param $idx i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 2097152))
      (then
        (call $set_error (i32.const 12) (i32.const 1) (local.get $idx))
        (return (i32.const -1))
      )
    )
    (i32.load (i32.add (i32.const 0x3C000000) (i32.shl (local.get $idx) (i32.const 2))))
  )

  (func $io_name_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 2097152))
      (then
        (call $set_error (i32.const 12) (i32.const 2) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (i32.store (i32.add (i32.const 0x3C000000) (i32.shl (local.get $idx) (i32.const 2))) (local.get $val))
    (i32.const 1)
  )

  (func $io_lvl_get (param $idx i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 1048576))
      (then
        (call $set_error (i32.const 12) (i32.const 3) (local.get $idx))
        (return (i32.const -1))
      )
    )
    (i32.load (i32.add (i32.const 0x3C800000) (i32.shl (local.get $idx) (i32.const 2))))
  )

  (func $io_lvl_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 1048576))
      (then
        (call $set_error (i32.const 12) (i32.const 4) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (i32.store (i32.add (i32.const 0x3C800000) (i32.shl (local.get $idx) (i32.const 2))) (local.get $val))
    (i32.const 1)
  )

  (func $io_expr_get (param $idx i32) (result i32)
    (local $e i32)
    (if (i32.ge_u (local.get $idx) (i32.const 16777216))
      (then
        (call $set_error (i32.const 12) (i32.const 5) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (local.set $e (i32.load (i32.add (i32.const 0x3CC00000) (i32.shl (local.get $idx) (i32.const 2)))))
    (if (i32.eqz (local.get $e))
      (then
        (call $set_error (i32.const 12) (i32.const 6) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (local.get $e)
  )

  (func $io_expr_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 16777216))
      (then
        (call $set_error (i32.const 12) (i32.const 7) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (i32.store (i32.add (i32.const 0x3CC00000) (i32.shl (local.get $idx) (i32.const 2))) (local.get $val))
    (i32.const 1)
  )

  ;; Helper: read n_lp name indices from [pos .. pos + 4*n_lp) into Aux List Arena.
  ;; Returns aux_off on success (0 if n_lp == 0), or -1 on error.
  (func $io_read_lparams (param $pos i32) (param $end i32) (param $n_lp i32) (result i32)
    (local $bytes i32)
    (local $off i32)
    (local $i i32)
    (local $nid i32)
    (if (i32.eqz (local.get $n_lp))
      (then (return (i32.const 0)))
    )
    (if (i32.gt_u (local.get $n_lp) (i32.const 65536))
      (then
        (call $set_error (i32.const 12) (i32.const 8) (local.get $n_lp))
        (return (i32.const -1))
      )
    )
    (local.set $bytes (i32.shl (local.get $n_lp) (i32.const 2)))
    (if (i32.gt_u (local.get $bytes) (i32.sub (local.get $end) (local.get $pos)))
      (then
        (call $set_error (i32.const 12) (i32.const 9) (local.get $pos))
        (return (i32.const -1))
      )
    )
    (local.set $off (call $aux_alloc (local.get $n_lp)))
    (if (i32.eqz (local.get $off))
      (then (return (i32.const -1)))
    )
    (local.set $i (i32.const 0))
    (loop $lp_loop
      (if (i32.lt_u (local.get $i) (local.get $n_lp))
        (then
          (local.set $nid
            (call $io_name_get
              (i32.load (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 2))))))
          (if (i32.eq (local.get $nid) (i32.const -1))
            (then (return (i32.const -1)))
          )
          (i32.store (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 2))) (local.get $nid))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $lp_loop)
        )
      )
    )
    (local.get $off)
  )

  ;; ---------------------------------------------------------------------------
  ;; Main binary stream decoder & checker
  ;; ---------------------------------------------------------------------------
  (func $check_binary (param $byte_len i32) (result i32)
    (local $pos i32)
    (local $end i32)
    (local $num_cmds i32)
    (local $cmd_i i32)
    (local $op i32)
    (local $idx i32)
    (local $a i32)
    (local $b i32)
    (local $c i32)
    (local $d i32)
    (local $e i32)
    (local $f i32)
    (local $len i32)
    (local $padded i32)
    (local $off i32)
    (local $off2 i32)
    (local $i i32)
    (local $res i32)
    (local $num_inds i32)
    (local $ind_i i32)
    (local $inds_off i32)
    (local $ind_rec i32)

    ;; Validate input buffer length (at least 12B header, at most 32 MiB)
    (if (i32.or (i32.lt_u (local.get $byte_len) (i32.const 12))
                (i32.gt_u (local.get $byte_len) (i32.const 0x02000000)))
      (then
        (call $set_error (i32.const 12) (i32.const 100) (local.get $byte_len))
        (return (i32.const 0))
      )
    )

    ;; Clear IO ID maps (76 MiB: 0x3C000000..0x40BFFFFF) ONLY if previously dirtied
    (if (global.get $g_io_dirty)
      (then
        (memory.fill (i32.const 0x3C000000) (i32.const 0) (i32.const 0x04C00000))
      )
    )
    (global.set $g_io_dirty (i32.const 1))

    (local.set $pos (i32.const 0x42000000))
    (local.set $end (i32.add (i32.const 0x42000000) (local.get $byte_len)))

    ;; Check header: magic == 0x4C45414E ("LEAN"), version == 1
    (if (i32.ne (i32.load (local.get $pos)) (i32.const 0x4C45414E))
      (then
        (call $set_error (i32.const 12) (i32.const 101) (i32.load (local.get $pos)))
        (return (i32.const 0))
      )
    )
    (if (i32.ne (i32.load (i32.add (local.get $pos) (i32.const 4))) (i32.const 1))
      (then
        (call $set_error (i32.const 12) (i32.const 102) (i32.load (i32.add (local.get $pos) (i32.const 4))))
        (return (i32.const 0))
      )
    )
    (local.set $num_cmds (i32.load (i32.add (local.get $pos) (i32.const 8))))
    (local.set $pos (i32.add (local.get $pos) (i32.const 12)))

    (local.set $cmd_i (i32.const 0))
    (block $done
      (loop $cmd_loop
        (br_if $done (i32.ge_u (local.get $cmd_i) (local.get $num_cmds)))

        ;; Read opcode (4 bytes)
        (if (i32.gt_u (i32.const 4) (i32.sub (local.get $end) (local.get $pos)))
          (then
            (call $set_error (i32.const 12) (i32.const 103) (local.get $cmd_i))
            (return (i32.const 0))
          )
        )
        (local.set $op (i32.load (local.get $pos)))
        (local.set $pos (i32.add (local.get $pos) (i32.const 4)))

        ;; Dispatch by opcode
        (block $handled
          ;; -----------------------------------------------------------------
          ;; 1 = NAME_STR: [idx][parent_idx][str_len][utf8 padded to 4B]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 1))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 1) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (if (i32.gt_u (local.get $len) (i32.const 0x00100000))
                (then (call $set_error (i32.const 12) (i32.const 1) (local.get $len)) (return (i32.const 0)))
              )
              (local.set $padded (i32.and (i32.add (local.get $len) (i32.const 3)) (i32.const -4)))
              (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 1) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $off (call $str_intern (local.get $pos) (local.get $len)))
              (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
              (local.set $res (call $name_mk_str (local.get $a) (local.get $off)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_name_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 2 = NAME_NUM: [idx][parent_idx][num]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 2))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 2) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $res (call $name_mk_num (local.get $a) (local.get $b)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_name_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 3 = LVL_SUCC: [idx][l]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 3))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 3) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (local.set $res (call $level_mk_succ (local.get $a)))
              (if (call $get_error) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_lvl_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 4 = LVL_MAX: [idx][l1][l2]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 4))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 4) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eq (local.get $b) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $res (call $level_mk_max (local.get $a) (local.get $b)))
              (if (call $get_error) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_lvl_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 5 = LVL_IMAX: [idx][l1][l2]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 5))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 5) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eq (local.get $b) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $res (call $level_mk_imax (local.get $a) (local.get $b)))
              (if (call $get_error) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_lvl_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 6 = LVL_PARAM: [idx][name_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 6))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 6) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (local.set $res (call $level_mk_param (local.get $a)))
              (if (call $get_error) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_lvl_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 10 = EXPR_BVAR: [idx][de_bruijn]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 10))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 10) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (i32.load (i32.add (local.get $pos) (i32.const 4))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (local.set $res (call $expr_mk_bvar (local.get $a)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 11 = EXPR_SORT: [idx][lvl_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 11))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 11) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (local.set $res (call $expr_mk_sort (local.get $a)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 12 = EXPR_CONST: [idx][name_idx][n_lvls][lvl_idx_0 ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 12))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 12) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (if (i32.gt_u (local.get $len) (i32.const 65536))
                (then (call $set_error (i32.const 12) (i32.const 12) (local.get $len)) (return (i32.const 0)))
              )
              (local.set $padded (i32.shl (local.get $len) (i32.const 2)))
              (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 12) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (if (local.get $len)
                (then
                  (local.set $off (call $aux_alloc (local.get $len)))
                  (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
                  (local.set $i (i32.const 0))
                  (loop $cl_loop
                    (if (i32.lt_u (local.get $i) (local.get $len))
                      (then
                        (local.set $b (call $io_lvl_get (i32.load (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 2))))))
                        (if (i32.eq (local.get $b) (i32.const -1)) (then (return (i32.const 0))))
                        (i32.store (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 2))) (local.get $b))
                        (local.set $i (i32.add (local.get $i) (i32.const 1)))
                        (br $cl_loop)
                      )
                    )
                  )
                  (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
                )
                (else
                  (local.set $off (i32.const 0))
                )
              )
              (local.set $res (call $expr_mk_const (local.get $a) (local.get $off) (local.get $len)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 13 = EXPR_APP: [idx][fn_idx][arg_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 13))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 13) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $a)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $res (call $expr_mk_app (local.get $a) (local.get $b)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 14 = EXPR_LAM: [idx][name_idx][binfo][dom_idx][body_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 14))
            (then
              (if (i32.gt_u (i32.const 20) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 14) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (i32.load (i32.add (local.get $pos) (i32.const 8)))) ;; binfo
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 12))))) ;; dom
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $d (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 16))))) ;; body
              (if (i32.eqz (local.get $d)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 20)))
              (local.set $res (call $expr_mk_lam (local.get $a) (local.get $c) (local.get $d) (local.get $b)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 15 = EXPR_FORALL: [idx][name_idx][binfo][dom_idx][body_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 15))
            (then
              (if (i32.gt_u (i32.const 20) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 15) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (i32.load (i32.add (local.get $pos) (i32.const 8)))) ;; binfo
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 12))))) ;; dom
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $d (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 16))))) ;; body
              (if (i32.eqz (local.get $d)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 20)))
              (local.set $res (call $expr_mk_forall (local.get $a) (local.get $c) (local.get $d) (local.get $b)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 16 = EXPR_LET: [idx][name_idx][ty_idx][val_idx][body_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 16))
            (then
              (if (i32.gt_u (i32.const 20) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 16) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 12)))))
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $d (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 16)))))
              (if (i32.eqz (local.get $d)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 20)))
              (local.set $res (call $expr_mk_let (local.get $a) (local.get $b) (local.get $c) (local.get $d)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 17 = EXPR_LIT_NAT: [idx][lo][hi]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 17))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 17) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (i32.load (i32.add (local.get $pos) (i32.const 4))))
              (local.set $b (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $res (call $expr_mk_lit_nat (local.get $a) (local.get $b)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 18 = EXPR_LIT_STR: [idx][str_len][utf8 padded to 4B]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 18))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 18) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 4))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (if (i32.gt_u (local.get $len) (i32.const 0x00100000))
                (then (call $set_error (i32.const 12) (i32.const 18) (local.get $len)) (return (i32.const 0)))
              )
              (local.set $padded (i32.and (i32.add (local.get $len) (i32.const 3)) (i32.const -4)))
              (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 18) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $off (call $str_intern (local.get $pos) (local.get $len)))
              (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
              (local.set $res (call $expr_mk_lit_str (local.get $off)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 19 = EXPR_PROJ: [idx][sname_idx][field_idx][expr_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 19))
            (then
              (if (i32.gt_u (i32.const 16) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 19) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 12)))))
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 16)))
              (local.set $res (call $expr_mk_proj (local.get $a) (local.get $b) (local.get $c)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 20 = EXPR_MDATA: [idx][inner_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 20))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 20) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $a (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $a)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (local.set $res (call $expr_mk_mdata (local.get $a)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 21 = EXPR_LIT_NAT_BIG: [idx][num_limbs][limb_0 ... limb_{n-1}]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 21))
            (then
              (if (i32.gt_u (i32.const 8) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 21) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $idx (i32.load (local.get $pos)))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 4))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 8)))
              (if (i32.gt_u (local.get $len) (i32.const 65536))
                (then (call $set_error (i32.const 12) (i32.const 21) (local.get $len)) (return (i32.const 0)))
              )
              (local.set $padded (i32.shl (local.get $len) (i32.const 2)))
              (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 21) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (if (i32.eqz (local.get $len))
                (then
                  (local.set $res (call $expr_mk_lit_nat (i32.const 0) (i32.const 0)))
                )
                (else
                  (if (i32.le_u (local.get $len) (i32.const 2))
                    (then
                      (local.set $res (call $expr_mk_lit_nat_big (local.get $pos) (local.get $len)))
                    )
                    (else
                      (local.set $off (call $aux_alloc (local.get $len)))
                      (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
                      (memory.copy (local.get $off) (local.get $pos) (local.get $padded))
                      (local.set $res (call $expr_mk_lit_nat_big (local.get $off) (local.get $len)))
                    )
                  )
                )
              )
              (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
              (if (i32.eqz (call $io_expr_set (local.get $idx) (local.get $res))) (then (return (i32.const 0))))
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 30 = DECL_AXIOM: [name_idx][ty_idx][n_lp][lp_0 ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 30))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 30) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 8))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))
              (if (i32.eqz (call $add_axiom (local.get $a) (local.get $off) (local.get $len) (local.get $b)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 31 = DECL_DEF: [name_idx][ty_idx][val_idx][hints][n_lp][lp_0 ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 31))
            (then
              (if (i32.gt_u (i32.const 20) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 31) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $d (i32.load (i32.add (local.get $pos) (i32.const 12)))) ;; hints
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 16)))) ;; n_lp
              (local.set $pos (i32.add (local.get $pos) (i32.const 20)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))
              (if (i32.eqz (call $add_def (local.get $a) (local.get $off) (local.get $len) (local.get $b) (local.get $c) (local.get $d)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 32 = DECL_THM: [name_idx][ty_idx][val_idx][n_lp][lp_0 ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 32))
            (then
              (if (i32.gt_u (i32.const 16) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 32) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 12))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 16)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))
              (if (i32.eqz (call $add_thm (local.get $a) (local.get $off) (local.get $len) (local.get $b) (local.get $c)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 33 = DECL_OPAQUE: [name_idx][ty_idx][val_idx][n_lp][lp_0 ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 33))
            (then
              (if (i32.gt_u (i32.const 16) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 33) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $c (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 8)))))
              (if (i32.eqz (local.get $c)) (then (return (i32.const 0))))
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 12))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 16)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))
              (if (i32.eqz (call $add_opaque (local.get $a) (local.get $off) (local.get $len) (local.get $b) (local.get $c)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 34 = DECL_QUOT: (no payload)
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 34))
            (then
              (if (i32.eqz (call $add_quot))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 35 = DECL_IND: [name_idx][ty_idx][num_params][is_rec][n_lp][lp_0 ...]
          ;;                [n_ctors][(ctor_name_idx, ctor_ty_idx) ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 35))
            (then
              (if (i32.gt_u (i32.const 20) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 35) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))          ;; name
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4))))) ;; ty
              (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
              (local.set $c (i32.load (i32.add (local.get $pos) (i32.const 8))))     ;; num_params
              (local.set $d (i32.load (i32.add (local.get $pos) (i32.const 12))))    ;; is_rec
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 16))))  ;; n_lp
              (local.set $pos (i32.add (local.get $pos) (i32.const 20)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))

              ;; Read n_ctors
              (if (i32.gt_u (i32.const 4) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 35) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $e (i32.load (local.get $pos))) ;; n_ctors
              (local.set $pos (i32.add (local.get $pos) (i32.const 4)))
              (if (i32.gt_u (local.get $e) (i32.const 32768))
                (then (call $set_error (i32.const 12) (i32.const 35) (local.get $e)) (return (i32.const 0)))
              )
              (local.set $padded (i32.shl (local.get $e) (i32.const 3))) ;; n_ctors * 8 bytes
              (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 35) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (if (local.get $e)
                (then
                  (local.set $off2 (call $aux_alloc (i32.shl (local.get $e) (i32.const 1))))
                  (if (i32.eqz (local.get $off2)) (then (return (i32.const 0))))
                  (local.set $i (i32.const 0))
                  (loop $ctor_loop
                    (if (i32.lt_u (local.get $i) (local.get $e))
                      (then
                        (local.set $f (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 3))))))
                        (if (i32.eq (local.get $f) (i32.const -1)) (then (return (i32.const 0))))
                        (local.set $res (call $io_expr_get (i32.load (i32.add (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4)))))
                        (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
                        (i32.store (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 3))) (local.get $f))
                        (i32.store (i32.add (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4)) (local.get $res))
                        (local.set $i (i32.add (local.get $i) (i32.const 1)))
                        (br $ctor_loop)
                      )
                    )
                  )
                  (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
                )
                (else
                  (local.set $off2 (i32.const 0))
                )
              )
              (if (i32.eqz (call $add_inductive
                             (local.get $a) (local.get $off) (local.get $len)
                             (local.get $c) (local.get $b) (local.get $off2)
                             (local.get $e) (local.get $d)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 36 = DECL_MUTUAL_IND: [num_params][is_rec][n_lp][lp_0 ...][num_inds]
          ;;      followed by num_inds records:
          ;;      [ind_name_idx][ind_ty_idx][n_ctors][(ctor_name_idx, ctor_ty_idx) ...]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 36))
            (then
              (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 36) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $c (i32.load (local.get $pos)))                            ;; num_params
              (local.set $d (i32.load (i32.add (local.get $pos) (i32.const 4))))    ;; is_rec
              (local.set $len (i32.load (i32.add (local.get $pos) (i32.const 8))))  ;; n_lp
              (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
              (local.set $off (call $io_read_lparams (local.get $pos) (local.get $end) (local.get $len)))
              (if (i32.eq (local.get $off) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.shl (local.get $len) (i32.const 2))))

              ;; Read num_inds
              (if (i32.gt_u (i32.const 4) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 36) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $num_inds (i32.load (local.get $pos)))
              (local.set $pos (i32.add (local.get $pos) (i32.const 4)))
              (if (i32.or (i32.eqz (local.get $num_inds)) (i32.gt_u (local.get $num_inds) (i32.const 1024)))
                (then (call $set_error (i32.const 12) (i32.const 36) (local.get $num_inds)) (return (i32.const 0)))
              )

              ;; Allocate num_inds * 4 u32s (16 bytes each) in Aux List Arena
              (local.set $inds_off (call $aux_alloc (i32.shl (local.get $num_inds) (i32.const 2))))
              (if (i32.eqz (local.get $inds_off)) (then (return (i32.const 0))))

              (local.set $ind_i (i32.const 0))
              (loop $mind_loop
                (if (i32.lt_u (local.get $ind_i) (local.get $num_inds))
                  (then
                    (if (i32.gt_u (i32.const 12) (i32.sub (local.get $end) (local.get $pos)))
                      (then (call $set_error (i32.const 12) (i32.const 36) (local.get $cmd_i)) (return (i32.const 0)))
                    )
                    (local.set $a (call $io_name_get (i32.load (local.get $pos))))
                    (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
                    (local.set $b (call $io_expr_get (i32.load (i32.add (local.get $pos) (i32.const 4)))))
                    (if (i32.eqz (local.get $b)) (then (return (i32.const 0))))
                    (local.set $e (i32.load (i32.add (local.get $pos) (i32.const 8)))) ;; n_ctors
                    (local.set $pos (i32.add (local.get $pos) (i32.const 12)))
                    (if (i32.gt_u (local.get $e) (i32.const 32768))
                      (then (call $set_error (i32.const 12) (i32.const 36) (local.get $e)) (return (i32.const 0)))
                    )
                    (local.set $padded (i32.shl (local.get $e) (i32.const 3))) ;; n_ctors * 8 bytes
                    (if (i32.gt_u (local.get $padded) (i32.sub (local.get $end) (local.get $pos)))
                      (then (call $set_error (i32.const 12) (i32.const 36) (local.get $cmd_i)) (return (i32.const 0)))
                    )
                    (if (local.get $e)
                      (then
                        (local.set $off2 (call $aux_alloc (i32.shl (local.get $e) (i32.const 1))))
                        (if (i32.eqz (local.get $off2)) (then (return (i32.const 0))))
                        (local.set $i (i32.const 0))
                        (loop $mctor_loop
                          (if (i32.lt_u (local.get $i) (local.get $e))
                            (then
                              (local.set $f (call $io_name_get (i32.load (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 3))))))
                              (if (i32.eq (local.get $f) (i32.const -1)) (then (return (i32.const 0))))
                              (local.set $res (call $io_expr_get (i32.load (i32.add (i32.add (local.get $pos) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4)))))
                              (if (i32.eqz (local.get $res)) (then (return (i32.const 0))))
                              (i32.store (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 3))) (local.get $f))
                              (i32.store (i32.add (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4)) (local.get $res))
                              (local.set $i (i32.add (local.get $i) (i32.const 1)))
                              (br $mctor_loop)
                            )
                          )
                        )
                        (local.set $pos (i32.add (local.get $pos) (local.get $padded)))
                      )
                      (else
                        (local.set $off2 (i32.const 0))
                      )
                    )
                    (local.set $ind_rec (i32.add (local.get $inds_off) (i32.shl (local.get $ind_i) (i32.const 4))))
                    (i32.store (local.get $ind_rec) (local.get $a))
                    (i32.store (i32.add (local.get $ind_rec) (i32.const 4)) (local.get $b))
                    (i32.store (i32.add (local.get $ind_rec) (i32.const 8)) (local.get $off2))
                    (i32.store (i32.add (local.get $ind_rec) (i32.const 12)) (local.get $e))
                    (local.set $ind_i (i32.add (local.get $ind_i) (i32.const 1)))
                    (br $mind_loop)
                  )
                )
              )

              (if (i32.eqz (call $add_mutual_inductive
                             (local.get $off) (local.get $len)
                             (local.get $c) (local.get $inds_off)
                             (local.get $num_inds) (local.get $d)))
                (then (return (i32.const 0)))
              )
              (br $handled)
            )
          )

          ;; -----------------------------------------------------------------
          ;; 37 = DECL_VERIFY_EXISTS: [name_idx]
          ;; -----------------------------------------------------------------
          (if (i32.eq (local.get $op) (i32.const 37))
            (then
              (if (i32.gt_u (i32.const 4) (i32.sub (local.get $end) (local.get $pos)))
                (then (call $set_error (i32.const 12) (i32.const 37) (local.get $cmd_i)) (return (i32.const 0)))
              )
              (local.set $a (call $io_name_get (i32.load (local.get $pos))))
              (if (i32.eq (local.get $a) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $pos (i32.add (local.get $pos) (i32.const 4)))
              (if (i32.eqz (call $env_find (local.get $a)))
                (then
                  (call $set_error (i32.const 2) (local.get $a) (local.get $cmd_i))
                  (return (i32.const 0))
                )
              )
              (br $handled)
            )
          )

          ;; Unknown opcode
          (call $set_error (i32.const 12) (local.get $op) (local.get $cmd_i))
          (return (i32.const 0))
        ) ;; end $handled

        (local.set $cmd_i (i32.add (local.get $cmd_i) (i32.const 1)))
        (br $cmd_loop)
      )
    )

    (i32.const 1)
  )

  ;; ===========================================================================
  ;; Public & Debug/Unit-Test Wasm Exports
  ;; ===========================================================================

  ;; Track 0 & 4
  (export "kernel_init"     (func $kernel_init))
  (export "check_binary"    (func $check_binary))
  (export "check_canaries"  (func $check_canaries))
  (export "get_error"       (func $get_error))
  (export "str_intern"      (func $str_intern))
  (export "aux_alloc"       (func $aux_alloc))
  (export "lctx_push"       (func $lctx_push))
  (export "lctx_pop"        (func $lctx_pop))

  ;; Track 1: Names, Levels, Exprs
  (export "name_mk_str"       (func $name_mk_str))
  (export "name_mk_num"       (func $name_mk_num))
  (export "level_mk_succ"     (func $level_mk_succ))
  (export "level_mk_max"      (func $level_mk_max))
  (export "level_mk_imax"     (func $level_mk_imax))
  (export "level_mk_param"    (func $level_mk_param))
  (export "level_is_geq"      (func $level_is_geq))
  (export "level_is_equiv"    (func $level_is_equiv))
  (export "expr_mk_bvar"      (func $expr_mk_bvar))
  (export "expr_mk_fvar"      (func $expr_mk_fvar))
  (export "expr_mk_sort"      (func $expr_mk_sort))
  (export "expr_mk_const"     (func $expr_mk_const))
  (export "expr_mk_app"       (func $expr_mk_app))
  (export "expr_mk_lam"       (func $expr_mk_lam))
  (export "expr_mk_forall"    (func $expr_mk_forall))
  (export "expr_mk_let"       (func $expr_mk_let))
  (export "expr_mk_lit_nat"     (func $expr_mk_lit_nat))
  (export "expr_mk_lit_nat_big" (func $expr_mk_lit_nat_big))
  (export "expr_mk_lit_str"     (func $expr_mk_lit_str))
  (export "expr_mk_proj"        (func $expr_mk_proj))
  (export "expr_mk_mdata"       (func $expr_mk_mdata))
  (export "expr_instantiate1"   (func $expr_instantiate1))
  (export "nat_add"             (func $nat_add))
  (export "nat_mul"             (func $nat_mul))
  (export "nat_pow"             (func $nat_pow))
  (export "nat_beq"             (func $nat_beq))

  ;; Track 2: Reduction & DefEq
  (export "whnf"       (func $whnf))
  (export "is_def_eq"  (func $is_def_eq))

  ;; Track 3: Type Checker & Environment
  (export "infer_type"           (func $infer_type))
  (export "env_find"             (func $env_find))
  (export "add_axiom"            (func $add_axiom))
  (export "add_def"              (func $add_def))
  (export "add_thm"              (func $add_thm))
  (export "add_opaque"           (func $add_opaque))
  (export "add_inductive"        (func $add_inductive))
  (export "add_mutual_inductive" (func $add_mutual_inductive))
  (export "add_quot"             (func $add_quot))
