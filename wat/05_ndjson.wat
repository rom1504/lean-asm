  ;; ===========================================================================
  ;; 05_ndjson.wat — Streaming Hand-Written WAT lean4export v3.0/v3.1 NDJSON Parser
  ;; ===========================================================================
  ;;
  ;; Memory Layout inside IO Scratch (0x3C000000 .. 0x41FFFFF0; canary at 0x41FFFFFC):
  ;;   0x3C000000 .. 0x3C7FFFFF : Name map  (2,097,152 u32s = 8 MiB; [0] = 0 = Name.anonymous)
  ;;   0x3C800000 .. 0x3CBFFFFF : Level map (1,048,576 u32s = 4 MiB; [0] = 0 = Level.zero)
  ;;   0x3CC00000 .. 0x40BFFFFF : Expr map  (16,777,216 u32s = 64 MiB; 0 = unset)
  ;;   0x40C00000 .. 0x413FFFFF : Decoded UTF-8 string scratch (8 MiB, slow-path escapes)
  ;;   0x41400000 .. 0x417FFFFF : Temp u32 array buffer (1,048,576 u32s = 4 MiB: us/lparams/limbs)
  ;;   0x41800000 .. 0x419FFFFF : Inductive types scratch (32,768 * 64B = 2 MiB)
  ;;   0x41A00000 .. 0x41BFFFFF : Inductive ctors scratch (65,536 * 32B = 2 MiB)
  ;;   0x41C00000 .. 0x41FFFFEF : Inductive per-type ctor-id lists (~4 MiB < 0x41FFFFF0)
  ;; ===========================================================================

  (global $g_ndj_decls        (mut i32) (i32.const 0))
  (global $g_ndj_pos          (mut i32) (i32.const 0))
  (global $g_ndj_end          (mut i32) (i32.const 0))
  (global $g_ndj_str_ptr      (mut i32) (i32.const 0))
  (global $g_ndj_str_len      (mut i32) (i32.const 0))
  (global $g_ndj_quot_emitted (mut i32) (i32.const 0))
  (global $g_ndj_line         (mut i32) (i32.const 0))
  (global $g_ndj_ctor_ids_ptr (mut i32) (i32.const 0x41C00000))
  (global $g_ndj_max_ie       (mut i32) (i32.const 0))

  ;; ---------------------------------------------------------------------------
  ;; Error helper: ERR_MALFORMED_INPUT = 12
  ;; ---------------------------------------------------------------------------
  (func $ndj_err (param $sub i32) (result i32)
    (call $set_error (i32.const 12) (local.get $sub) (global.get $g_ndj_line))
    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; ID Map Helpers (Name: 2,097,152, Level: 1,048,576, Expr: 16,777,216)
  ;; ---------------------------------------------------------------------------
  (func $ndj_name_get (param $idx i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 2097152))
      (then
        (call $set_error (i32.const 12) (i32.const 201) (local.get $idx))
        (return (i32.const -1))
      )
    )
    (i32.load (i32.add (i32.const 0x3C000000) (i32.shl (local.get $idx) (i32.const 2))))
  )

  (func $ndj_name_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 2097152))
      (then
        (call $set_error (i32.const 12) (i32.const 202) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (i32.store (i32.add (i32.const 0x3C000000) (i32.shl (local.get $idx) (i32.const 2))) (local.get $val))
    (i32.const 1)
  )

  (func $ndj_lvl_get (param $idx i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 1048576))
      (then
        (call $set_error (i32.const 12) (i32.const 203) (local.get $idx))
        (return (i32.const -1))
      )
    )
    (i32.load (i32.add (i32.const 0x3C800000) (i32.shl (local.get $idx) (i32.const 2))))
  )

  (func $ndj_lvl_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 1048576))
      (then
        (call $set_error (i32.const 12) (i32.const 204) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (i32.store (i32.add (i32.const 0x3C800000) (i32.shl (local.get $idx) (i32.const 2))) (local.get $val))
    (i32.const 1)
  )

  (func $ndj_expr_get (param $idx i32) (result i32)
    (local $e i32)
    (if (i32.ge_u (local.get $idx) (i32.const 33554431))
      (then
        (call $set_error (i32.const 12) (i32.const 205) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (local.set $e (i32.load offset=0x54000000 (i32.shl (local.get $idx) (i32.const 2))))
    (if (i32.eqz (local.get $e))
      (then
        (call $set_error (i32.const 12) (i32.const 206) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (local.get $e)
  )

  (func $ndj_expr_set (param $idx i32) (param $val i32) (result i32)
    (if (i32.ge_u (local.get $idx) (i32.const 33554431))
      (then
        (call $set_error (i32.const 12) (i32.const 207) (local.get $idx))
        (return (i32.const 0))
      )
    )
    (if (i32.gt_u (local.get $idx) (global.get $g_ndj_max_ie))
      (then (global.set $g_ndj_max_ie (local.get $idx)))
    )
    (i32.store offset=0x54000000 (i32.shl (local.get $idx) (i32.const 2)) (local.get $val))
    (i32.const 1)
  )

  (func $ndj_read_name (result i32)
    (local $idx i32)
    (local.set $idx (call $ndj_read_u32))
    (if (i32.eq (local.get $idx) (i32.const -1)) (then (return (i32.const -1))))
    (call $ndj_name_get (local.get $idx))
  )

  (func $ndj_read_lvl (result i32)
    (local $idx i32)
    (local.set $idx (call $ndj_read_u32))
    (if (i32.eq (local.get $idx) (i32.const -1)) (then (return (i32.const -1))))
    (call $ndj_lvl_get (local.get $idx))
  )

  (func $ndj_read_expr (result i32)
    (local $idx i32)
    (local.set $idx (call $ndj_read_u32))
    (if (i32.eq (local.get $idx) (i32.const -1)) (then (return (i32.const 0))))
    (call $ndj_expr_get (local.get $idx))
  )


  ;; ---------------------------------------------------------------------------
  ;; Low-level JSON Lexer Primitives
  ;; ---------------------------------------------------------------------------
  (func $ndj_skip_ws
    (local $p i32)
    (local $e i32)
    (local $c i32)
    (local $m i32)
    (local $v v128)
    (local $v_sp v128)
    (local $v_nl v128)
    (local $v_tb v128)
    (local $v_cr v128)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    ;; Fast 1-byte check (avoids SIMD setup for common 0- or 1-byte whitespace)
    (if (i32.ge_u (local.get $p) (local.get $e)) (then (return)))
    (local.set $c (i32.load8_u (local.get $p)))
    (if (i32.gt_u (local.get $c) (i32.const 32)) (then (return)))
    (if (i64.eqz (i64.and (i64.shr_u (i64.const 0x100002600) (i64.extend_i32_u (local.get $c))) (i64.const 1)))
      (then (return))
    )
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    ;; 16-byte v128 SIMD whitespace skip when >= 16 bytes remain and next byte is <= 0x20
    (if (i32.and (i32.le_u (i32.add (local.get $p) (i32.const 16)) (local.get $e))
                 (i32.le_u (i32.load8_u (local.get $p)) (i32.const 32)))
      (then
        (local.set $v_sp (i8x16.splat (i32.const 32)))
        (local.set $v_nl (i8x16.splat (i32.const 10)))
        (local.set $v_tb (i8x16.splat (i32.const 9)))
        (local.set $v_cr (i8x16.splat (i32.const 13)))
        (block $ws_simd_done
          (loop $ws_simd
            (br_if $ws_simd_done (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
            (local.set $v (v128.load align=1 (local.get $p)))
            (local.set $m
              (i32.xor
                (i8x16.bitmask
                  (v128.or
                    (v128.or (i8x16.eq (local.get $v) (local.get $v_sp))
                             (i8x16.eq (local.get $v) (local.get $v_nl)))
                    (v128.or (i8x16.eq (local.get $v) (local.get $v_tb))
                             (i8x16.eq (local.get $v) (local.get $v_cr)))))
                (i32.const 0xFFFF)))
            (if (i32.eqz (local.get $m))
              (then
                (local.set $p (i32.add (local.get $p) (i32.const 16)))
                (br $ws_simd)
              )
            )
            (global.set $g_ndj_pos (i32.add (local.get $p) (i32.ctz (local.get $m))))
            (return)
          )
        )
      )
    )
    (block $done
      (loop $ws
        (br_if $done (i32.ge_u (local.get $p) (local.get $e)))
        (local.set $c (i32.load8_u (local.get $p)))
        ;; Fast check: if c > 0x20, not whitespace
        (br_if $done (i32.gt_u (local.get $c) (i32.const 32)))
        ;; Bitmask for {9 (\t), 10 (\n), 13 (\r), 32 (' ')}: (1<<9)|(1<<10)|(1<<13)|(1<<32) = 0x100002600
        (br_if $done
          (i64.eqz
            (i64.and
              (i64.shr_u (i64.const 0x100002600) (i64.extend_i32_u (local.get $c)))
              (i64.const 1))))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (br $ws)
      )
    )
    (global.set $g_ndj_pos (local.get $p))
  )

  ;; Skip whitespace and peek next byte (-1 if EOF)
  (func $ndj_peek (result i32)
    (local $p i32)
    (local $c i32)
    (local.set $p (global.get $g_ndj_pos))
    (if (i32.ge_u (local.get $p) (global.get $g_ndj_end))
      (then (return (i32.const -1)))
    )
    (local.set $c (i32.load8_u (local.get $p)))
    (if (i32.gt_u (local.get $c) (i32.const 32))
      (then (return (local.get $c)))
    )
    (call $ndj_skip_ws)
    (local.set $p (global.get $g_ndj_pos))
    (if (i32.ge_u (local.get $p) (global.get $g_ndj_end))
      (then (return (i32.const -1)))
    )
    (i32.load8_u (local.get $p))
  )

  ;; Skip whitespace and expect a specific byte; returns 1 on match, 0 on error
  (func $ndj_expect (param $ch i32) (result i32)
    (local $p i32)
    (local $e i32)
    (local $c i32)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.ge_u (local.get $p) (local.get $e))
      (then (return (call $ndj_err (i32.const 210))))
    )
    (local.set $c (i32.load8_u (local.get $p)))
    (if (i32.eq (local.get $c) (local.get $ch))
      (then
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
        (return (i32.const 1))
      )
    )
    (if (i32.le_u (local.get $c) (i32.const 32))
      (then
        (call $ndj_skip_ws)
        (local.set $p (global.get $g_ndj_pos))
        (if (i32.ge_u (local.get $p) (local.get $e))
          (then (return (call $ndj_err (i32.const 210))))
        )
        (if (i32.eq (i32.load8_u (local.get $p)) (local.get $ch))
          (then
            (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
            (return (i32.const 1))
          )
        )
      )
    )
    (call $ndj_err (i32.const 211))
  )

  ;; Parse 4 hex digits at $p -> 0..65535, or -1 on invalid
  (func $ndj_hex4 (param $p i32) (result i32)
    (local $i i32)
    (local $acc i32)
    (local $c i32)
    (local $d i32)
    (if (i32.gt_u (i32.add (local.get $p) (i32.const 4)) (global.get $g_ndj_end))
      (then (return (i32.const -1)))
    )
    (local.set $i (i32.const 0))
    (local.set $acc (i32.const 0))
    (loop $hl
      (if (i32.lt_u (local.get $i) (i32.const 4))
        (then
          (local.set $c (i32.load8_u (i32.add (local.get $p) (local.get $i))))
          (if (i32.and (i32.ge_u (local.get $c) (i32.const 48)) (i32.le_u (local.get $c) (i32.const 57)))
            (then (local.set $d (i32.sub (local.get $c) (i32.const 48))))
            (else
              (if (i32.and (i32.ge_u (local.get $c) (i32.const 65)) (i32.le_u (local.get $c) (i32.const 70)))
                (then (local.set $d (i32.sub (local.get $c) (i32.const 55))))
                (else
                  (if (i32.and (i32.ge_u (local.get $c) (i32.const 97)) (i32.le_u (local.get $c) (i32.const 102)))
                    (then (local.set $d (i32.sub (local.get $c) (i32.const 87))))
                    (else (return (i32.const -1)))
                  )
                )
              )
            )
          )
          (local.set $acc (i32.or (i32.shl (local.get $acc) (i32.const 4)) (local.get $d)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $hl)
        )
      )
    )
    (local.get $acc)
  )

  ;; Encode Unicode codepoint $cp as UTF-8 at $dst; returns new $dst (or 0 on overflow)
  (func $ndj_emit_utf8 (param $dst i32) (param $cp i32) (result i32)
    (if (i32.gt_u (i32.add (local.get $dst) (i32.const 4)) (i32.const 0x41400000))
      (then (return (i32.const 0)))
    )
    (if (i32.lt_u (local.get $cp) (i32.const 0x80))
      (then
        (i32.store8 (local.get $dst) (local.get $cp))
        (return (i32.add (local.get $dst) (i32.const 1)))
      )
    )
    (if (i32.lt_u (local.get $cp) (i32.const 0x800))
      (then
        (i32.store8 (local.get $dst) (i32.or (i32.const 0xC0) (i32.shr_u (local.get $cp) (i32.const 6))))
        (i32.store8 (i32.add (local.get $dst) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
        (return (i32.add (local.get $dst) (i32.const 2)))
      )
    )
    (if (i32.lt_u (local.get $cp) (i32.const 0x10000))
      (then
        (i32.store8 (local.get $dst) (i32.or (i32.const 0xE0) (i32.shr_u (local.get $cp) (i32.const 12))))
        (i32.store8 (i32.add (local.get $dst) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 6)) (i32.const 0x3F))))
        (i32.store8 (i32.add (local.get $dst) (i32.const 2)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
        (return (i32.add (local.get $dst) (i32.const 3)))
      )
    )
    (i32.store8 (local.get $dst) (i32.or (i32.const 0xF0) (i32.shr_u (local.get $cp) (i32.const 18))))
    (i32.store8 (i32.add (local.get $dst) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 12)) (i32.const 0x3F))))
    (i32.store8 (i32.add (local.get $dst) (i32.const 2)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 6)) (i32.const 0x3F))))
    (i32.store8 (i32.add (local.get $dst) (i32.const 3)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
    (i32.add (local.get $dst) (i32.const 4))
  )

  ;; Read JSON string into ($g_ndj_str_ptr, $g_ndj_str_len).
  ;; Fast-path: 16-byte Wasm v128 SIMD zero-copy scan into input buffer when no backslash escape is present.
  ;; Slow-path: unescapes into 0x40C00000..0x413FFFFF.
  ;; Returns 1 on success, 0 on error.
  (func $ndj_read_string (result i32)
    (local $p i32)
    (local $e i32)
    (local $start i32)
    (local $c i32)
    (local $dst i32)
    (local $pref i32)
    (local $cp i32)
    (local $lo i32)
    (local $m i32)
    (local $v v128)
    (local $v_qt v128)
    (local $v_bs v128)
    (local $v_ctl v128)

    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.ge_u (local.get $p) (local.get $e))
      (then (return (call $ndj_err (i32.const 212))))
    )
    (local.set $c (i32.load8_u (local.get $p)))
    (if (i32.le_u (local.get $c) (i32.const 32))
      (then
        (call $ndj_skip_ws)
        (local.set $p (global.get $g_ndj_pos))
        (if (i32.ge_u (local.get $p) (local.get $e))
          (then (return (call $ndj_err (i32.const 212))))
        )
        (local.set $c (i32.load8_u (local.get $p)))
      )
    )
    (if (i32.ne (local.get $c) (i32.const 34)) ;; '"'
      (then (return (call $ndj_err (i32.const 213))))
    )
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (local.set $start (local.get $p))

    ;; Fast 16-byte v128 SIMD scan for closing '"'(0x22), escape '\'(0x5C), or control char < 0x20
    (block $escaped
      (if (i32.le_u (i32.add (local.get $p) (i32.const 16)) (local.get $e))
        (then
          (local.set $v_qt (i8x16.splat (i32.const 34)))
          (local.set $v_bs (i8x16.splat (i32.const 92)))
          (local.set $v_ctl (i8x16.splat (i32.const 31)))
          (block $simd_done
            (loop $simd
              (br_if $simd_done (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
              (local.set $v (v128.load align=1 (local.get $p)))
              (local.set $m
                (i8x16.bitmask
                  (v128.or
                    (v128.or
                      (i8x16.eq (local.get $v) (local.get $v_qt))
                      (i8x16.eq (local.get $v) (local.get $v_bs)))
                    (i8x16.le_u (local.get $v) (local.get $v_ctl)))))
              (if (i32.eqz (local.get $m))
                (then
                  (local.set $p (i32.add (local.get $p) (i32.const 16)))
                  (br $simd)
                )
              )
              (local.set $p (i32.add (local.get $p) (i32.ctz (local.get $m))))
              (local.set $c (i32.load8_u (local.get $p)))
              (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
                (then
                  (global.set $g_ndj_str_ptr (local.get $start))
                  (global.set $g_ndj_str_len (i32.sub (local.get $p) (local.get $start)))
                  (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
                  (return (i32.const 1))
                )
              )
              (br_if $escaped (i32.eq (local.get $c) (i32.const 92))) ;; '\'
              (return (call $ndj_err (i32.const 214)))
            )
          )
        )
      )
      ;; Tail byte-by-byte for final < 16 bytes
      (loop $fast
        (if (i32.ge_u (local.get $p) (local.get $e))
          (then (return (call $ndj_err (i32.const 214))))
        )
        (local.set $c (i32.load8_u (local.get $p)))
        (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
          (then
            (global.set $g_ndj_str_ptr (local.get $start))
            (global.set $g_ndj_str_len (i32.sub (local.get $p) (local.get $start)))
            (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
            (return (i32.const 1))
          )
        )
        (br_if $escaped (i32.eq (local.get $c) (i32.const 92))) ;; '\'
        (if (i32.lt_u (local.get $c) (i32.const 32))
          (then (return (call $ndj_err (i32.const 214))))
        )
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (br $fast)
      )
    )

    ;; Slow path: copy prefix before first '\' into 0x40C00000
    (local.set $pref (i32.sub (local.get $p) (local.get $start)))
    (if (i32.gt_u (local.get $pref) (i32.const 0x007FFFF0))
      (then (return (call $ndj_err (i32.const 215))))
    )
    (if (local.get $pref)
      (then (memory.copy (i32.const 0x40C00000) (local.get $start) (local.get $pref)))
    )
    (local.set $dst (i32.add (i32.const 0x40C00000) (local.get $pref)))

    (loop $slow
      (if (i32.ge_u (local.get $p) (local.get $e))
        (then (return (call $ndj_err (i32.const 216))))
      )
      (local.set $c (i32.load8_u (local.get $p)))
      (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
        (then
          (global.set $g_ndj_str_ptr (i32.const 0x40C00000))
          (global.set $g_ndj_str_len (i32.sub (local.get $dst) (i32.const 0x40C00000)))
          (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
          (return (i32.const 1))
        )
      )
      (if (i32.eq (local.get $c) (i32.const 92)) ;; '\'
        (then
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (if (i32.ge_u (local.get $p) (local.get $e))
            (then (return (call $ndj_err (i32.const 217))))
          )
          (local.set $c (i32.load8_u (local.get $p)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (if (i32.eq (local.get $c) (i32.const 117)) ;; 'u'
            (then
              (local.set $cp (call $ndj_hex4 (local.get $p)))
              (if (i32.eq (local.get $cp) (i32.const -1))
                (then (return (call $ndj_err (i32.const 218))))
              )
              (local.set $p (i32.add (local.get $p) (i32.const 4)))
              ;; Check UTF-16 surrogate pair
              (if (i32.and (i32.ge_u (local.get $cp) (i32.const 0xD800))
                           (i32.le_u (local.get $cp) (i32.const 0xDBFF)))
                (then
                  (if (i32.le_u (i32.add (local.get $p) (i32.const 6)) (local.get $e))
                    (then
                      (if (i32.and (i32.eq (i32.load8_u (local.get $p)) (i32.const 92))
                                   (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 1))) (i32.const 117)))
                        (then
                          (local.set $lo (call $ndj_hex4 (i32.add (local.get $p) (i32.const 2))))
                          (if (i32.and (i32.ge_u (local.get $lo) (i32.const 0xDC00))
                                       (i32.le_u (local.get $lo) (i32.const 0xDFFF)))
                            (then
                              (local.set $cp
                                (i32.add (i32.const 0x10000)
                                  (i32.or
                                    (i32.shl (i32.sub (local.get $cp) (i32.const 0xD800)) (i32.const 10))
                                    (i32.sub (local.get $lo) (i32.const 0xDC00)))))
                              (local.set $p (i32.add (local.get $p) (i32.const 6)))
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
              (local.set $dst (call $ndj_emit_utf8 (local.get $dst) (local.get $cp)))
              (if (i32.eqz (local.get $dst)) (then (return (call $ndj_err (i32.const 219)))))
              (br $slow)
            )
          )
          ;; Single-char escapes
          (if (i32.ge_u (local.get $dst) (i32.const 0x41400000))
            (then (return (call $ndj_err (i32.const 220))))
          )
          (if (i32.eq (local.get $c) (i32.const 34))       (then (i32.store8 (local.get $dst) (i32.const 34)))
            (else (if (i32.eq (local.get $c) (i32.const 92)) (then (i32.store8 (local.get $dst) (i32.const 92)))
            (else (if (i32.eq (local.get $c) (i32.const 47)) (then (i32.store8 (local.get $dst) (i32.const 47)))
            (else (if (i32.eq (local.get $c) (i32.const 98)) (then (i32.store8 (local.get $dst) (i32.const 8)))
            (else (if (i32.eq (local.get $c) (i32.const 102))(then (i32.store8 (local.get $dst) (i32.const 12)))
            (else (if (i32.eq (local.get $c) (i32.const 110))(then (i32.store8 (local.get $dst) (i32.const 10)))
            (else (if (i32.eq (local.get $c) (i32.const 114))(then (i32.store8 (local.get $dst) (i32.const 13)))
            (else (if (i32.eq (local.get $c) (i32.const 116))(then (i32.store8 (local.get $dst) (i32.const 9)))
            (else (return (call $ndj_err (i32.const 221)))))))))))))))))))
          (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
          (br $slow)
        )
      )
      ;; Ordinary byte (reject unescaped control chars < 0x20)
      (if (i32.lt_u (local.get $c) (i32.const 32))
        (then (return (call $ndj_err (i32.const 216))))
      )
      (if (i32.ge_u (local.get $dst) (i32.const 0x41400000))
        (then (return (call $ndj_err (i32.const 222))))
      )
      (i32.store8 (local.get $dst) (local.get $c))
      (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br $slow)
    )
    (i32.const 0)
  )

  ;; Read unsigned 32-bit decimal integer; returns value or -1 on error (sets error)
  (func $ndj_read_u32 (result i32)
    (local $p i32)
    (local $e i32)
    (local $c i32)
    (local $val i32)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.ge_u (local.get $p) (local.get $e))
      (then (drop (call $ndj_err (i32.const 225))) (return (i32.const -1)))
    )
    (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
    (if (i32.gt_u (local.get $c) (i32.const 9))
      (then
        ;; Might be leading whitespace
        (if (i32.le_u (i32.load8_u (local.get $p)) (i32.const 32))
          (then
            (call $ndj_skip_ws)
            (local.set $p (global.get $g_ndj_pos))
            (if (i32.ge_u (local.get $p) (local.get $e))
              (then (drop (call $ndj_err (i32.const 225))) (return (i32.const -1)))
            )
            (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
            (if (i32.gt_u (local.get $c) (i32.const 9))
              (then (drop (call $ndj_err (i32.const 225))) (return (i32.const -1)))
            )
          )
          (else
            (drop (call $ndj_err (i32.const 225)))
            (return (i32.const -1))
          )
        )
      )
    )
    (local.set $val (local.get $c))
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (block $done
      (loop $dig
        (br_if $done (i32.ge_u (local.get $p) (local.get $e)))
        (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
        (br_if $done (i32.gt_u (local.get $c) (i32.const 9)))
        (local.set $val (i32.add (i32.mul (local.get $val) (i32.const 10)) (local.get $c)))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (br $dig)
      )
    )
    (global.set $g_ndj_pos (local.get $p))
    (local.get $val)
  )

  ;; Read JSON boolean: returns 1 for true, 0 for false, -1 on error
  (func $ndj_read_bool (result i32)
    (local $p i32)
    (local $e i32)
    (call $ndj_skip_ws)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.ge_u (local.get $p) (local.get $e))
      (then (drop (call $ndj_err (i32.const 226))) (return (i32.const -1)))
    )
    (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 116)) ;; 't'
      (then
        (if (i32.gt_u (i32.add (local.get $p) (i32.const 4)) (local.get $e))
          (then (drop (call $ndj_err (i32.const 227))) (return (i32.const -1)))
        )
        (if (i32.ne (i32.load (local.get $p)) (i32.const 0x65757274)) ;; "true"
          (then (drop (call $ndj_err (i32.const 227))) (return (i32.const -1)))
        )
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 4)))
        (return (i32.const 1))
      )
    )
    (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 102)) ;; 'f'
      (then
        (if (i32.gt_u (i32.add (local.get $p) (i32.const 5)) (local.get $e))
          (then (drop (call $ndj_err (i32.const 228))) (return (i32.const -1)))
        )
        (if (i32.or (i32.ne (i32.load (local.get $p)) (i32.const 0x736C6166)) ;; "fals"
                    (i32.ne (i32.load8_u (i32.add (local.get $p) (i32.const 4))) (i32.const 101))) ;; 'e'
          (then (drop (call $ndj_err (i32.const 228))) (return (i32.const -1)))
        )
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 5)))
        (return (i32.const 0))
      )
    )
    (drop (call $ndj_err (i32.const 229)))
    (i32.const -1)
  )

  ;; Fast skip of any JSON value (bounded recursion depth <= 64, 16-byte v128 SIMD string skip)
  (func $ndj_skip_value (param $depth i32) (result i32)
    (local $p i32)
    (local $e i32)
    (local $c i32)
    (local $m i32)
    (local $v v128)
    (local $v_qt v128)
    (local $v_bs v128)
    (local $v_ctl v128)
    (if (i32.gt_u (local.get $depth) (i32.const 64))
      (then (return (call $ndj_err (i32.const 230))))
    )
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.ge_u (local.get $p) (local.get $e))
      (then (return (call $ndj_err (i32.const 231))))
    )
    (local.set $c (i32.load8_u (local.get $p)))
    (if (i32.le_u (local.get $c) (i32.const 32))
      (then
        (call $ndj_skip_ws)
        (local.set $p (global.get $g_ndj_pos))
        (if (i32.ge_u (local.get $p) (local.get $e))
          (then (return (call $ndj_err (i32.const 231))))
        )
        (local.set $c (i32.load8_u (local.get $p)))
      )
    )

    ;; String (16-byte v128 SIMD fast-path)
    (if (i32.eq (local.get $c) (i32.const 34))
      (then
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (local.set $v_qt (i8x16.splat (i32.const 34)))
        (local.set $v_bs (i8x16.splat (i32.const 92)))
        (local.set $v_ctl (i8x16.splat (i32.const 31)))
        (loop $s
          ;; 16-byte v128 SIMD scan for '"'(0x22), '\'(0x5C), or control char < 0x20
          (block $simd_tail
            (loop $simd
              (br_if $simd_tail (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
              (local.set $v (v128.load align=1 (local.get $p)))
              (local.set $m
                (i8x16.bitmask
                  (v128.or
                    (v128.or
                      (i8x16.eq (local.get $v) (local.get $v_qt))
                      (i8x16.eq (local.get $v) (local.get $v_bs)))
                    (i8x16.le_u (local.get $v) (local.get $v_ctl)))))
              (if (i32.eqz (local.get $m))
                (then
                  (local.set $p (i32.add (local.get $p) (i32.const 16)))
                  (br $simd)
                )
              )
              (local.set $p (i32.add (local.get $p) (i32.ctz (local.get $m))))
              (local.set $c (i32.load8_u (local.get $p)))
              (if (i32.eq (local.get $c) (i32.const 34))
                (then
                  (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
                  (return (i32.const 1))
                )
              )
              (if (i32.eq (local.get $c) (i32.const 92))
                (then
                  (if (i32.ge_u (i32.add (local.get $p) (i32.const 1)) (local.get $e))
                    (then (return (call $ndj_err (i32.const 232))))
                  )
                  (local.set $p (i32.add (local.get $p) (i32.const 2)))
                  (br $s)
                )
              )
              (return (call $ndj_err (i32.const 232)))
            )
          )
          ;; Tail byte-by-byte for final < 16 bytes
          (if (i32.ge_u (local.get $p) (local.get $e))
            (then (return (call $ndj_err (i32.const 232))))
          )
          (local.set $c (i32.load8_u (local.get $p)))
          (if (i32.eq (local.get $c) (i32.const 34))
            (then
              (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
              (return (i32.const 1))
            )
          )
          (if (i32.eq (local.get $c) (i32.const 92))
            (then
              (if (i32.ge_u (i32.add (local.get $p) (i32.const 1)) (local.get $e))
                (then (return (call $ndj_err (i32.const 232))))
              )
              (local.set $p (i32.add (local.get $p) (i32.const 2)))
            )
            (else
              (if (i32.lt_u (local.get $c) (i32.const 32))
                (then (return (call $ndj_err (i32.const 232))))
              )
              (local.set $p (i32.add (local.get $p) (i32.const 1)))
            )
          )
          (br $s)
        )
      )
    )

    ;; Object
    (if (i32.eq (local.get $c) (i32.const 123)) ;; '{'
      (then
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
        (if (i32.eq (call $ndj_peek) (i32.const 125)) ;; '}'
          (then
            (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
            (return (i32.const 1))
          )
        )
        (loop $obj
          ;; Skip key string
          (if (i32.eqz (call $ndj_skip_value (i32.add (local.get $depth) (i32.const 1))))
            (then (return (i32.const 0)))
          )
          (if (i32.eqz (call $ndj_expect (i32.const 58))) ;; ':'
            (then (return (i32.const 0)))
          )
          (if (i32.eqz (call $ndj_skip_value (i32.add (local.get $depth) (i32.const 1))))
            (then (return (i32.const 0)))
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44)) ;; ','
            (then
              (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
              (br $obj)
            )
          )
          (if (i32.eq (local.get $c) (i32.const 125)) ;; '}'
            (then
              (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
              (return (i32.const 1))
            )
          )
          (return (call $ndj_err (i32.const 233)))
        )
      )
    )

    ;; Array
    (if (i32.eq (local.get $c) (i32.const 91)) ;; '['
      (then
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
        (if (i32.eq (call $ndj_peek) (i32.const 93)) ;; ']'
          (then
            (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
            (return (i32.const 1))
          )
        )
        (loop $arr
          (if (i32.eqz (call $ndj_skip_value (i32.add (local.get $depth) (i32.const 1))))
            (then (return (i32.const 0)))
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44)) ;; ','
            (then
              (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
              (br $arr)
            )
          )
          (if (i32.eq (local.get $c) (i32.const 93)) ;; ']'
            (then
              (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
              (return (i32.const 1))
            )
          )
          (return (call $ndj_err (i32.const 234)))
        )
      )
    )

    ;; true / null (4 bytes)
    (if (i32.or (i32.eq (local.get $c) (i32.const 116)) (i32.eq (local.get $c) (i32.const 110)))
      (then
        (if (i32.gt_u (i32.add (local.get $p) (i32.const 4)) (local.get $e))
          (then (return (call $ndj_err (i32.const 235))))
        )
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 4)))
        (return (i32.const 1))
      )
    )

    ;; false (5 bytes)
    (if (i32.eq (local.get $c) (i32.const 102))
      (then
        (if (i32.gt_u (i32.add (local.get $p) (i32.const 5)) (local.get $e))
          (then (return (call $ndj_err (i32.const 236))))
        )
        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 5)))
        (return (i32.const 1))
      )
    )

    ;; Number: '-' or '0'..'9'
    (if (i32.or (i32.eq (local.get $c) (i32.const 45))
                (i32.and (i32.ge_u (local.get $c) (i32.const 48)) (i32.le_u (local.get $c) (i32.const 57))))
      (then
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (block $ndone
          (loop $num
            (br_if $ndone (i32.ge_u (local.get $p) (local.get $e)))
            (local.set $c (i32.load8_u (local.get $p)))
            (if (i32.or
                  (i32.and (i32.ge_u (local.get $c) (i32.const 48)) (i32.le_u (local.get $c) (i32.const 57)))
                  (i32.or
                    (i32.or (i32.eq (local.get $c) (i32.const 46)) (i32.eq (local.get $c) (i32.const 101)))
                    (i32.or (i32.eq (local.get $c) (i32.const 69))
                            (i32.or (i32.eq (local.get $c) (i32.const 43)) (i32.eq (local.get $c) (i32.const 45))))))
              (then
                (local.set $p (i32.add (local.get $p) (i32.const 1)))
                (br $num)
              )
            )
            (br $ndone)
          )
        )
        (global.set $g_ndj_pos (local.get $p))
        (return (i32.const 1))
      )
    )

    (call $ndj_err (i32.const 237))
  )

  ;; ---------------------------------------------------------------------------
  ;; Fast O(1) Key Classifier: ($g_ndj_str_ptr, $g_ndj_str_len) -> key_id (0=other)
  ;; ---------------------------------------------------------------------------
  ;; Read key string + ':' and return key_id (0=unknown/skip, -1=syntax error)
  (func $ndj_read_key (result i32)
    (local $p i32)
    (local $e i32)
    (local $c i32)
    (local $n i32)
    (local $w0 i32)
    (local $w1 i32)
    (local $w i64)
    (local $x1 i64)
    (local $m i64)
    (local $w64 i64)

    ;; Fast path: inline ws check + 8-byte SWAR scan for unescaped known ASCII key followed by ':'
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.lt_u (local.get $p) (local.get $e))
      (then
        (local.set $c (i32.load8_u (local.get $p)))
        (if (i32.le_u (local.get $c) (i32.const 32))
          (then
            (call $ndj_skip_ws)
            (local.set $p (global.get $g_ndj_pos))
          )
        )
        (if (i32.le_u (i32.add (local.get $p) (i32.const 10)) (local.get $e))
          (then
            (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 34)) ;; '"'
              (then
                ;; Ultra-hot top-3 keys: "ie":(3), "app":(17), "lam":(20) in 1 load
                (local.set $w64 (i64.load align=1 (local.get $p)))
                (if (i64.eq (i64.and (local.get $w64) (i64.const 0xFFFFFFFFFF)) (i64.const 0x3A22656922)) ;; '"ie":'
                  (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 5))) (return (i32.const 3)))
                )
                (local.set $w64 (i64.and (local.get $w64) (i64.const 0xFFFFFFFFFFFF)))
                (if (i64.eq (local.get $w64) (i64.const 0x3A2270706122)) ;; '"app":'
                  (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 6))) (return (i32.const 17)))
                )
                (if (i64.eq (local.get $w64) (i64.const 0x3A226D616C22)) ;; '"lam":'
                  (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 6))) (return (i32.const 20)))
                )
                (local.set $w (i64.load align=1 (i32.add (local.get $p) (i32.const 1))))
                ;; Only need has_quote here: exact match against known pure-ASCII keys guarantees no '\' or <0x20!
                (local.set $x1 (i64.xor (local.get $w) (i64.const 0x2222222222222222)))
                (local.set $m
                  (i64.and
                    (i64.and (i64.sub (local.get $x1) (i64.const 0x0101010101010101))
                             (i64.xor (local.get $x1) (i64.const -1)))
                    (i64.const 0x8080808080808080)))
                (if (i64.ne (local.get $m) (i64.const 0))
                  (then
                    (local.set $n (i32.wrap_i64 (i64.shr_u (i64.ctz (local.get $m)) (i64.const 3))))
                    ;; Check immediate ':' right after closing '"'
                    (if (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.add (local.get $n) (i32.const 2)))) (i32.const 58))
                      (then
                        ;; O(1) br_table dispatch directly from register $w by length $n (1..7)
                        ;; Only advance $g_ndj_pos on known-key match; unknown keys fall through to full validator
                        (local.set $w1 (i32.const 0))
                        (block $len0
                          (block $len7
                            (block $len6
                              (block $len5
                                (block $len4
                                  (block $len3
                                    (block $len2
                                      (block $len1
                                        (br_table $len0 $len1 $len2 $len3 $len4 $len5 $len6 $len7 $len0 (local.get $n))
                                      )
                                      ;; len == 1: "i"(7)
                                      (if (i32.eq (i32.and (i32.wrap_i64 (local.get $w)) (i32.const 0xFF)) (i32.const 0x69))
                                        (then (local.set $w1 (i32.const 7)))
                                      )
                                      (br $len0)
                                    )
                                    ;; len == 2: "ie"(3), "fn"(18), "in"(1), "us"(16), "il"(2)
                                    (local.set $w0 (i32.and (i32.wrap_i64 (local.get $w)) (i32.const 0xFFFF)))
                                    (if (i32.eq (local.get $w0) (i32.const 0x6569)) (then (local.set $w1 (i32.const 3)))
                                      (else (if (i32.eq (local.get $w0) (i32.const 0x6E66)) (then (local.set $w1 (i32.const 18)))
                                      (else (if (i32.eq (local.get $w0) (i32.const 0x6E69)) (then (local.set $w1 (i32.const 1)))
                                      (else (if (i32.eq (local.get $w0) (i32.const 0x7375)) (then (local.set $w1 (i32.const 16)))
                                      (else (if (i32.eq (local.get $w0) (i32.const 0x6C69)) (then (local.set $w1 (i32.const 2))))))))))))
                                    (br $len0)
                                  )
                                  ;; len == 3: "app"(17), "arg"(19), "lam"(20), "str"(4), "pre"(6), "def"(37), "num"(5), "idx"(31), "thm"(38), "max"(9)
                                  (local.set $w0 (i32.and (i32.wrap_i64 (local.get $w)) (i32.const 0xFFFFFF)))
                                  (if (i32.eq (local.get $w0) (i32.const 0x707061)) (then (local.set $w1 (i32.const 17)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x677261)) (then (local.set $w1 (i32.const 19)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x6D616C)) (then (local.set $w1 (i32.const 20)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x727473)) (then (local.set $w1 (i32.const 4)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x657270)) (then (local.set $w1 (i32.const 6)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x666564)) (then (local.set $w1 (i32.const 37)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x6D756E)) (then (local.set $w1 (i32.const 5)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x786469)) (then (local.set $w1 (i32.const 31)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x6D6874)) (then (local.set $w1 (i32.const 38)))
                                    (else (if (i32.eq (local.get $w0) (i32.const 0x78616D)) (then (local.set $w1 (i32.const 9))))))))))))))))))))))
                                  (br $len0)
                                )
                                ;; len == 4: "name"(15), "type"(22), "body"(23), "bvar"(12), "proj"(29), "sort"(13), "letE"(25), "expr"(34), "succ"(8), "imax"(10), "meta"(35), "quot"(40), "cidx"(52)
                                (local.set $w0 (i32.wrap_i64 (local.get $w)))
                                (if (i32.eq (local.get $w0) (i32.const 0x656D616E)) (then (local.set $w1 (i32.const 15)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x65707974)) (then (local.set $w1 (i32.const 22)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x79646F62)) (then (local.set $w1 (i32.const 23)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x72617662)) (then (local.set $w1 (i32.const 12)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x6A6F7270)) (then (local.set $w1 (i32.const 29)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x74726F73)) (then (local.set $w1 (i32.const 13)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x4574656C)) (then (local.set $w1 (i32.const 25)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x72707865)) (then (local.set $w1 (i32.const 34)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x63637573)) (then (local.set $w1 (i32.const 8)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x78616D69)) (then (local.set $w1 (i32.const 10)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x6174656D)) (then (local.set $w1 (i32.const 35)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x746F7571)) (then (local.set $w1 (i32.const 40)))
                                  (else (if (i32.eq (local.get $w0) (i32.const 0x78646963)) (then (local.set $w1 (i32.const 52))))))))))))))))))))))))))))
                                (br $len0)
                              )
                              ;; len == 5: "const"(14), "value"(26), "hints"(43), "mdata"(33), "param"(11), "types"(45), "ctors"(47), "axiom"(36), "isRec"(50)
                              (local.set $w64 (i64.and (local.get $w) (i64.const 0xFFFFFFFFFF)))
                              (if (i64.eq (local.get $w64) (i64.const 0x74736E6F63)) (then (local.set $w1 (i32.const 14)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x65756C6176)) (then (local.set $w1 (i32.const 26)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x73746E6968)) (then (local.set $w1 (i32.const 43)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x617461646D)) (then (local.set $w1 (i32.const 33)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x6D61726170)) (then (local.set $w1 (i32.const 11)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x7365707974)) (then (local.set $w1 (i32.const 45)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x73726F7463)) (then (local.set $w1 (i32.const 47)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x6D6F697861)) (then (local.set $w1 (i32.const 36)))
                                (else (if (i64.eq (local.get $w64) (i64.const 0x6365527369)) (then (local.set $w1 (i32.const 50))))))))))))))))))))
                              (br $len0)
                            )
                            ;; len == 6: "struct"(32), "natVal"(27), "strVal"(28), "opaque"(39), "induct"(51)
                            (local.set $w64 (i64.and (local.get $w) (i64.const 0xFFFFFFFFFFFF)))
                            (if (i64.eq (local.get $w64) (i64.const 0x746375727473)) (then (local.set $w1 (i32.const 32)))
                              (else (if (i64.eq (local.get $w64) (i64.const 0x6C615674616E)) (then (local.set $w1 (i32.const 27)))
                              (else (if (i64.eq (local.get $w64) (i64.const 0x6C6156727473)) (then (local.set $w1 (i32.const 28)))
                              (else (if (i64.eq (local.get $w64) (i64.const 0x65757161706F)) (then (local.set $w1 (i32.const 39)))
                              (else (if (i64.eq (local.get $w64) (i64.const 0x746375646E69)) (then (local.set $w1 (i32.const 51))))))))))))
                            (br $len0)
                          )
                          ;; len == 7: "forallE"(21), "regular"(44)
                          (local.set $w64 (i64.and (local.get $w) (i64.const 0xFFFFFFFFFFFFFF)))
                          (if (i64.eq (local.get $w64) (i64.const 0x456C6C61726F66)) (then (local.set $w1 (i32.const 21)))
                            (else (if (i64.eq (local.get $w64) (i64.const 0x72616C75676572)) (then (local.set $w1 (i32.const 44))))))
                        )
                        (if (local.get $w1)
                          (then
                            (global.set $g_ndj_pos (i32.add (local.get $p) (i32.add (local.get $n) (i32.const 3))))
                            (return (local.get $w1))
                          )
                        )
                      )
                    )
                  )
                  (else
                    ;; Fast path for hot 10-byte key "binderInfo":
                    (if (i32.and
                          (i32.le_u (i32.add (local.get $p) (i32.const 13)) (local.get $e))
                          (i32.and
                            (i64.eq (local.get $w) (i64.const 0x6E497265646E6962))
                            (i32.eq (i32.load align=1 (i32.add (local.get $p) (i32.const 9))) (i32.const 0x3A226F66))))
                      (then
                        (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 13)))
                        (return (i32.const 24))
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

    ;; Slow / general path: handles escapes, keys >= 8 bytes, whitespace before ':', EOF
    (if (i32.eqz (call $ndj_read_string))
      (then (return (i32.const -1)))
    )
    (if (i32.eqz (call $ndj_expect (i32.const 58))) ;; ':'
      (then (return (i32.const -1)))
    )
    (local.set $p (global.get $g_ndj_str_ptr))
    (local.set $n (global.get $g_ndj_str_len))

    ;; len == 1: "i"(7)
    (if (i32.eq (local.get $n) (i32.const 1))
      (then
        (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 0x69)) (then (return (i32.const 7))))
        (return (i32.const 0))
      )
    )

    ;; len == 2: "in"(1), "il"(2), "ie"(3), "us"(16), "fn"(18)
    (if (i32.eq (local.get $n) (i32.const 2))
      (then
        (local.set $w0 (i32.load16_u (local.get $p)))
        (if (i32.eq (local.get $w0) (i32.const 0x6569)) (then (return (i32.const 3))))  ;; "ie" (hottest!)
        (if (i32.eq (local.get $w0) (i32.const 0x6E69)) (then (return (i32.const 1))))  ;; "in"
        (if (i32.eq (local.get $w0) (i32.const 0x6E66)) (then (return (i32.const 18)))) ;; "fn"
        (if (i32.eq (local.get $w0) (i32.const 0x7375)) (then (return (i32.const 16)))) ;; "us"
        (if (i32.eq (local.get $w0) (i32.const 0x6C69)) (then (return (i32.const 2))))  ;; "il"
        (return (i32.const 0))
      )
    )

    ;; len == 3: "app"(17), "arg"(19), "str"(4), "pre"(6), "lam"(20), "idx"(31), "def"(37), "thm"(38), "num"(5), "max"(9)
    (if (i32.eq (local.get $n) (i32.const 3))
      (then
        (local.set $w0 (i32.or (i32.load16_u (local.get $p))
                               (i32.shl (i32.load8_u (i32.add (local.get $p) (i32.const 2))) (i32.const 16))))
        (if (i32.eq (local.get $w0) (i32.const 0x707061)) (then (return (i32.const 17)))) ;; "app"
        (if (i32.eq (local.get $w0) (i32.const 0x677261)) (then (return (i32.const 19)))) ;; "arg"
        (if (i32.eq (local.get $w0) (i32.const 0x727473)) (then (return (i32.const 4))))  ;; "str"
        (if (i32.eq (local.get $w0) (i32.const 0x657270)) (then (return (i32.const 6))))  ;; "pre"
        (if (i32.eq (local.get $w0) (i32.const 0x6D616C)) (then (return (i32.const 20)))) ;; "lam"
        (if (i32.eq (local.get $w0) (i32.const 0x786469)) (then (return (i32.const 31)))) ;; "idx"
        (if (i32.eq (local.get $w0) (i32.const 0x666564)) (then (return (i32.const 37)))) ;; "def"
        (if (i32.eq (local.get $w0) (i32.const 0x6D6874)) (then (return (i32.const 38)))) ;; "thm"
        (if (i32.eq (local.get $w0) (i32.const 0x6D756E)) (then (return (i32.const 5))))  ;; "num"
        (if (i32.eq (local.get $w0) (i32.const 0x78616D)) (then (return (i32.const 9))))  ;; "max"
        (return (i32.const 0))
      )
    )

    ;; len == 4
    (if (i32.eq (local.get $n) (i32.const 4))
      (then
        (local.set $w0 (i32.load (local.get $p)))
        (if (i32.eq (local.get $w0) (i32.const 0x656D616E)) (then (return (i32.const 15)))) ;; "name"
        (if (i32.eq (local.get $w0) (i32.const 0x65707974)) (then (return (i32.const 22)))) ;; "type"
        (if (i32.eq (local.get $w0) (i32.const 0x79646F62)) (then (return (i32.const 23)))) ;; "body"
        (if (i32.eq (local.get $w0) (i32.const 0x72617662)) (then (return (i32.const 12)))) ;; "bvar"
        (if (i32.eq (local.get $w0) (i32.const 0x6A6F7270)) (then (return (i32.const 29)))) ;; "proj"
        (if (i32.eq (local.get $w0) (i32.const 0x74726F73)) (then (return (i32.const 13)))) ;; "sort"
        (if (i32.eq (local.get $w0) (i32.const 0x4574656C)) (then (return (i32.const 25)))) ;; "letE"
        (if (i32.eq (local.get $w0) (i32.const 0x72707865)) (then (return (i32.const 34)))) ;; "expr"
        (if (i32.eq (local.get $w0) (i32.const 0x63637573)) (then (return (i32.const 8))))  ;; "succ"
        (if (i32.eq (local.get $w0) (i32.const 0x78616D69)) (then (return (i32.const 10)))) ;; "imax"
        (if (i32.eq (local.get $w0) (i32.const 0x6174656D)) (then (return (i32.const 35)))) ;; "meta"
        (if (i32.eq (local.get $w0) (i32.const 0x746F7571)) (then (return (i32.const 40)))) ;; "quot"
        (if (i32.eq (local.get $w0) (i32.const 0x78646963)) (then (return (i32.const 52)))) ;; "cidx"
        (return (i32.const 0))
      )
    )

    ;; len == 5
    (if (i32.eq (local.get $n) (i32.const 5))
      (then
        (local.set $w0 (i32.load (local.get $p)))
        (local.set $w1 (i32.load8_u (i32.add (local.get $p) (i32.const 4))))
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x736E6F63)) (i32.eq (local.get $w1) (i32.const 0x74))) (then (return (i32.const 14)))) ;; "const"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x756C6176)) (i32.eq (local.get $w1) (i32.const 0x65))) (then (return (i32.const 26)))) ;; "value"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x7461646D)) (i32.eq (local.get $w1) (i32.const 0x61))) (then (return (i32.const 33)))) ;; "mdata"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x61726170)) (i32.eq (local.get $w1) (i32.const 0x6D))) (then (return (i32.const 11)))) ;; "param"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x746E6968)) (i32.eq (local.get $w1) (i32.const 0x73))) (then (return (i32.const 43)))) ;; "hints"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x65707974)) (i32.eq (local.get $w1) (i32.const 0x73))) (then (return (i32.const 45)))) ;; "types"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x726F7463)) (i32.eq (local.get $w1) (i32.const 0x73))) (then (return (i32.const 47)))) ;; "ctors"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x6F697861)) (i32.eq (local.get $w1) (i32.const 0x6D))) (then (return (i32.const 36)))) ;; "axiom"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x65527369)) (i32.eq (local.get $w1) (i32.const 0x63))) (then (return (i32.const 50)))) ;; "isRec"
        (return (i32.const 0))
      )
    )

    ;; len == 6
    (if (i32.eq (local.get $n) (i32.const 6))
      (then
        (local.set $w0 (i32.load (local.get $p)))
        (local.set $w1 (i32.load16_u (i32.add (local.get $p) (i32.const 4))))
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x75727473)) (i32.eq (local.get $w1) (i32.const 0x7463))) (then (return (i32.const 32)))) ;; "struct"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x5674616E)) (i32.eq (local.get $w1) (i32.const 0x6C61))) (then (return (i32.const 27)))) ;; "natVal"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x56727473)) (i32.eq (local.get $w1) (i32.const 0x6C61))) (then (return (i32.const 28)))) ;; "strVal"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x7161706F)) (i32.eq (local.get $w1) (i32.const 0x6575))) (then (return (i32.const 39)))) ;; "opaque"
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x75646E69)) (i32.eq (local.get $w1) (i32.const 0x7463))) (then (return (i32.const 51)))) ;; "induct"
        (return (i32.const 0))
      )
    )

    ;; len == 7: "forallE"(21), "regular"(44)
    (if (i32.eq (local.get $n) (i32.const 7))
      (then
        (local.set $w0 (i32.load (local.get $p)))
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x61726F66))
                     (i32.and (i32.eq (i32.load16_u (i32.add (local.get $p) (i32.const 4))) (i32.const 0x6C6C))
                              (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 6))) (i32.const 0x45))))
          (then (return (i32.const 21)))
        )
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x75676572))
                     (i32.and (i32.eq (i32.load16_u (i32.add (local.get $p) (i32.const 4))) (i32.const 0x616C))
                              (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 6))) (i32.const 0x72))))
          (then (return (i32.const 44)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 8: "typeName"(30)
    (if (i32.eq (local.get $n) (i32.const 8))
      (then
        (if (i32.and (i32.eq (i32.load (local.get $p)) (i32.const 0x65707974))
                     (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x656D614E)))
          (then (return (i32.const 30)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 9: "inductive"(41), "numParams"(49)
    (if (i32.eq (local.get $n) (i32.const 9))
      (then
        (local.set $w0 (i32.load (local.get $p)))
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x75646E69))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x76697463))
                              (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 8))) (i32.const 0x65))))
          (then (return (i32.const 41)))
        )
        (if (i32.and (i32.eq (local.get $w0) (i32.const 0x506D756E))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x6D617261))
                              (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 8))) (i32.const 0x73))))
          (then (return (i32.const 49)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 10: "binderInfo"(24)
    (if (i32.eq (local.get $n) (i32.const 10))
      (then
        (if (i32.and (i32.eq (i32.load (local.get $p)) (i32.const 0x646E6962))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x6E497265))
                              (i32.eq (i32.load16_u (i32.add (local.get $p) (i32.const 8))) (i32.const 0x6F66))))
          (then (return (i32.const 24)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 11: "levelParams"(42)
    (if (i32.eq (local.get $n) (i32.const 11))
      (then
        (if (i32.and (i32.eq (i32.load (local.get $p)) (i32.const 0x6576656C))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x7261506C))
                              (i32.and (i32.eq (i32.load16_u (i32.add (local.get $p) (i32.const 8))) (i32.const 0x6D61))
                                       (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 10))) (i32.const 0x73)))))
          (then (return (i32.const 42)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 13: "inductiveVals"(46)
    (if (i32.eq (local.get $n) (i32.const 13))
      (then
        (if (i32.and (i32.eq (i32.load (local.get $p)) (i32.const 0x75646E69))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x76697463))
                              (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 8))) (i32.const 0x6C615665))
                                       (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 12))) (i32.const 0x73)))))
          (then (return (i32.const 46)))
        )
        (return (i32.const 0))
      )
    )

    ;; len == 15: "constructorVals"(48)
    (if (i32.eq (local.get $n) (i32.const 15))
      (then
        (if (i32.and (i32.eq (i32.load (local.get $p)) (i32.const 0x736E6F63))
                     (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 4))) (i32.const 0x63757274))
                              (i32.and (i32.eq (i32.load (i32.add (local.get $p) (i32.const 8))) (i32.const 0x56726F74))
                                       (i32.and (i32.eq (i32.load16_u (i32.add (local.get $p) (i32.const 12))) (i32.const 0x6C61))
                                                (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 14))) (i32.const 0x73))))))
          (then (return (i32.const 48)))
        )
        (return (i32.const 0))
      )
    )

    (i32.const 0)
  )

  ;; ---------------------------------------------------------------------------
  ;; Array & Enum Value Parsers
  ;; ---------------------------------------------------------------------------

  ;; Parse array of u32s into 0x41400000; returns count (>= 0) or -1 on error.
  ;; If $map_kind == 1: map through $ndj_name_get
  ;; If $map_kind == 2: map through $ndj_lvl_get
  ;; If $map_kind == 0: store raw u32
  (func $ndj_read_u32_array (param $map_kind i32) (result i32)
    (local $cnt i32)
    (local $c i32)
    (local $v i32)
    (if (i32.eqz (call $ndj_expect (i32.const 91))) (then (return (i32.const -1)))) ;; '['
    (if (i32.eq (call $ndj_peek) (i32.const 93)) ;; ']'
      (then
        (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
        (return (i32.const 0))
      )
    )
    (local.set $cnt (i32.const 0))
    (loop $al
      (if (i32.ge_u (local.get $cnt) (i32.const 1048576))
        (then (drop (call $ndj_err (i32.const 240))) (return (i32.const -1)))
      )
      (local.set $v (call $ndj_read_u32))
      (if (i32.eq (local.get $v) (i32.const -1)) (then (return (i32.const -1))))
      (if (i32.eq (local.get $map_kind) (i32.const 1))
        (then
          (local.set $v (call $ndj_name_get (local.get $v)))
          (if (i32.eq (local.get $v) (i32.const -1)) (then (return (i32.const -1))))
        )
        (else
          (if (i32.eq (local.get $map_kind) (i32.const 2))
            (then
              (local.set $v (call $ndj_lvl_get (local.get $v)))
              (if (i32.eq (local.get $v) (i32.const -1)) (then (return (i32.const -1))))
            )
          )
        )
      )
      (i32.store (i32.add (i32.const 0x41400000) (i32.shl (local.get $cnt) (i32.const 2))) (local.get $v))
      (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))
      (local.set $c (call $ndj_peek))
      (if (i32.eq (local.get $c) (i32.const 44)) ;; ','
        (then
          (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
          (br $al)
        )
      )
      (if (i32.eq (local.get $c) (i32.const 93)) ;; ']'
        (then
          (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
          (return (local.get $cnt))
        )
      )
      (drop (call $ndj_err (i32.const 241)))
      (return (i32.const -1))
    )
    (i32.const -1)
  )

  ;; Copy $cnt u32s from 0x41400000 into Aux List Arena; returns aux_off (0 if cnt==0, -1 on OOM)
  (func $ndj_copy_arr_to_aux (param $cnt i32) (result i32)
    (local $off i32)
    (if (i32.eqz (local.get $cnt)) (then (return (i32.const 0))))
    (local.set $off (call $aux_alloc (local.get $cnt)))
    (if (i32.eqz (local.get $off)) (then (return (i32.const -1))))
    (memory.copy (local.get $off) (i32.const 0x41400000) (i32.shl (local.get $cnt) (i32.const 2)))
    (local.get $off)
  )

  ;; Parse binderInfo: "default"(0) | "implicit"(1) | "strictImplicit"(2) | "instImplicit"(3) | int
  (func $ndj_parse_binfo (result i32)
    (local $c i32)
    (local $p i32)
    (local $e i32)
    (local $n i32)
    (local $w i64)
    ;; Fast path for "default" and "implicit" (99% of binderInfo values)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (if (i32.le_u (i32.add (local.get $p) (i32.const 10)) (local.get $e))
      (then
        (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 34)) ;; '"'
          (then
            (local.set $w (i64.load align=1 (i32.add (local.get $p) (i32.const 1))))
            (if (i64.eq (local.get $w) (i64.const 0x22746C7561666564)) ;; 'default"'
              (then
                (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 9)))
                (return (i32.const 0))
              )
            )
            (if (i32.and
                  (i64.eq (local.get $w) (i64.const 0x746963696C706D69)) ;; 'implicit'
                  (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 9))) (i32.const 34))) ;; '"'
              (then
                (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 10)))
                (return (i32.const 1))
              )
            )
          )
        )
      )
    )
    (local.set $c (call $ndj_peek))
    (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
      (then
        (if (i32.eqz (call $ndj_read_string)) (then (return (i32.const -1))))
        (local.set $p (global.get $g_ndj_str_ptr))
        (local.set $n (global.get $g_ndj_str_len))
        (if (i32.eq (local.get $n) (i32.const 7))  (then (return (i32.const 0)))) ;; "default"
        (if (i32.eq (local.get $n) (i32.const 8))  (then (return (i32.const 1)))) ;; "implicit"
        (if (i32.eq (local.get $n) (i32.const 14)) (then (return (i32.const 2)))) ;; "strictImplicit"
        (if (i32.eq (local.get $n) (i32.const 12)) (then (return (i32.const 3)))) ;; "instImplicit"
        (drop (call $ndj_err (i32.const 242)))
        (return (i32.const -1))
      )
    )
    (call $ndj_read_u32)
  )

  ;; Parse reducibility hints: "opaque"->0, "abbrev"->0xFFFFFFFF, {"regular":h}->clamp(h,1,0xFFFFFFFE), int->val
  ;; Returns 1 on success (stores result at 0x02FE0000), 0 on error.
  ;; (Using 0x02FE0000 avoided so we don't collide with lparams: we return via i64 or just return u32?
  ;;  Since 0xFFFFFFFF is a valid hints value (abbrev), return i64: -1i64 on error, else zext(hints)!)
  (func $ndj_parse_hints (result i64)
    (local $c i32)
    (local $p i32)
    (local $n i32)
    (local $kid i32)
    (local $h i32)
    (local.set $c (call $ndj_peek))
    (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
      (then
        (if (i32.eqz (call $ndj_read_string)) (then (return (i64.const -1))))
        (local.set $p (global.get $g_ndj_str_ptr))
        (local.set $n (global.get $g_ndj_str_len))
        (if (i32.eq (local.get $n) (i32.const 6))
          (then
            (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 111)) ;; 'o' "opaque"
              (then (return (i64.const 0)))
            )
            (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 97)) ;; 'a' "abbrev"
              (then (return (i64.const 0xFFFFFFFF)))
            )
          )
        )
        (drop (call $ndj_err (i32.const 243)))
        (return (i64.const -1))
      )
    )
    (if (i32.eq (local.get $c) (i32.const 123)) ;; '{'
      (then
        (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
        (local.set $h (i32.const 1))
        (if (i32.ne (call $ndj_peek) (i32.const 125))
          (then
            (loop $hl
              (local.set $kid (call $ndj_read_key))
              (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i64.const -1))))
              (if (i32.eq (local.get $kid) (i32.const 44)) ;; "regular"
                (then
                  (local.set $h (call $ndj_read_u32))
                  (if (i32.eq (local.get $h) (i32.const -1)) (then (return (i64.const -1))))
                  (if (i32.eqz (local.get $h)) (then (local.set $h (i32.const 1))))
                  (if (i32.eq (local.get $h) (i32.const -1)) (then (local.set $h (i32.const 0xFFFFFFFE))))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i64.const -1))))
                )
              )
              (local.set $c (call $ndj_peek))
              (if (i32.eq (local.get $c) (i32.const 44))
                (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $hl))
              )
              (if (i32.ne (local.get $c) (i32.const 125))
                (then (drop (call $ndj_err (i32.const 244))) (return (i64.const -1)))
              )
            )
          )
        )
        (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) ;; '}'
        (return (i64.extend_i32_u (local.get $h)))
      )
    )
    ;; Integer fallback
    (local.set $h (call $ndj_read_u32))
    (if (i32.eq (local.get $h) (i32.const -1)) (then (return (i64.const -1))))
    (i64.extend_i32_u (local.get $h))
  )

  ;; Parse decimal string (or unquoted int) into LitNat ExprId (fast u64 path + arbitrary-precision limbs)
  (func $ndj_parse_nat_val (result i32)
    (local $p i32)
    (local $len i32)
    (local $i i32)
    (local $d i32)
    (local $acc i64)
    (local $nlimbs i32)
    (local $k i32)
    (local $carry i64)
    (local $t i64)
    (local $off i32)
    (local $c i32)

    (local.set $c (call $ndj_peek))
    (if (i32.eq (local.get $c) (i32.const 34)) ;; '"'
      (then
        (if (i32.eqz (call $ndj_read_string)) (then (return (i32.const 0))))
        (local.set $p (global.get $g_ndj_str_ptr))
        (local.set $len (global.get $g_ndj_str_len))
      )
      (else
        ;; Unquoted decimal digits fallback
        (local.set $p (global.get $g_ndj_pos))
        (local.set $len (i32.const 0))
        (block $udone
          (loop $ul
            (br_if $udone (i32.ge_u (i32.add (local.get $p) (local.get $len)) (global.get $g_ndj_end)))
            (local.set $d (i32.sub (i32.load8_u (i32.add (local.get $p) (local.get $len))) (i32.const 48)))
            (br_if $udone (i32.gt_u (local.get $d) (i32.const 9)))
            (local.set $len (i32.add (local.get $len) (i32.const 1)))
            (br $ul)
          )
        )
        (global.set $g_ndj_pos (i32.add (local.get $p) (local.get $len)))
      )
    )

    (if (i32.eqz (local.get $len))
      (then (return (call $ndj_err (i32.const 245))))
    )

    ;; Fast path: <= 19 decimal digits always fits in unsigned 64-bit
    (if (i32.le_u (local.get $len) (i32.const 19))
      (then
        (local.set $acc (i64.const 0))
        (local.set $i (i32.const 0))
        (loop $f64
          (if (i32.lt_u (local.get $i) (local.get $len))
            (then
              (local.set $d (i32.sub (i32.load8_u (i32.add (local.get $p) (local.get $i))) (i32.const 48)))
              (if (i32.gt_u (local.get $d) (i32.const 9))
                (then (return (call $ndj_err (i32.const 246))))
              )
              (local.set $acc (i64.add (i64.mul (local.get $acc) (i64.const 10)) (i64.extend_i32_u (local.get $d))))
              (local.set $i (i32.add (local.get $i) (i32.const 1)))
              (br $f64)
            )
          )
        )
        (return (call $expr_mk_lit_nat
          (i32.wrap_i64 (local.get $acc))
          (i32.wrap_i64 (i64.shr_u (local.get $acc) (i64.const 32)))))
      )
    )

    ;; Arbitrary-precision decimal -> base 2^32 little-endian limbs in 0x41400000
    (local.set $nlimbs (i32.const 0))
    (local.set $i (i32.const 0))
    (loop $big_outer
      (if (i32.lt_u (local.get $i) (local.get $len))
        (then
          (local.set $d (i32.sub (i32.load8_u (i32.add (local.get $p) (local.get $i))) (i32.const 48)))
          (if (i32.gt_u (local.get $d) (i32.const 9))
            (then (return (call $ndj_err (i32.const 247))))
          )
          (local.set $carry (i64.extend_i32_u (local.get $d)))
          (local.set $k (i32.const 0))
          (loop $big_inner
            (if (i32.lt_u (local.get $k) (local.get $nlimbs))
              (then
                (local.set $t
                  (i64.add
                    (i64.mul
                      (i64.extend_i32_u (i32.load (i32.add (i32.const 0x41400000) (i32.shl (local.get $k) (i32.const 2)))))
                      (i64.const 10))
                    (local.get $carry)))
                (i32.store (i32.add (i32.const 0x41400000) (i32.shl (local.get $k) (i32.const 2))) (i32.wrap_i64 (local.get $t)))
                (local.set $carry (i64.shr_u (local.get $t) (i64.const 32)))
                (local.set $k (i32.add (local.get $k) (i32.const 1)))
                (br $big_inner)
              )
            )
          )
          (if (i64.ne (local.get $carry) (i64.const 0))
            (then
              (if (i32.ge_u (local.get $nlimbs) (i32.const 1048576))
                (then (return (call $ndj_err (i32.const 248))))
              )
              (i32.store (i32.add (i32.const 0x41400000) (i32.shl (local.get $nlimbs) (i32.const 2))) (i32.wrap_i64 (local.get $carry)))
              (local.set $nlimbs (i32.add (local.get $nlimbs) (i32.const 1)))
            )
          )
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $big_outer)
        )
      )
    )

    (if (i32.eqz (local.get $nlimbs))
      (then (return (call $expr_mk_lit_nat (i32.const 0) (i32.const 0))))
    )
    (if (i32.le_u (local.get $nlimbs) (i32.const 2))
      (then (return (call $expr_mk_lit_nat_big (i32.const 0x41400000) (local.get $nlimbs))))
    )
    (local.set $off (call $aux_alloc (local.get $nlimbs)))
    (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
    (memory.copy (local.get $off) (i32.const 0x41400000) (i32.shl (local.get $nlimbs) (i32.const 2)))
    (call $expr_mk_lit_nat_big (local.get $off) (local.get $nlimbs))
  )

  ;; ---------------------------------------------------------------------------
  ;; Primitive Sub-Object Parsers (Names, Levels, Exprs)
  ;; ---------------------------------------------------------------------------

  ;; {"pre": int, "str": string} -> NameId (0 on error)
  (func $ndj_parse_name_str (result i32)
    (local $pre i32)
    (local $str_off i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $pre (i32.const -1))
    (local.set $str_off (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 6)) ;; "pre"
            (then
              (local.set $pre (call $ndj_read_name))
              (if (i32.eq (local.get $pre) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 4)) ;; "str"
                (then
                  (if (i32.eqz (call $ndj_read_string)) (then (return (i32.const 0))))
                  (local.set $str_off (call $str_intern (global.get $g_ndj_str_ptr) (global.get $g_ndj_str_len)))
                  (if (i32.eqz (local.get $str_off)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 250)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eq (local.get $pre) (i32.const -1)) (i32.eqz (local.get $str_off)))
      (then (return (call $ndj_err (i32.const 251))))
    )
    (call $name_mk_str (local.get $pre) (local.get $str_off))
  )

  ;; {"pre": int, "i": int} -> NameId (0 on error)
  (func $ndj_parse_name_num (result i32)
    (local $pre i32)
    (local $num i32)
    (local $has_num i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $pre (i32.const -1))
    (local.set $has_num (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 6)) ;; "pre"
            (then
              (local.set $pre (call $ndj_read_name))
              (if (i32.eq (local.get $pre) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 7)) ;; "i"
                (then
                  (local.set $num (call $ndj_read_u32))
                  (if (i32.eq (local.get $num) (i32.const -1)) (then (return (i32.const 0))))
                  (local.set $has_num (i32.const 1))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 252)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eq (local.get $pre) (i32.const -1)) (i32.eqz (local.get $has_num)))
      (then (return (call $ndj_err (i32.const 253))))
    )
    (call $name_mk_num (local.get $pre) (local.get $num))
  )

  ;; [l1, l2] -> LevelId (-1 on error)
  (func $ndj_parse_lvl_pair (param $is_imax i32) (result i32)
    (local $l1 i32)
    (local $l2 i32)
    (local $res i32)
    (if (i32.eqz (call $ndj_expect (i32.const 91))) (then (return (i32.const -1))))
    (local.set $l1 (call $ndj_read_lvl))
    (if (i32.eq (local.get $l1) (i32.const -1)) (then (return (i32.const -1))))
    (if (i32.eqz (call $ndj_expect (i32.const 44))) (then (return (i32.const -1))))
    (local.set $l2 (call $ndj_read_lvl))
    (if (i32.eq (local.get $l2) (i32.const -1)) (then (return (i32.const -1))))
    (if (i32.eqz (call $ndj_expect (i32.const 93))) (then (return (i32.const -1))))
    (if (local.get $is_imax)
      (then (local.set $res (call $level_mk_imax (local.get $l1) (local.get $l2))))
      (else (local.set $res (call $level_mk_max (local.get $l1) (local.get $l2))))
    )
    (if (call $get_error) (then (return (i32.const -1))))
    (local.get $res)
  )

  ;; {"name": int, "us": [int...]} -> ExprId (0 on error)
  (func $ndj_parse_expr_const (result i32)
    (local $name i32)
    (local $us_off i32)
    (local $us_len i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name (i32.const -1))
    (local.set $us_off (i32.const 0))
    (local.set $us_len (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name (call $ndj_read_name))
              (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 16)) ;; "us"
                (then
                  (local.set $us_len (call $ndj_read_u32_array (i32.const 2)))
                  (if (i32.eq (local.get $us_len) (i32.const -1)) (then (return (i32.const 0))))
                  (local.set $us_off (call $ndj_copy_arr_to_aux (local.get $us_len)))
                  (if (i32.eq (local.get $us_off) (i32.const -1)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 254)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.eq (local.get $name) (i32.const -1)) (then (return (call $ndj_err (i32.const 255)))))
    (call $expr_mk_const (local.get $name) (local.get $us_off) (local.get $us_len))
  )

  ;; {"fn": int, "arg": int} -> ExprId (0 on error)
  (func $ndj_parse_expr_app (result i32)
    (local $fn i32)
    (local $arg i32)
    (local $kid i32)
    (local $c i32)
    (local $p i32)
    (local $e i32)

    ;; Fast path: compact '{"arg":<u32>,"fn":<u32>}' (saves 2x read_key + 2x read_u32 + 3x peek)
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (block $slow_app
      (br_if $slow_app (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
      (br_if $slow_app (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFFFF))
                               (i64.const 0x3A22677261227B))) ;; '{"arg":'
      (local.set $p (i32.add (local.get $p) (i32.const 7)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_app (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $arg (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $d1_done
        (loop $d1
          (br_if $slow_app (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $d1_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $arg (i32.add (i32.mul (local.get $arg) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $d1)
        )
      )
      (br_if $slow_app (i32.gt_u (i32.add (local.get $p) (i32.const 8)) (local.get $e)))
      (br_if $slow_app (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFF))
                               (i64.const 0x3A226E66222C))) ;; ',"fn":'
      (local.set $p (i32.add (local.get $p) (i32.const 6)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_app (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $fn (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $d2_done
        (loop $d2
          (br_if $slow_app (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $d2_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $fn (i32.add (i32.mul (local.get $fn) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $d2)
        )
      )
      (br_if $slow_app (i32.ne (i32.load8_u (local.get $p)) (i32.const 125))) ;; '}'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
      (local.set $fn (call $ndj_expr_get (local.get $fn)))
      (if (i32.eqz (local.get $fn)) (then (return (i32.const 0))))
      (local.set $arg (call $ndj_expr_get (local.get $arg)))
      (if (i32.eqz (local.get $arg)) (then (return (i32.const 0))))
      (return (call $expr_mk_app (local.get $fn) (local.get $arg)))
    )

    (local.set $p (global.get $g_ndj_pos))
    (if (i32.and (i32.lt_u (local.get $p) (global.get $g_ndj_end))
                 (i32.eq (i32.load8_u (local.get $p)) (i32.const 123)))
      (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))))
      (else (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0)))))
    )
    (local.set $fn (i32.const 0))
    (local.set $arg (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 18)) ;; "fn"
            (then
              (local.set $fn (call $ndj_read_expr))
              (if (i32.eqz (local.get $fn)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 19)) ;; "arg"
                (then
                  (local.set $arg (call $ndj_read_expr))
                  (if (i32.eqz (local.get $arg)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                )
              )
            )
          )
          (local.set $p (global.get $g_ndj_pos))
          (if (i32.lt_u (local.get $p) (global.get $g_ndj_end))
            (then
              (local.set $c (i32.load8_u (local.get $p)))
              (if (i32.eq (local.get $c) (i32.const 44))
                (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))) (br $kv))
              )
              (if (i32.le_u (local.get $c) (i32.const 32))
                (then
                  (local.set $c (call $ndj_peek))
                  (if (i32.eq (local.get $c) (i32.const 44))
                    (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
                  )
                )
              )
            )
            (else (local.set $c (i32.const -1)))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 256)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eqz (local.get $fn)) (i32.eqz (local.get $arg)))
      (then (return (call $ndj_err (i32.const 257))))
    )
    (call $expr_mk_app (local.get $fn) (local.get $arg))
  )

  ;; {"name": int, "type": int, "body": int, "binderInfo": ...} -> ExprId (0 on error)
  (func $ndj_parse_expr_binder (param $is_forall i32) (result i32)
    (local $name i32)
    (local $ty i32)
    (local $body i32)
    (local $binfo i32)
    (local $kid i32)
    (local $c i32)
    (local $p i32)
    (local $e i32)
    (local $w i64)

    ;; Fast path: compact '{"binderInfo":"default"|"implicit","body":<u32>,"name":<u32>,"type":<u32>}'
    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))
    (block $slow_bind
      (br_if $slow_bind (i32.gt_u (i32.add (local.get $p) (i32.const 50)) (local.get $e)))
      (br_if $slow_bind (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x7265646E6962227B))) ;; '{"binder'
      (br_if $slow_bind (i64.ne (i64.and (i64.load align=1 (i32.add (local.get $p) (i32.const 8))) (i64.const 0xFFFFFFFFFFFF))
                                (i64.const 0x3A226F666E49))) ;; 'Info":'
      (local.set $p (i32.add (local.get $p) (i32.const 14)))
      (br_if $slow_bind (i32.ne (i32.load8_u (local.get $p)) (i32.const 34))) ;; '"'
      (local.set $w (i64.load align=1 (i32.add (local.get $p) (i32.const 1))))
      (if (i64.eq (local.get $w) (i64.const 0x22746C7561666564)) ;; 'default"'
        (then
          (local.set $binfo (i32.const 0))
          (local.set $p (i32.add (local.get $p) (i32.const 9)))
        )
        (else
          (if (i32.and (i64.eq (local.get $w) (i64.const 0x746963696C706D69)) ;; 'implicit'
                       (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 9))) (i32.const 34)))
            (then
              (local.set $binfo (i32.const 1))
              (local.set $p (i32.add (local.get $p) (i32.const 10)))
            )
            (else
              (if (i32.and (i64.eq (local.get $w) (i64.const 0x6C706D4974736E69)) ;; 'instImpl'
                           (i32.and (i32.eq (i32.load align=1 (i32.add (local.get $p) (i32.const 9))) (i32.const 0x74696369)) ;; 'icit'
                                    (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 13))) (i32.const 34)))) ;; '"'
                (then
                  (local.set $binfo (i32.const 3))
                  (local.set $p (i32.add (local.get $p) (i32.const 14)))
                )
                (else (br $slow_bind))
              )
            )
          )
        )
      )
      ;; ',"body":'
      (br_if $slow_bind (i32.gt_u (i32.add (local.get $p) (i32.const 10)) (local.get $e)))
      (br_if $slow_bind (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x3A2279646F62222C)))
      (local.set $p (i32.add (local.get $p) (i32.const 8)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_bind (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $body (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $db_done
        (loop $db
          (br_if $slow_bind (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $db_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $body (i32.add (i32.mul (local.get $body) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $db)
        )
      )
      ;; ',"name":'
      (br_if $slow_bind (i32.gt_u (i32.add (local.get $p) (i32.const 10)) (local.get $e)))
      (br_if $slow_bind (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x3A22656D616E222C)))
      (local.set $p (i32.add (local.get $p) (i32.const 8)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_bind (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $name (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $dn_done
        (loop $dn
          (br_if $slow_bind (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $dn_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $name (i32.add (i32.mul (local.get $name) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $dn)
        )
      )
      ;; ',"type":'
      (br_if $slow_bind (i32.gt_u (i32.add (local.get $p) (i32.const 10)) (local.get $e)))
      (br_if $slow_bind (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x3A2265707974222C)))
      (local.set $p (i32.add (local.get $p) (i32.const 8)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_bind (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $ty (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $dt_done
        (loop $dt
          (br_if $slow_bind (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $dt_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $ty (i32.add (i32.mul (local.get $ty) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $dt)
        )
      )
      (br_if $slow_bind (i32.ne (i32.load8_u (local.get $p)) (i32.const 125))) ;; '}'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
      (local.set $name (call $ndj_name_get (local.get $name)))
      (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
      (local.set $ty (call $ndj_expr_get (local.get $ty)))
      (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
      (local.set $body (call $ndj_expr_get (local.get $body)))
      (if (i32.eqz (local.get $body)) (then (return (i32.const 0))))
      (if (local.get $is_forall)
        (then (return (call $expr_mk_forall (local.get $name) (local.get $ty) (local.get $body) (local.get $binfo))))
      )
      (return (call $expr_mk_lam (local.get $name) (local.get $ty) (local.get $body) (local.get $binfo)))
    )

    (local.set $p (global.get $g_ndj_pos))
    (if (i32.and (i32.lt_u (local.get $p) (global.get $g_ndj_end))
                 (i32.eq (i32.load8_u (local.get $p)) (i32.const 123)))
      (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))))
      (else (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0)))))
    )
    (local.set $name (i32.const 0))
    (local.set $ty (i32.const 0))
    (local.set $body (i32.const 0))
    (local.set $binfo (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name (call $ndj_read_name))
              (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 22)) ;; "type"
                (then
                  (local.set $ty (call $ndj_read_expr))
                  (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 23)) ;; "body"
                    (then
                      (local.set $body (call $ndj_read_expr))
                      (if (i32.eqz (local.get $body)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eq (local.get $kid) (i32.const 24)) ;; "binderInfo"
                        (then
                          (local.set $binfo (call $ndj_parse_binfo))
                          (if (i32.eq (local.get $binfo) (i32.const -1)) (then (return (i32.const 0))))
                        )
                        (else
                          (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                        )
                      )
                    )
                  )
                )
              )
            )
          )
          (local.set $p (global.get $g_ndj_pos))
          (if (i32.lt_u (local.get $p) (global.get $g_ndj_end))
            (then
              (local.set $c (i32.load8_u (local.get $p)))
              (if (i32.eq (local.get $c) (i32.const 44))
                (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))) (br $kv))
              )
              (if (i32.le_u (local.get $c) (i32.const 32))
                (then
                  (local.set $c (call $ndj_peek))
                  (if (i32.eq (local.get $c) (i32.const 44))
                    (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
                  )
                )
              )
            )
            (else (local.set $c (i32.const -1)))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 258)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eqz (local.get $ty)) (i32.eqz (local.get $body)))
      (then (return (call $ndj_err (i32.const 259))))
    )
    (if (local.get $is_forall)
      (then (return (call $expr_mk_forall (local.get $name) (local.get $ty) (local.get $body) (local.get $binfo))))
    )
    (call $expr_mk_lam (local.get $name) (local.get $ty) (local.get $body) (local.get $binfo))
  )

  ;; {"name": int, "type": int, "value": int, "body": int, ...} -> ExprId (0 on error)
  (func $ndj_parse_expr_let (result i32)
    (local $name i32)
    (local $ty i32)
    (local $val i32)
    (local $body i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name (i32.const 0))
    (local.set $ty (i32.const 0))
    (local.set $val (i32.const 0))
    (local.set $body (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name (call $ndj_read_name))
              (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 22)) ;; "type"
                (then
                  (local.set $ty (call $ndj_read_expr))
                  (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 26)) ;; "value"
                    (then
                      (local.set $val (call $ndj_read_expr))
                      (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eq (local.get $kid) (i32.const 23)) ;; "body"
                        (then
                          (local.set $body (call $ndj_read_expr))
                          (if (i32.eqz (local.get $body)) (then (return (i32.const 0))))
                        )
                        (else
                          (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                        )
                      )
                    )
                  )
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 260)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eqz (local.get $ty)) (i32.or (i32.eqz (local.get $val)) (i32.eqz (local.get $body))))
      (then (return (call $ndj_err (i32.const 261))))
    )
    (call $expr_mk_let (local.get $name) (local.get $ty) (local.get $val) (local.get $body))
  )

  ;; {"typeName"|"type": int, "idx": int, "struct": int} -> ExprId (0 on error)
  (func $ndj_parse_expr_proj (result i32)
    (local $sname i32)
    (local $idx i32)
    (local $has_idx i32)
    (local $st i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $sname (i32.const -1))
    (local.set $has_idx (i32.const 0))
    (local.set $st (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.or (i32.eq (local.get $kid) (i32.const 30)) (i32.eq (local.get $kid) (i32.const 22))) ;; "typeName" | "type"
            (then
              (local.set $sname (call $ndj_read_name))
              (if (i32.eq (local.get $sname) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 31)) ;; "idx"
                (then
                  (local.set $idx (call $ndj_read_u32))
                  (if (i32.eq (local.get $idx) (i32.const -1)) (then (return (i32.const 0))))
                  (local.set $has_idx (i32.const 1))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 32)) ;; "struct"
                    (then
                      (local.set $st (call $ndj_read_expr))
                      (if (i32.eqz (local.get $st)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                    )
                  )
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 262)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.or (i32.eq (local.get $sname) (i32.const -1))
                (i32.or (i32.eqz (local.get $has_idx)) (i32.eqz (local.get $st))))
      (then (return (call $ndj_err (i32.const 263))))
    )
    (call $expr_mk_proj (local.get $sname) (local.get $idx) (local.get $st))
  )

  ;; {"expr": int, "data": ...} -> ExprId (0 on error)
  (func $ndj_parse_expr_mdata (result i32)
    (local $inner i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $inner (i32.const 0))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 34)) ;; "expr"
            (then
              (local.set $inner (call $ndj_read_expr))
              (if (i32.eqz (local.get $inner)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 264)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
    (if (i32.eqz (local.get $inner)) (then (return (call $ndj_err (i32.const 265)))))
    (call $expr_mk_mdata (local.get $inner))
  )

  ;; ---------------------------------------------------------------------------
  ;; Declaration Parsers (v3.0 list-wrapped & v3.1 single-object)
  ;; ---------------------------------------------------------------------------

  ;; Unified parser for single axiom(0), def(1), thm(2), opaque(3) object
  (func $ndj_parse_simple_decl_obj (param $kind i32) (result i32)
    (local $name i32)
    (local $ty i32)
    (local $val i32)
    (local $lp_off i32)
    (local $lp_len i32)
    (local $hints i32)
    (local $h64 i64)
    (local $kid i32)
    (local $c i32)
    (local $ok i32)
    (local $mark i32)
    (local $amark i32)

    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name (i32.const -1))
    (local.set $ty (i32.const 0))
    (local.set $val (i32.const 0))
    (local.set $lp_off (i32.const 0))
    (local.set $lp_len (i32.const 0))
    (local.set $hints (i32.const 0)) ;; default "opaque"

    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name (call $ndj_read_name))
              (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 22)) ;; "type"
                (then
                  (local.set $ty (call $ndj_read_expr))
                  (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 26)) ;; "value"
                    (then
                      (local.set $val (call $ndj_read_expr))
                      (if (i32.eqz (local.get $val)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eq (local.get $kid) (i32.const 42)) ;; "levelParams"
                        (then
                          (local.set $lp_len (call $ndj_read_u32_array (i32.const 1)))
                          (if (i32.eq (local.get $lp_len) (i32.const -1)) (then (return (i32.const 0))))
                          (local.set $lp_off (call $ndj_copy_arr_to_aux (local.get $lp_len)))
                          (if (i32.eq (local.get $lp_off) (i32.const -1)) (then (return (i32.const 0))))
                        )
                        (else
                          (if (i32.eq (local.get $kid) (i32.const 43)) ;; "hints"
                            (then
                              (local.set $h64 (call $ndj_parse_hints))
                              (if (i64.eq (local.get $h64) (i64.const -1)) (then (return (i32.const 0))))
                              (local.set $hints (i32.wrap_i64 (local.get $h64)))
                            )
                            (else
                              (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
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
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 266)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))

    (if (i32.or (i32.eq (local.get $name) (i32.const -1)) (i32.eqz (local.get $ty)))
      (then (return (call $ndj_err (i32.const 267))))
    )

    (local.set $mark (call $expr_mark))
    (local.set $amark (call $aux_mark))
    (global.set $g_decl_mark (local.get $mark))
    (if (i32.eqz (local.get $kind)) ;; axiom
      (then
        (local.set $ok (call $add_axiom (local.get $name) (local.get $lp_off) (local.get $lp_len) (local.get $ty)))
      )
      (else
        (if (i32.eqz (local.get $val))
          (then
            (global.set $g_decl_mark (i32.const 0x7FFFFFFF))
            (return (call $ndj_err (i32.const 268)))
          )
        )
        (if (i32.eq (local.get $kind) (i32.const 1)) ;; def
          (then
            (local.set $ok (call $add_def (local.get $name) (local.get $lp_off) (local.get $lp_len)
                                          (local.get $ty) (local.get $val) (local.get $hints)))
          )
          (else
            (if (i32.eq (local.get $kind) (i32.const 2)) ;; thm
              (then
                (local.set $ok (call $add_thm (local.get $name) (local.get $lp_off) (local.get $lp_len)
                                              (local.get $ty) (local.get $val)))
              )
              (else ;; opaque
                (local.set $ok (call $add_opaque (local.get $name) (local.get $lp_off) (local.get $lp_len)
                                                 (local.get $ty) (local.get $val)))
              )
            )
          )
        )
      )
    )
    ;; Reclaim transient Exprs & Aux in O(1) while $g_decl_mark == $mark
    ;; (transient Exprs never entered global Expr HT 0x44000000!)
    (if (i32.gt_u (global.get $g_expr_cnt) (local.get $mark))
      (then (call $expr_reclaim_fast (local.get $mark)))
    )
    (call $aux_reclaim (local.get $amark))
    (global.set $g_decl_mark (i32.const 0x7FFFFFFF))
    (if (i32.eqz (local.get $ok)) (then (return (i32.const 0))))
    (global.set $g_ndj_decls (i32.add (global.get $g_ndj_decls) (i32.const 1)))
    (i32.const 1)
  )

  ;; Parse single quot object: first calls $add_quot(), subsequent verify $env_find(name) != 0
  (func $ndj_parse_quot_obj (result i32)
    (local $name i32)
    (local $kid i32)
    (local $c i32)
    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name (i32.const -1))
    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name (call $ndj_read_name))
              (if (i32.eq (local.get $name) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 270)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))

    (if (i32.eqz (global.get $g_ndj_quot_emitted))
      (then
        (if (i32.eqz (call $add_quot)) (then (return (i32.const 0))))
        (global.set $g_ndj_quot_emitted (i32.const 1))
        (global.set $g_ndj_decls (i32.add (global.get $g_ndj_decls) (i32.const 1)))
      )
      (else
        (if (i32.ne (local.get $name) (i32.const -1))
          (then
            (if (i32.eqz (call $env_find (local.get $name)))
              (then
                (call $set_error (i32.const 2) (local.get $name) (global.get $g_ndj_line))
                (return (i32.const 0))
              )
            )
          )
        )
      )
    )
    (i32.const 1)
  )

  ;; ---------------------------------------------------------------------------
  ;; Inductive & Mutual Inductive Parser
  ;; ---------------------------------------------------------------------------
  ;; Type record at 0x41800000 + idx*64 (max 32,768):
  ;;   +0:  name_raw
  ;;   +4:  name_id
  ;;   +8:  type_id
  ;;   +12: num_params
  ;;   +16: is_rec
  ;;   +20: lp_off
  ;;   +24: lp_len
  ;;   +28: has_ctors_field (0 or 1)
  ;;   +32: ctors_list_ptr (byte offset in 0x41C00000..0x41FFFFF0)
  ;;   +36: ctors_list_len
  ;;
  ;; Ctor record at 0x41A00000 + idx*32 (max 65,536):
  ;;   +0:  name_raw
  ;;   +4:  name_id
  ;;   +8:  type_id
  ;;   +12: induct_raw
  ;;   +16: cidx

  (func $ndj_parse_ind_type_obj (param $rec i32) (result i32)
    (local $name_raw i32)
    (local $name_id i32)
    (local $ty i32)
    (local $num_params i32)
    (local $is_rec i32)
    (local $lp_off i32)
    (local $lp_len i32)
    (local $has_ctors i32)
    (local $c_ptr i32)
    (local $c_len i32)
    (local $bytes i32)
    (local $kid i32)
    (local $c i32)

    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name_raw (i32.const -1))
    (local.set $name_id (i32.const -1))
    (local.set $ty (i32.const 0))
    (local.set $num_params (i32.const 0))
    (local.set $is_rec (i32.const 0))
    (local.set $lp_off (i32.const 0))
    (local.set $lp_len (i32.const 0))
    (local.set $has_ctors (i32.const 0))
    (local.set $c_ptr (i32.const 0))
    (local.set $c_len (i32.const 0))

    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name_raw (call $ndj_read_u32))
              (if (i32.eq (local.get $name_raw) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $name_id (call $ndj_name_get (local.get $name_raw)))
              (if (i32.eq (local.get $name_id) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 22)) ;; "type"
                (then
                  (local.set $ty (call $ndj_read_expr))
                  (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 49)) ;; "numParams"
                    (then
                      (local.set $num_params (call $ndj_read_u32))
                      (if (i32.eq (local.get $num_params) (i32.const -1)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eq (local.get $kid) (i32.const 50)) ;; "isRec"
                        (then
                          (local.set $is_rec (call $ndj_read_bool))
                          (if (i32.eq (local.get $is_rec) (i32.const -1)) (then (return (i32.const 0))))
                        )
                        (else
                          (if (i32.eq (local.get $kid) (i32.const 42)) ;; "levelParams"
                            (then
                              (local.set $lp_len (call $ndj_read_u32_array (i32.const 1)))
                              (if (i32.eq (local.get $lp_len) (i32.const -1)) (then (return (i32.const 0))))
                              (local.set $lp_off (call $ndj_copy_arr_to_aux (local.get $lp_len)))
                              (if (i32.eq (local.get $lp_off) (i32.const -1)) (then (return (i32.const 0))))
                            )
                            (else
                              (if (i32.eq (local.get $kid) (i32.const 47)) ;; "ctors"
                                (then
                                  (local.set $c_len (call $ndj_read_u32_array (i32.const 0)))
                                  (if (i32.eq (local.get $c_len) (i32.const -1)) (then (return (i32.const 0))))
                                  (local.set $has_ctors (i32.const 1))
                                  (local.set $c_ptr (global.get $g_ndj_ctor_ids_ptr))
                                  (local.set $bytes (i32.shl (local.get $c_len) (i32.const 2)))
                                  (if (i32.gt_u (i32.add (local.get $c_ptr) (local.get $bytes)) (i32.const 0x41FFFFF0))
                                    (then (return (call $ndj_err (i32.const 272))))
                                  )
                                  (if (local.get $bytes)
                                    (then (memory.copy (local.get $c_ptr) (i32.const 0x41400000) (local.get $bytes)))
                                  )
                                  (global.set $g_ndj_ctor_ids_ptr (i32.add (local.get $c_ptr) (local.get $bytes)))
                                )
                                (else
                                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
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
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 273)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))

    (if (i32.or (i32.eq (local.get $name_raw) (i32.const -1)) (i32.eqz (local.get $ty)))
      (then (return (call $ndj_err (i32.const 274))))
    )
    (i32.store (local.get $rec) (local.get $name_raw))
    (i32.store (i32.add (local.get $rec) (i32.const 4)) (local.get $name_id))
    (i32.store (i32.add (local.get $rec) (i32.const 8)) (local.get $ty))
    (i32.store (i32.add (local.get $rec) (i32.const 12)) (local.get $num_params))
    (i32.store (i32.add (local.get $rec) (i32.const 16)) (local.get $is_rec))
    (i32.store (i32.add (local.get $rec) (i32.const 20)) (local.get $lp_off))
    (i32.store (i32.add (local.get $rec) (i32.const 24)) (local.get $lp_len))
    (i32.store (i32.add (local.get $rec) (i32.const 28)) (local.get $has_ctors))
    (i32.store (i32.add (local.get $rec) (i32.const 32)) (local.get $c_ptr))
    (i32.store (i32.add (local.get $rec) (i32.const 36)) (local.get $c_len))
    (i32.const 1)
  )

  (func $ndj_parse_ind_ctor_obj (param $rec i32) (result i32)
    (local $name_raw i32)
    (local $name_id i32)
    (local $ty i32)
    (local $induct_raw i32)
    (local $cidx i32)
    (local $kid i32)
    (local $c i32)

    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (local.set $name_raw (i32.const -1))
    (local.set $name_id (i32.const -1))
    (local.set $ty (i32.const 0))
    (local.set $induct_raw (i32.const -1))
    (local.set $cidx (i32.const 0))

    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.eq (local.get $kid) (i32.const 15)) ;; "name"
            (then
              (local.set $name_raw (call $ndj_read_u32))
              (if (i32.eq (local.get $name_raw) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $name_id (call $ndj_name_get (local.get $name_raw)))
              (if (i32.eq (local.get $name_id) (i32.const -1)) (then (return (i32.const 0))))
            )
            (else
              (if (i32.eq (local.get $kid) (i32.const 22)) ;; "type"
                (then
                  (local.set $ty (call $ndj_read_expr))
                  (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
                )
                (else
                  (if (i32.eq (local.get $kid) (i32.const 51)) ;; "induct"
                    (then
                      (local.set $induct_raw (call $ndj_read_u32))
                      (if (i32.eq (local.get $induct_raw) (i32.const -1)) (then (return (i32.const 0))))
                    )
                    (else
                      (if (i32.eq (local.get $kid) (i32.const 52)) ;; "cidx"
                        (then
                          (local.set $cidx (call $ndj_read_u32))
                          (if (i32.eq (local.get $cidx) (i32.const -1)) (then (return (i32.const 0))))
                        )
                        (else
                          (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                        )
                      )
                    )
                  )
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 275)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))

    (if (i32.or (i32.eq (local.get $name_raw) (i32.const -1)) (i32.eqz (local.get $ty)))
      (then (return (call $ndj_err (i32.const 276))))
    )
    (i32.store (local.get $rec) (local.get $name_raw))
    (i32.store (i32.add (local.get $rec) (i32.const 4)) (local.get $name_id))
    (i32.store (i32.add (local.get $rec) (i32.const 8)) (local.get $ty))
    (i32.store (i32.add (local.get $rec) (i32.const 12)) (local.get $induct_raw))
    (i32.store (i32.add (local.get $rec) (i32.const 16)) (local.get $cidx))
    (i32.const 1)
  )

  ;; Build Aux List Arena [ctor_name_id, ctor_type_id] pairs for type record $trec.
  ;; Writes count to 0x41400000 and returns ctors_off (0 if count==0, -1 on error).
  (func $ndj_build_type_ctors (param $trec i32) (param $num_ctors_all i32) (result i32)
    (local $has_ctors i32)
    (local $c_ptr i32)
    (local $c_len i32)
    (local $off i32)
    (local $i i32)
    (local $j i32)
    (local $cn i32)
    (local $crec i32)
    (local $found i32)
    (local $t_name_raw i32)
    (local $cnt i32)
    (local $ci i32)
    (local $cj i32)
    (local $key_idx i32)
    (local $key_cidx i32)

    (local.set $has_ctors (i32.load (i32.add (local.get $trec) (i32.const 28))))
    (if (local.get $has_ctors)
      (then
        (local.set $c_ptr (i32.load (i32.add (local.get $trec) (i32.const 32))))
        (local.set $c_len (i32.load (i32.add (local.get $trec) (i32.const 36))))
        (i32.store (i32.const 0x41400000) (local.get $c_len))
        (if (i32.eqz (local.get $c_len)) (then (return (i32.const 0))))
        (local.set $off (call $aux_alloc (i32.shl (local.get $c_len) (i32.const 1))))
        (if (i32.eqz (local.get $off)) (then (return (i32.const -1))))
        (local.set $i (i32.const 0))
        (loop $cl
          (if (i32.lt_u (local.get $i) (local.get $c_len))
            (then
              (local.set $cn (i32.load (i32.add (local.get $c_ptr) (i32.shl (local.get $i) (i32.const 2)))))
              (local.set $found (i32.const 0))
              (local.set $j (i32.const 0))
              (block $fnd
                (loop $sl
                  (br_if $fnd (i32.ge_u (local.get $j) (local.get $num_ctors_all)))
                  (local.set $crec (i32.add (i32.const 0x41A00000) (i32.shl (local.get $j) (i32.const 5))))
                  (if (i32.eq (i32.load (local.get $crec)) (local.get $cn))
                    (then
                      (i32.store (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 3)))
                                 (i32.load (i32.add (local.get $crec) (i32.const 4))))
                      (i32.store (i32.add (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4))
                                 (i32.load (i32.add (local.get $crec) (i32.const 8))))
                      (local.set $found (i32.const 1))
                      (br $fnd)
                    )
                  )
                  (local.set $j (i32.add (local.get $j) (i32.const 1)))
                  (br $sl)
                )
              )
              (if (i32.eqz (local.get $found))
                (then (drop (call $ndj_err (i32.const 277))) (return (i32.const -1)))
              )
              (local.set $i (i32.add (local.get $i) (i32.const 1)))
              (br $cl)
            )
          )
        )
        (return (local.get $off))
      )
    )

    ;; Fallback: group by c.induct == t.name_raw, sorted by c.cidx using scratch 0x41400004..
    (local.set $t_name_raw (i32.load (local.get $trec)))
    (local.set $cnt (i32.const 0))
    (local.set $j (i32.const 0))
    (loop $gl
      (if (i32.lt_u (local.get $j) (local.get $num_ctors_all))
        (then
          (local.set $crec (i32.add (i32.const 0x41A00000) (i32.shl (local.get $j) (i32.const 5))))
          (if (i32.eq (i32.load (i32.add (local.get $crec) (i32.const 12))) (local.get $t_name_raw))
            (then
              (i32.store (i32.add (i32.const 0x41400004) (i32.shl (local.get $cnt) (i32.const 2))) (local.get $j))
              (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))
            )
          )
          (local.set $j (i32.add (local.get $j) (i32.const 1)))
          (br $gl)
        )
      )
    )
    (i32.store (i32.const 0x41400000) (local.get $cnt))
    (if (i32.eqz (local.get $cnt)) (then (return (i32.const 0))))

    ;; Insertion sort indices by cidx
    (local.set $i (i32.const 1))
    (loop $isort_o
      (if (i32.lt_u (local.get $i) (local.get $cnt))
        (then
          (local.set $key_idx (i32.load (i32.add (i32.const 0x41400004) (i32.shl (local.get $i) (i32.const 2)))))
          (local.set $key_cidx (i32.load (i32.add (i32.add (i32.const 0x41A00000) (i32.shl (local.get $key_idx) (i32.const 5))) (i32.const 16))))
          (local.set $j (local.get $i))
          (block $idone
            (loop $isort_i
              (br_if $idone (i32.eqz (local.get $j)))
              (local.set $cj (i32.load (i32.add (i32.const 0x41400004) (i32.shl (i32.sub (local.get $j) (i32.const 1)) (i32.const 2)))))
              (local.set $ci (i32.load (i32.add (i32.add (i32.const 0x41A00000) (i32.shl (local.get $cj) (i32.const 5))) (i32.const 16))))
              (br_if $idone (i32.le_u (local.get $ci) (local.get $key_cidx)))
              (i32.store (i32.add (i32.const 0x41400004) (i32.shl (local.get $j) (i32.const 2))) (local.get $cj))
              (local.set $j (i32.sub (local.get $j) (i32.const 1)))
              (br $isort_i)
            )
          )
          (i32.store (i32.add (i32.const 0x41400004) (i32.shl (local.get $j) (i32.const 2))) (local.get $key_idx))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $isort_o)
        )
      )
    )

    ;; Emit sorted ctors into Aux List Arena
    (local.set $off (call $aux_alloc (i32.shl (local.get $cnt) (i32.const 1))))
    (if (i32.eqz (local.get $off)) (then (return (i32.const -1))))
    (local.set $i (i32.const 0))
    (loop $el
      (if (i32.lt_u (local.get $i) (local.get $cnt))
        (then
          (local.set $j (i32.load (i32.add (i32.const 0x41400004) (i32.shl (local.get $i) (i32.const 2)))))
          (local.set $crec (i32.add (i32.const 0x41A00000) (i32.shl (local.get $j) (i32.const 5))))
          (i32.store (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 3)))
                     (i32.load (i32.add (local.get $crec) (i32.const 4))))
          (i32.store (i32.add (i32.add (local.get $off) (i32.shl (local.get $i) (i32.const 3))) (i32.const 4))
                     (i32.load (i32.add (local.get $crec) (i32.const 8))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $el)
        )
      )
    )
    (local.get $off)
  )

  ;; Parse {"types"|"inductiveVals": [...], "ctors"|"constructorVals": [...], "recs": ...}
  (func $ndj_parse_inductive_obj (result i32)
    (local $num_types i32)
    (local $num_ctors i32)
    (local $kid i32)
    (local $c i32)
    (local $t0 i32)
    (local $trec i32)
    (local $ctors_off i32)
    (local $n_ctors i32)
    (local $inds_off i32)
    (local $ind_rec i32)
    (local $is_rec i32)
    (local $i i32)

    (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0))))
    (global.set $g_ndj_ctor_ids_ptr (i32.const 0x41C00000))
    (local.set $num_types (i32.const 0))
    (local.set $num_ctors (i32.const 0))

    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))
          (if (i32.or (i32.eq (local.get $kid) (i32.const 45)) (i32.eq (local.get $kid) (i32.const 46))) ;; "types" | "inductiveVals"
            (then
              (if (i32.eqz (call $ndj_expect (i32.const 91))) (then (return (i32.const 0))))
              (if (i32.ne (call $ndj_peek) (i32.const 93))
                (then
                  (loop $tl
                    (if (i32.ge_u (local.get $num_types) (i32.const 32768)) (then (return (call $ndj_err (i32.const 278)))))
                    (if (i32.eqz (call $ndj_parse_ind_type_obj (i32.add (i32.const 0x41800000) (i32.shl (local.get $num_types) (i32.const 6)))))
                      (then (return (i32.const 0)))
                    )
                    (local.set $num_types (i32.add (local.get $num_types) (i32.const 1)))
                    (local.set $c (call $ndj_peek))
                    (if (i32.eq (local.get $c) (i32.const 44))
                      (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $tl))
                    )
                    (if (i32.ne (local.get $c) (i32.const 93)) (then (return (call $ndj_err (i32.const 279)))))
                  )
                )
              )
              (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
            )
            (else
              (if (i32.or (i32.eq (local.get $kid) (i32.const 47)) (i32.eq (local.get $kid) (i32.const 48))) ;; "ctors" | "constructorVals"
                (then
                  (if (i32.eqz (call $ndj_expect (i32.const 91))) (then (return (i32.const 0))))
                  (if (i32.ne (call $ndj_peek) (i32.const 93))
                    (then
                      (loop $cl
                        (if (i32.ge_u (local.get $num_ctors) (i32.const 65536)) (then (return (call $ndj_err (i32.const 280)))))
                        (if (i32.eqz (call $ndj_parse_ind_ctor_obj (i32.add (i32.const 0x41A00000) (i32.shl (local.get $num_ctors) (i32.const 5)))))
                          (then (return (i32.const 0)))
                        )
                        (local.set $num_ctors (i32.add (local.get $num_ctors) (i32.const 1)))
                        (local.set $c (call $ndj_peek))
                        (if (i32.eq (local.get $c) (i32.const 44))
                          (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $cl))
                        )
                        (if (i32.ne (local.get $c) (i32.const 93)) (then (return (call $ndj_err (i32.const 281)))))
                      )
                    )
                  )
                  (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
                )
                (else
                  (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
                )
              )
            )
          )
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 282)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))

    (if (i32.eqz (local.get $num_types))
      (then (return (call $ndj_err (i32.const 283))))
    )

    ;; Single inductive
    (if (i32.eq (local.get $num_types) (i32.const 1))
      (then
        (local.set $t0 (i32.const 0x41800000))
        (local.set $ctors_off (call $ndj_build_type_ctors (local.get $t0) (local.get $num_ctors)))
        (if (i32.eq (local.get $ctors_off) (i32.const -1)) (then (return (i32.const 0))))
        (local.set $n_ctors (i32.load (i32.const 0x41400000)))
        (if (i32.eqz (call $add_inductive
                       (i32.load (i32.add (local.get $t0) (i32.const 4)))   ;; name
                       (i32.load (i32.add (local.get $t0) (i32.const 20)))  ;; lp_off
                       (i32.load (i32.add (local.get $t0) (i32.const 24)))  ;; lp_len
                       (i32.load (i32.add (local.get $t0) (i32.const 12)))  ;; num_params
                       (i32.load (i32.add (local.get $t0) (i32.const 8)))   ;; type
                       (local.get $ctors_off)
                       (local.get $n_ctors)
                       (i32.load (i32.add (local.get $t0) (i32.const 16))))) ;; is_rec
          (then (return (i32.const 0)))
        )
        (global.set $g_ndj_decls (i32.add (global.get $g_ndj_decls) (i32.const 1)))
        (return (i32.const 1))
      )
    )

    ;; Mutual inductive
    (local.set $inds_off (call $aux_alloc (i32.shl (local.get $num_types) (i32.const 2))))
    (if (i32.eqz (local.get $inds_off)) (then (return (i32.const 0))))
    (local.set $is_rec (i32.const 0))
    (local.set $i (i32.const 0))
    (loop $ml
      (if (i32.lt_u (local.get $i) (local.get $num_types))
        (then
          (local.set $trec (i32.add (i32.const 0x41800000) (i32.shl (local.get $i) (i32.const 6))))
          (if (i32.load (i32.add (local.get $trec) (i32.const 16))) (then (local.set $is_rec (i32.const 1))))
          (local.set $ctors_off (call $ndj_build_type_ctors (local.get $trec) (local.get $num_ctors)))
          (if (i32.eq (local.get $ctors_off) (i32.const -1)) (then (return (i32.const 0))))
          (local.set $n_ctors (i32.load (i32.const 0x41400000)))
          (local.set $ind_rec (i32.add (local.get $inds_off) (i32.shl (local.get $i) (i32.const 4))))
          (i32.store (local.get $ind_rec) (i32.load (i32.add (local.get $trec) (i32.const 4))))
          (i32.store (i32.add (local.get $ind_rec) (i32.const 4)) (i32.load (i32.add (local.get $trec) (i32.const 8))))
          (i32.store (i32.add (local.get $ind_rec) (i32.const 8)) (local.get $ctors_off))
          (i32.store (i32.add (local.get $ind_rec) (i32.const 12)) (local.get $n_ctors))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $ml)
        )
      )
    )

    (local.set $t0 (i32.const 0x41800000))
    (if (i32.eqz (call $add_mutual_inductive
                   (i32.load (i32.add (local.get $t0) (i32.const 20))) ;; lp_off
                   (i32.load (i32.add (local.get $t0) (i32.const 24))) ;; lp_len
                   (i32.load (i32.add (local.get $t0) (i32.const 12))) ;; num_params
                   (local.get $inds_off)
                   (local.get $num_types)
                   (local.get $is_rec)))
      (then (return (i32.const 0)))
    )
    (global.set $g_ndj_decls (i32.add (global.get $g_ndj_decls) (local.get $num_types)))
    (i32.const 1)
  )

  ;; Unified single-object or v3.0 array wrapper for decls:
  ;; mode 0..3 = simple_decl (axiom/def/thm/opaque), 4 = quot, 5 = inductive
  (func $ndj_parse_decl_one (param $mode i32) (result i32)
    (if (i32.lt_u (local.get $mode) (i32.const 4))
      (then (return (call $ndj_parse_simple_decl_obj (local.get $mode))))
    )
    (if (i32.eq (local.get $mode) (i32.const 4))
      (then (return (call $ndj_parse_quot_obj)))
    )
    (call $ndj_parse_inductive_obj)
  )

  (func $ndj_parse_decl (param $mode i32) (result i32)
    (local $c i32)
    (local.set $c (call $ndj_peek))
    (if (i32.eq (local.get $c) (i32.const 91)) ;; '['
      (then
        (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
        (if (i32.eq (call $ndj_peek) (i32.const 93))
          (then
            (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1)))
            (return (i32.const 1))
          )
        )
        (loop $al
          (if (i32.eqz (call $ndj_parse_decl_one (local.get $mode))) (then (return (i32.const 0))))
          (local.set $c (call $ndj_peek))
          (if (i32.eq (local.get $c) (i32.const 44))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $al))
          )
          (if (i32.eq (local.get $c) (i32.const 93))
            (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (return (i32.const 1)))
          )
          (return (call $ndj_err (i32.const 269)))
        )
      )
    )
    (call $ndj_parse_decl_one (local.get $mode))
  )

  ;; ---------------------------------------------------------------------------
  ;; Top-Level NDJSON Object Parser (handles keys in ANY order, O(1) br_table dispatch!)
  ;; ---------------------------------------------------------------------------
  ;; kind_tag: 0=none, 1=name("in"), 2=level("il"), 3=expr("ie"), 4=meta/decl
  (func $ndj_parse_line (result i32)
    (local $id_kind i32)
    (local $id_val i32)
    (local $res_kind i32)
    (local $res_val i32)
    (local $kid i32)
    (local $c i32)
    (local $p i32)
    (local $e i32)
    (local $tmp i32)
    (local $off i32)

    (local.set $p (global.get $g_ndj_pos))
    (local.set $e (global.get $g_ndj_end))

    ;; Ultra-fast single-pass path for '{"app":{"arg":<u32>,"fn":<u32>},"ie":<u32>}' (>50% of NDJSON lines!)
    (block $slow_line
      (br_if $slow_line (i32.gt_u (i32.add (local.get $p) (i32.const 30)) (local.get $e)))
      (br_if $slow_line (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x7B3A22707061227B))) ;; '{"app":{'
      (br_if $slow_line (i64.ne (i64.and (i64.load align=1 (i32.add (local.get $p) (i32.const 8))) (i64.const 0xFFFFFFFFFFFF))
                                (i64.const 0x3A2267726122))) ;; '"arg":'
      (local.set $p (i32.add (local.get $p) (i32.const 14)))
      ;; Parse <arg>
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_line (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $tmp (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $fa_done
        (loop $fa
          (br_if $slow_line (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $fa_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $tmp (i32.add (i32.mul (local.get $tmp) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $fa)
        )
      )
      ;; ',"fn":'
      (br_if $slow_line (i32.gt_u (i32.add (local.get $p) (i32.const 8)) (local.get $e)))
      (br_if $slow_line (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFF))
                                (i64.const 0x3A226E66222C)))
      (local.set $p (i32.add (local.get $p) (i32.const 6)))
      ;; Parse <fn>
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_line (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $off (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $ff_done
        (loop $ff
          (br_if $slow_line (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $ff_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $off (i32.add (i32.mul (local.get $off) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $ff)
        )
      )
      ;; '},"ie":'
      (br_if $slow_line (i32.gt_u (i32.add (local.get $p) (i32.const 9)) (local.get $e)))
      (br_if $slow_line (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFFFF))
                                (i64.const 0x3A226569222C7D)))
      (local.set $p (i32.add (local.get $p) (i32.const 7)))
      ;; Parse <ie>
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $slow_line (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $id_val (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $fi_done
        (loop $fi
          (br_if $slow_line (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $fi_done (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $id_val (i32.add (i32.mul (local.get $id_val) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $fi)
        )
      )
      (br_if $slow_line (i32.ne (i32.load8_u (local.get $p)) (i32.const 125))) ;; '}'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
      (local.set $off (call $ndj_expr_get (local.get $off)))
      (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
      (local.set $tmp (call $ndj_expr_get (local.get $tmp)))
      (if (i32.eqz (local.get $tmp)) (then (return (i32.const 0))))
      (local.set $res_val (call $expr_mk_app_ndj (local.get $off) (local.get $tmp)))
      (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
      (return (call $ndj_expr_set (local.get $id_val) (local.get $res_val)))
    )

    ;; Fast path 2: '{"ie":<u32>,"lam":<binder>}' (~9% of NDJSON lines)
    (local.set $p (global.get $g_ndj_pos))
    (block $not_ie_lam
      (br_if $not_ie_lam (i32.gt_u (i32.add (local.get $p) (i32.const 64)) (local.get $e)))
      (br_if $not_ie_lam (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFF))
                                 (i64.const 0x3A226569227B))) ;; '{"ie":'
      (local.set $p (i32.add (local.get $p) (i32.const 6)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $not_ie_lam (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $id_val (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $il_d
        (loop $il_l
          (br_if $not_ie_lam (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $il_d (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $id_val (i32.add (i32.mul (local.get $id_val) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $il_l)
        )
      )
      (br_if $not_ie_lam (i32.gt_u (i32.add (local.get $p) (i32.const 10)) (local.get $e)))
      (br_if $not_ie_lam (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFFFF))
                                 (i64.const 0x3A226D616C222C))) ;; ',"lam":'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 7)))
      (local.set $res_val (call $ndj_parse_expr_binder (i32.const 0)))
      (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
      (local.set $p (global.get $g_ndj_pos))
      (if (i32.and (i32.lt_u (local.get $p) (local.get $e))
                   (i32.eq (i32.load8_u (local.get $p)) (i32.const 125))) ;; '}'
        (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))))
        (else (if (i32.eqz (call $ndj_expect (i32.const 125))) (then (return (i32.const 0)))))
      )
      (return (call $ndj_expr_set (local.get $id_val) (local.get $res_val)))
    )

    ;; Fast path 3: '{"forallE":<binder>,"ie":<u32>}' (~5.5% of NDJSON lines)
    (local.set $p (global.get $g_ndj_pos))
    (block $not_forall
      (br_if $not_forall (i32.gt_u (i32.add (local.get $p) (i32.const 64)) (local.get $e)))
      (br_if $not_forall (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x6C6C61726F66227B))) ;; '{"forall'
      (br_if $not_forall (i32.ne (i32.and (i32.load align=1 (i32.add (local.get $p) (i32.const 8))) (i32.const 0xFFFFFF))
                                 (i32.const 0x3A2245))) ;; 'E":'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 11)))
      (local.set $res_val (call $ndj_parse_expr_binder (i32.const 1)))
      (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
      (local.set $p (global.get $g_ndj_pos))
      (if (i32.and (i32.le_u (i32.add (local.get $p) (i32.const 9)) (local.get $e))
                   (i64.eq (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFF))
                           (i64.const 0x3A226569222C))) ;; ',"ie":'
        (then
          (local.set $p (i32.add (local.get $p) (i32.const 6)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (if (i32.le_u (local.get $c) (i32.const 9))
            (then
              (local.set $id_val (local.get $c))
              (local.set $p (i32.add (local.get $p) (i32.const 1)))
              (block $fe_d
                (loop $fe_l
                  (br_if $fe_d (i32.ge_u (local.get $p) (local.get $e)))
                  (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
                  (br_if $fe_d (i32.gt_u (local.get $c) (i32.const 9)))
                  (local.set $id_val (i32.add (i32.mul (local.get $id_val) (i32.const 10)) (local.get $c)))
                  (local.set $p (i32.add (local.get $p) (i32.const 1)))
                  (br $fe_l)
                )
              )
              (if (i32.and (i32.lt_u (local.get $p) (local.get $e))
                           (i32.eq (i32.load8_u (local.get $p)) (i32.const 125)))
                (then
                  (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1)))
                  (return (call $ndj_expr_set (local.get $id_val) (local.get $res_val)))
                )
              )
            )
          )
        )
      )
      ;; Fallback if trailing keys differed (should not happen in compact lean4export)
      (if (i32.eqz (call $ndj_expect (i32.const 44))) (then (return (i32.const 0))))
      (if (i32.ne (call $ndj_read_key) (i32.const 3)) (then (return (call $ndj_err (i32.const 276)))))
      (local.set $id_val (call $ndj_read_u32))
      (if (i32.eq (local.get $id_val) (i32.const -1)) (then (return (i32.const 0))))
      (if (i32.eqz (call $ndj_expect (i32.const 125))) (then (return (i32.const 0))))
      (return (call $ndj_expr_set (local.get $id_val) (local.get $res_val)))
    )

    ;; Fast path 4: '{"in":<u32>,"str":{"pre":<u32>,"str":"<plain>"}}' (~5% of NDJSON lines)
    (local.set $p (global.get $g_ndj_pos))
    (block $not_in_str
      (br_if $not_in_str (i32.gt_u (i32.add (local.get $p) (i32.const 34)) (local.get $e)))
      (br_if $not_in_str (i64.ne (i64.and (i64.load align=1 (local.get $p)) (i64.const 0xFFFFFFFFFFFF))
                                 (i64.const 0x3A226E69227B))) ;; '{"in":'
      (local.set $p (i32.add (local.get $p) (i32.const 6)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $not_in_str (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $id_val (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $in_d
        (loop $in_l
          (br_if $not_in_str (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $in_d (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $id_val (i32.add (i32.mul (local.get $id_val) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $in_l)
        )
      )
      (br_if $not_in_str (i32.gt_u (i32.add (local.get $p) (i32.const 26)) (local.get $e)))
      (br_if $not_in_str (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x7B3A22727473222C))) ;; ',"str":{'
      (br_if $not_in_str (i64.ne (i64.and (i64.load align=1 (i32.add (local.get $p) (i32.const 8))) (i64.const 0xFFFFFFFFFFFF))
                                 (i64.const 0x3A2265727022))) ;; '"pre":'
      (local.set $p (i32.add (local.get $p) (i32.const 14)))
      (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
      (br_if $not_in_str (i32.gt_u (local.get $c) (i32.const 9)))
      (local.set $tmp (local.get $c))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (block $np_d
        (loop $np_l
          (br_if $not_in_str (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
          (br_if $np_d (i32.gt_u (local.get $c) (i32.const 9)))
          (local.set $tmp (i32.add (i32.mul (local.get $tmp) (i32.const 10)) (local.get $c)))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $np_l)
        )
      )
      (br_if $not_in_str (i32.gt_u (i32.add (local.get $p) (i32.const 11)) (local.get $e)))
      (br_if $not_in_str (i64.ne (i64.load align=1 (local.get $p)) (i64.const 0x223A22727473222C))) ;; ',"str":"'
      (local.set $p (i32.add (local.get $p) (i32.const 8)))
      (local.set $off (local.get $p)) ;; string start
      (block $ns_d
        (loop $ns_l
          (br_if $not_in_str (i32.ge_u (local.get $p) (local.get $e)))
          (local.set $c (i32.load8_u (local.get $p)))
          (br_if $ns_d (i32.eq (local.get $c) (i32.const 34))) ;; '"'
          (br_if $not_in_str (i32.or (i32.eq (local.get $c) (i32.const 92)) (i32.lt_u (local.get $c) (i32.const 32))))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $ns_l)
        )
      )
      ;; Expect '"}}'
      (br_if $not_in_str (i32.gt_u (i32.add (local.get $p) (i32.const 3)) (local.get $e)))
      (br_if $not_in_str (i32.ne (i32.load16_u align=1 (i32.add (local.get $p) (i32.const 1))) (i32.const 0x7D7D))) ;; '}}'
      (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 3)))
      (local.set $tmp (call $ndj_name_get (local.get $tmp)))
      (if (i32.eq (local.get $tmp) (i32.const -1)) (then (return (i32.const 0))))
      (local.set $off (call $str_intern (local.get $off) (i32.sub (local.get $p) (local.get $off))))
      (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
      (local.set $res_val (call $name_mk_str (local.get $tmp) (local.get $off)))
      (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
      (return (call $ndj_name_set (local.get $id_val) (local.get $res_val)))
    )

    (local.set $p (global.get $g_ndj_pos))
    (if (i32.and (i32.lt_u (local.get $p) (local.get $e))
                 (i32.eq (i32.load8_u (local.get $p)) (i32.const 123))) ;; '{'
      (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))))
      (else (if (i32.eqz (call $ndj_expect (i32.const 123))) (then (return (i32.const 0)))))
    )
    (local.set $id_kind (i32.const 0))
    (local.set $id_val (i32.const -1))
    (local.set $res_kind (i32.const 0))
    (local.set $res_val (i32.const -1))

    (if (i32.ne (call $ndj_peek) (i32.const 125))
      (then
        (loop $kv
          (local.set $kid (call $ndj_read_key))
          (if (i32.eq (local.get $kid) (i32.const -1)) (then (return (i32.const 0))))

          (block $handled
            (block $k_other
              (block $k41 ;; inductive
              (block $k40 ;; quot
              (block $k39 ;; opaque
              (block $k38 ;; thm
              (block $k37 ;; def
              (block $k36 ;; axiom
              (block $k35 ;; meta
              (block $k33 ;; mdata
              (block $k29 ;; proj
              (block $k28 ;; strVal
              (block $k27 ;; natVal
              (block $k25 ;; letE
              (block $k21 ;; forallE
              (block $k20 ;; lam
              (block $k17 ;; app
              (block $k14 ;; const
              (block $k13 ;; sort
              (block $k12 ;; bvar
              (block $k11 ;; param
              (block $k10 ;; imax
              (block $k9  ;; max
              (block $k8  ;; succ
              (block $k5  ;; num
              (block $k4  ;; str
              (block $k3  ;; ie
              (block $k2  ;; il
              (block $k1  ;; in
                (br_table
                  $k_other $k1 $k2 $k3 $k4 $k5 $k_other $k_other $k8 $k9 $k10
                  $k11 $k12 $k13 $k14 $k_other $k_other $k17 $k_other $k_other $k20
                  $k21 $k_other $k_other $k_other $k25 $k_other $k27 $k28 $k29 $k_other
                  $k_other $k_other $k33 $k_other $k35 $k36 $k37 $k38 $k39 $k40
                  $k41 $k_other
                  (local.get $kid))
              )
              ;; 1: "in"
              (local.set $id_val (call $ndj_read_u32))
              (if (i32.eq (local.get $id_val) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $id_kind (i32.const 1))
              (br $handled)
              )
              ;; 2: "il"
              (local.set $id_val (call $ndj_read_u32))
              (if (i32.eq (local.get $id_val) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $id_kind (i32.const 2))
              (br $handled)
              )
              ;; 3: "ie"
              (local.set $id_val (call $ndj_read_u32))
              (if (i32.eq (local.get $id_val) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $id_kind (i32.const 3))
              (br $handled)
              )
              ;; 4: "str"
              (local.set $res_val (call $ndj_parse_name_str))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 1))
              (br $handled)
              )
              ;; 5: "num"
              (local.set $res_val (call $ndj_parse_name_num))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 1))
              (br $handled)
              )
              ;; 8: "succ"
              (local.set $tmp (call $ndj_read_lvl))
              (if (i32.eq (local.get $tmp) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_val (call $level_mk_succ (local.get $tmp)))
              (if (call $get_error) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 2))
              (br $handled)
              )
              ;; 9: "max"
              (local.set $res_val (call $ndj_parse_lvl_pair (i32.const 0)))
              (if (i32.eq (local.get $res_val) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 2))
              (br $handled)
              )
              ;; 10: "imax"
              (local.set $res_val (call $ndj_parse_lvl_pair (i32.const 1)))
              (if (i32.eq (local.get $res_val) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 2))
              (br $handled)
              )
              ;; 11: "param"
              (local.set $tmp (call $ndj_read_name))
              (if (i32.eq (local.get $tmp) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_val (call $level_mk_param (local.get $tmp)))
              (if (call $get_error) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 2))
              (br $handled)
              )
              ;; 12: "bvar"
              (local.set $tmp (call $ndj_read_u32))
              (if (i32.eq (local.get $tmp) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_val (call $expr_mk_bvar (local.get $tmp)))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 13: "sort"
              (local.set $tmp (call $ndj_read_lvl))
              (if (i32.eq (local.get $tmp) (i32.const -1)) (then (return (i32.const 0))))
              (local.set $res_val (call $expr_mk_sort (local.get $tmp)))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 14: "const"
              (local.set $res_val (call $ndj_parse_expr_const))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 17: "app"
              (local.set $res_val (call $ndj_parse_expr_app))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 20: "lam"
              (local.set $res_val (call $ndj_parse_expr_binder (i32.const 0)))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 21: "forallE"
              (local.set $res_val (call $ndj_parse_expr_binder (i32.const 1)))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 25: "letE"
              (local.set $res_val (call $ndj_parse_expr_let))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 27: "natVal"
              (local.set $res_val (call $ndj_parse_nat_val))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 28: "strVal"
              (if (i32.eqz (call $ndj_read_string)) (then (return (i32.const 0))))
              (local.set $off (call $str_intern (global.get $g_ndj_str_ptr) (global.get $g_ndj_str_len)))
              (if (i32.eqz (local.get $off)) (then (return (i32.const 0))))
              (local.set $res_val (call $expr_mk_lit_str (local.get $off)))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 29: "proj"
              (local.set $res_val (call $ndj_parse_expr_proj))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 33: "mdata"
              (local.set $res_val (call $ndj_parse_expr_mdata))
              (if (i32.eqz (local.get $res_val)) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 3))
              (br $handled)
              )
              ;; 35: "meta"
              (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 36: "axiom"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 0))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 37: "def"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 1))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 38: "thm"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 2))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 39: "opaque"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 3))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 40: "quot"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 4))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
              )
              ;; 41: "inductive"
              (if (i32.eqz (call $ndj_parse_decl (i32.const 5))) (then (return (i32.const 0))))
              (local.set $res_kind (i32.const 4))
              (br $handled)
            )
            ;; Unknown top-level key: skip value
            (if (i32.eqz (call $ndj_skip_value (i32.const 0))) (then (return (i32.const 0))))
          )

          (local.set $p (global.get $g_ndj_pos))
          (if (i32.lt_u (local.get $p) (global.get $g_ndj_end))
            (then
              (local.set $c (i32.load8_u (local.get $p)))
              (if (i32.eq (local.get $c) (i32.const 44)) ;; ','
                (then (global.set $g_ndj_pos (i32.add (local.get $p) (i32.const 1))) (br $kv))
              )
              (if (i32.le_u (local.get $c) (i32.const 32))
                (then
                  (local.set $c (call $ndj_peek))
                  (if (i32.eq (local.get $c) (i32.const 44)) ;; ','
                    (then (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) (br $kv))
                  )
                )
              )
            )
            (else (local.set $c (i32.const -1)))
          )
          (if (i32.ne (local.get $c) (i32.const 125)) (then (return (call $ndj_err (i32.const 290)))))
        )
      )
    )
    (global.set $g_ndj_pos (i32.add (global.get $g_ndj_pos) (i32.const 1))) ;; '}'

    ;; Finalize map insertion for primitives
    (if (i32.eq (local.get $res_kind) (i32.const 4)) (then (return (i32.const 1))))
    (if (i32.or (i32.eqz (local.get $res_kind)) (i32.ne (local.get $id_kind) (local.get $res_kind)))
      (then (return (call $ndj_err (i32.const 291))))
    )
    (if (i32.eq (local.get $id_kind) (i32.const 1))
      (then (return (call $ndj_name_set (local.get $id_val) (local.get $res_val))))
    )
    (if (i32.eq (local.get $id_kind) (i32.const 2))
      (then (return (call $ndj_lvl_set (local.get $id_val) (local.get $res_val))))
    )
    (call $ndj_expr_set (local.get $id_val) (local.get $res_val))
  )

  ;; ---------------------------------------------------------------------------
  ;; Public Exported Entry Points (Streaming Line-by-Line + Full-Buffer)
  ;; ---------------------------------------------------------------------------
  (func $ndj_stream_init (export "ndj_stream_init")
    (local $esz i32)
    (global.set $g_ndj_decls (i32.const 0))
    (global.set $g_ndj_quot_emitted (i32.const 0))
    (global.set $g_ndj_line (i32.const 0))
    ;; Clear IO ID maps ONLY if previously dirtied
    (if (global.get $g_io_dirty)
      (then
        ;; Name + Level maps (12 MiB: 0x3C000000..0x3CBFFFFF)
        (memory.fill (i32.const 0x3C000000) (i32.const 0) (i32.const 0x00C00000))
        ;; NDJSON Expr map (0x54000000..0x5BFFFFFB) up to max_ie + 1
        (if (global.get $g_ndj_max_ie)
          (then
            (local.set $esz (i32.shl (i32.add (global.get $g_ndj_max_ie) (i32.const 1)) (i32.const 2)))
            (if (i32.gt_u (local.get $esz) (i32.const 0x07FFFFFC)) (then (local.set $esz (i32.const 0x07FFFFFC))))
            (memory.fill (i32.const 0x54000000) (i32.const 0) (local.get $esz))
          )
        )
        (i32.store (i32.const 0x54000000) (i32.const 0))
      )
    )
    (global.set $g_ndj_max_ie (i32.const 0))
    (global.set $g_io_dirty (i32.const 1))
  )

  (func $ndj_process_line (export "ndj_process_line") (param $line_ptr i32) (param $line_len i32) (result i32)
    (local $mem_bytes i32)
    (local $p i32)
    (local $e i32)
    (local.set $mem_bytes (i32.shl (memory.size) (i32.const 16)))

    ;; Validate line bounds against linear memory
    (if (i32.or (i32.gt_u (local.get $line_ptr) (local.get $mem_bytes))
                (i32.gt_u (local.get $line_len) (i32.sub (local.get $mem_bytes) (local.get $line_ptr))))
      (then
        (call $set_error (i32.const 12) (i32.const 200) (local.get $line_len))
        (return (i32.const 0))
      )
    )

    (local.set $e (i32.add (local.get $line_ptr) (local.get $line_len)))
    (global.set $g_ndj_pos (local.get $line_ptr))
    (global.set $g_ndj_end (local.get $e))

    (block $done
      (loop $objs
        (local.set $p (global.get $g_ndj_pos))
        (br_if $done (i32.ge_u (local.get $p) (local.get $e)))
        ;; Fast path: single '\n' between NDJSON lines
        (if (i32.eq (i32.load8_u (local.get $p)) (i32.const 10))
          (then
            (local.set $p (i32.add (local.get $p) (i32.const 1)))
            (global.set $g_ndj_pos (local.get $p))
            (br_if $done (i32.ge_u (local.get $p) (local.get $e)))
          )
        )
        (if (i32.le_u (i32.load8_u (local.get $p)) (i32.const 32))
          (then
            (call $ndj_skip_ws)
            (br_if $done (i32.ge_u (global.get $g_ndj_pos) (local.get $e)))
          )
        )
        (global.set $g_ndj_line (i32.add (global.get $g_ndj_line) (i32.const 1)))
        (if (i32.eqz (call $ndj_parse_line))
          (then (return (i32.const 0)))
        )
        (br $objs)
      )
    )

    (i32.const 1)
  )

  (func $check_ndjson (export "check_ndjson") (param $buf_ptr i32) (param $byte_len i32) (result i32)
    (call $ndj_stream_init)
    (call $ndj_process_line (local.get $buf_ptr) (local.get $byte_len))
  )

  (func $get_ndjson_decls_checked (export "get_ndjson_decls_checked") (result i32)
    (global.get $g_ndj_decls)
  )
