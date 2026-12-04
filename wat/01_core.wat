  ;; ===========================================================================
  ;; 01_core.wat — Core Arenas, Hash-Consing, Levels & Substitution (Track 1)
  ;; ===========================================================================

  ;; Local epoch for Subst Cache (0x02700000) so substitutions never invalidate
  ;; WHNF / InferType / IsDefEq caches.
  (global $g_subst_epoch (mut i32) (i32.const 1))

  ;; ---------------------------------------------------------------------------
  ;; Hashing & String Helpers
  ;; ---------------------------------------------------------------------------
  (func $hash_mix (param $h i32) (param $v i32) (result i32)
    (local $x i32)
    (local.set $x
      (i32.xor (local.get $h) (i32.mul (local.get $v) (i32.const 0x9E3779B1))))
    (local.set $x
      (i32.mul
        (i32.xor (local.get $x) (i32.shr_u (local.get $x) (i32.const 16)))
        (i32.const 0x85EBCA6B)))
    (i32.xor (local.get $x) (i32.shr_u (local.get $x) (i32.const 13)))
  )

  (func $u32_max (param $a i32) (param $b i32) (result i32)
    (select (local.get $a) (local.get $b) (i32.ge_u (local.get $a) (local.get $b)))
  )

  ;; FNV-1a hash of string at str_off ([u32 len][bytes...])
  (func $str_hash (param $str_off i32) (result i32)
    (local $len i32)
    (local $ptr i32)
    (local $end i32)
    (local $h i32)
    (local.set $len (i32.load (local.get $str_off)))
    (local.set $h (i32.xor (i32.const 0x811C9DC5) (local.get $len)))
    (local.set $h (i32.mul (local.get $h) (i32.const 0x01000193)))
    (local.set $ptr (i32.add (local.get $str_off) (i32.const 4)))
    (local.set $end (i32.add (local.get $ptr) (local.get $len)))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $ptr) (local.get $end)))
        (local.set $h
          (i32.mul
            (i32.xor (local.get $h) (i32.load8_u (local.get $ptr)))
            (i32.const 0x01000193)))
        (local.set $ptr (i32.add (local.get $ptr) (i32.const 1)))
        (br $lp)
      )
    )
    (local.get $h)
  )

  ;; Byte-by-byte equality of two strings in String Arena
  (func $str_eq (param $off1 i32) (param $off2 i32) (result i32)
    (local $len1 i32)
    (local $p1 i32)
    (local $p2 i32)
    (local $end i32)
    (if (i32.eq (local.get $off1) (local.get $off2))
      (then (return (i32.const 1)))
    )
    (local.set $len1 (i32.load (local.get $off1)))
    (if (i32.ne (local.get $len1) (i32.load (local.get $off2)))
      (then (return (i32.const 0)))
    )
    (local.set $p1 (i32.add (local.get $off1) (i32.const 4)))
    (local.set $p2 (i32.add (local.get $off2) (i32.const 4)))
    (local.set $end (i32.add (local.get $p1) (local.get $len1)))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $p1) (local.get $end)))
        (if (i32.ne (i32.load8_u (local.get $p1)) (i32.load8_u (local.get $p2)))
          (then (return (i32.const 0)))
        )
        (local.set $p1 (i32.add (local.get $p1) (i32.const 1)))
        (local.set $p2 (i32.add (local.get $p2) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  ;; ===========================================================================
  ;; Names (Arena 0x00200000, HT 0x00400000, mask 0x3FFFF)
  ;; ===========================================================================
  (func $name_mk_str (param $parent i32) (param $str_off i32) (result i32)
    (local $h i32)
    (local $slot i32)
    (local $ht_addr i32)
    (local $cur i32)
    (local $naddr i32)
    (local $id i32)
    (local.set $h (call $hash_mix (i32.const 1) (local.get $parent)))
    (local.set $h (call $hash_mix (local.get $h) (call $str_hash (local.get $str_off))))
    (local.set $slot (i32.and (local.get $h) (i32.const 0x3FFFF)))
    (loop $probe
      (local.set $ht_addr (i32.add (i32.const 0x00400000) (i32.shl (local.get $slot) (i32.const 2))))
      (local.set $cur (i32.load (local.get $ht_addr)))
      (if (i32.eqz (local.get $cur))
        (then
          (local.set $id (global.get $g_name_cnt))
          (if (i32.ge_u (local.get $id) (i32.const 131070))
            (then
              (call $set_error (i32.const 1) (local.get $id) (i32.const 1))
              (return (i32.const 0))
            )
          )
          (global.set $g_name_cnt (i32.add (local.get $id) (i32.const 1)))
          (local.set $naddr (i32.add (i32.const 0x00200000) (i32.shl (local.get $id) (i32.const 4))))
          (i32.store (local.get $naddr) (i32.const 1))
          (i32.store (i32.add (local.get $naddr) (i32.const 4)) (local.get $parent))
          (i32.store (i32.add (local.get $naddr) (i32.const 8)) (local.get $str_off))
          (i32.store (i32.add (local.get $naddr) (i32.const 12)) (local.get $h))
          (i32.store (local.get $ht_addr) (local.get $id))
          (return (local.get $id))
        )
      )
      (local.set $naddr (i32.add (i32.const 0x00200000) (i32.shl (local.get $cur) (i32.const 4))))
      (if (i32.and
            (i32.eq (i32.load (local.get $naddr)) (i32.const 1))
            (i32.eq (i32.load (i32.add (local.get $naddr) (i32.const 4))) (local.get $parent)))
        (then
          (if (call $str_eq (i32.load (i32.add (local.get $naddr) (i32.const 8))) (local.get $str_off))
            (then (return (local.get $cur)))
          )
        )
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (i32.const 0x3FFFF)))
      (br $probe)
    )
    (i32.const 0)
  )

  (func $name_mk_num (param $parent i32) (param $num i32) (result i32)
    (local $h i32)
    (local $slot i32)
    (local $ht_addr i32)
    (local $cur i32)
    (local $naddr i32)
    (local $id i32)
    (local.set $h (call $hash_mix (i32.const 2) (local.get $parent)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $num)))
    (local.set $slot (i32.and (local.get $h) (i32.const 0x3FFFF)))
    (loop $probe
      (local.set $ht_addr (i32.add (i32.const 0x00400000) (i32.shl (local.get $slot) (i32.const 2))))
      (local.set $cur (i32.load (local.get $ht_addr)))
      (if (i32.eqz (local.get $cur))
        (then
          (local.set $id (global.get $g_name_cnt))
          (if (i32.ge_u (local.get $id) (i32.const 131070))
            (then
              (call $set_error (i32.const 1) (local.get $id) (i32.const 2))
              (return (i32.const 0))
            )
          )
          (global.set $g_name_cnt (i32.add (local.get $id) (i32.const 1)))
          (local.set $naddr (i32.add (i32.const 0x00200000) (i32.shl (local.get $id) (i32.const 4))))
          (i32.store (local.get $naddr) (i32.const 2))
          (i32.store (i32.add (local.get $naddr) (i32.const 4)) (local.get $parent))
          (i32.store (i32.add (local.get $naddr) (i32.const 8)) (local.get $num))
          (i32.store (i32.add (local.get $naddr) (i32.const 12)) (local.get $h))
          (i32.store (local.get $ht_addr) (local.get $id))
          (return (local.get $id))
        )
      )
      (local.set $naddr (i32.add (i32.const 0x00200000) (i32.shl (local.get $cur) (i32.const 4))))
      (if (i32.and
            (i32.eq (i32.load (local.get $naddr)) (i32.const 2))
            (i32.and
              (i32.eq (i32.load (i32.add (local.get $naddr) (i32.const 4))) (local.get $parent))
              (i32.eq (i32.load (i32.add (local.get $naddr) (i32.const 8))) (local.get $num))))
        (then (return (local.get $cur)))
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (i32.const 0x3FFFF)))
      (br $probe)
    )
    (i32.const 0)
  )

  ;; ===========================================================================
  ;; Levels (Arena 0x00600000, HT 0x00800000, mask 0x3FFFF)
  ;; ===========================================================================
  (func $level_intern (param $tag i32) (param $a i32) (param $b i32) (result i32)
    (local $h i32)
    (local $slot i32)
    (local $ht_addr i32)
    (local $cur i32)
    (local $laddr i32)
    (local $id i32)
    (local.set $h (call $hash_mix (local.get $tag) (local.get $a)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $b)))
    (local.set $slot (i32.and (local.get $h) (i32.const 0x3FFFF)))
    (loop $probe
      (local.set $ht_addr (i32.add (i32.const 0x00800000) (i32.shl (local.get $slot) (i32.const 2))))
      (local.set $cur (i32.load (local.get $ht_addr)))
      (if (i32.eqz (local.get $cur))
        (then
          (local.set $id (global.get $g_level_cnt))
          (if (i32.ge_u (local.get $id) (i32.const 131070))
            (then
              (call $set_error (i32.const 1) (local.get $id) (i32.const 3))
              (return (i32.const 0))
            )
          )
          (global.set $g_level_cnt (i32.add (local.get $id) (i32.const 1)))
          (local.set $laddr (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 4))))
          (i32.store (local.get $laddr) (local.get $tag))
          (i32.store (i32.add (local.get $laddr) (i32.const 4)) (local.get $a))
          (i32.store (i32.add (local.get $laddr) (i32.const 8)) (local.get $b))
          (i32.store (i32.add (local.get $laddr) (i32.const 12)) (local.get $h))
          (i32.store (local.get $ht_addr) (local.get $id))
          (return (local.get $id))
        )
      )
      (local.set $laddr (i32.add (i32.const 0x00600000) (i32.shl (local.get $cur) (i32.const 4))))
      (if (i32.and
            (i32.eq (i32.load (local.get $laddr)) (local.get $tag))
            (i32.and
              (i32.eq (i32.load (i32.add (local.get $laddr) (i32.const 4))) (local.get $a))
              (i32.eq (i32.load (i32.add (local.get $laddr) (i32.const 8))) (local.get $b))))
        (then (return (local.get $cur)))
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (i32.const 0x3FFFF)))
      (br $probe)
    )
    (i32.const 0)
  )

  (func $level_mk_succ (param $l i32) (result i32)
    (call $level_intern (i32.const 1) (local.get $l) (i32.const 0))
  )

  (func $level_mk_param (param $name i32) (result i32)
    (call $level_intern (i32.const 4) (local.get $name) (i32.const 0))
  )

  (func $level_is_zero (param $l i32) (result i32)
    (i32.eqz (local.get $l))
  )

  (func $level_is_nonzero (param $l i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (if (i32.eq (local.get $tag) (i32.const 1)) (then (return (i32.const 1))))
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then
        (if (call $level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 4))))
          (then (return (i32.const 1)))
        )
        (return (call $level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 8)))))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (return (call $level_is_nonzero (i32.load (i32.add (local.get $addr) (i32.const 8)))))
      )
    )
    (i32.const 0)
  )

  (func $level_mk_max (param $l1 i32) (param $l2 i32) (result i32)
    (local $a1 i32)
    (local $a2 i32)
    (if (i32.eqz (local.get $l1)) (then (return (local.get $l2))))
    (if (i32.eqz (local.get $l2)) (then (return (local.get $l1))))
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (local.get $l1))))
    (local.set $a1 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l1) (i32.const 4))))
    (local.set $a2 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l2) (i32.const 4))))
    ;; max(succ a, succ b) = succ(max(a, b))
    (if (i32.and
          (i32.eq (i32.load (local.get $a1)) (i32.const 1))
          (i32.eq (i32.load (local.get $a2)) (i32.const 1)))
      (then
        (return
          (call $level_mk_succ
            (call $level_mk_max
              (i32.load (i32.add (local.get $a1) (i32.const 4)))
              (i32.load (i32.add (local.get $a2) (i32.const 4))))))
      )
    )
    (call $level_intern (i32.const 2) (local.get $l1) (local.get $l2))
  )

  (func $level_mk_imax (param $l1 i32) (param $l2 i32) (result i32)
    (if (i32.eqz (local.get $l2)) (then (return (i32.const 0))))
    (if (call $level_is_nonzero (local.get $l2))
      (then (return (call $level_mk_max (local.get $l1) (local.get $l2))))
    )
    (if (i32.eqz (local.get $l1)) (then (return (local.get $l2))))
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (local.get $l1))))
    (call $level_intern (i32.const 3) (local.get $l1) (local.get $l2))
  )

  (func $level_mk_succ_n (param $l i32) (param $n i32) (result i32)
    (block $done
      (loop $lp
        (br_if $done (i32.eqz (local.get $n)))
        (local.set $l (call $level_mk_succ (local.get $l)))
        (local.set $n (i32.sub (local.get $n) (i32.const 1)))
        (br $lp)
      )
    )
    (local.get $l)
  )

  (func $level_get_base (param $l i32) (result i32)
    (local $addr i32)
    (loop $lp
      (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
      (if (i32.eq (i32.load (local.get $addr)) (i32.const 1))
        (then
          (local.set $l (i32.load (i32.add (local.get $addr) (i32.const 4))))
          (br $lp)
        )
      )
    )
    (local.get $l)
  )

  (func $level_get_offset (param $l i32) (result i32)
    (local $addr i32)
    (local $off i32)
    (loop $lp
      (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
      (if (i32.eq (i32.load (local.get $addr)) (i32.const 1))
        (then
          (local.set $l (i32.load (i32.add (local.get $addr) (i32.const 4))))
          (local.set $off (i32.add (local.get $off) (i32.const 1)))
          (br $lp)
        )
      )
    )
    (local.get $off)
  )

  (func $level_normalize (param $l i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local $a i32)
    (local $b i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $r2_addr i32)
    (local $r2_tag i32)
    (if (i32.eqz (local.get $l)) (then (return (i32.const 0))))
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (if (i32.eq (local.get $tag) (i32.const 4)) (then (return (local.get $l))))
    (local.set $a (i32.load (i32.add (local.get $addr) (i32.const 4))))
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (local.set $r1 (call $level_normalize (local.get $a)))
        (if (i32.eq (local.get $r1) (local.get $a)) (then (return (local.get $l))))
        (return (call $level_mk_succ (local.get $r1)))
      )
    )
    (local.set $b (i32.load (i32.add (local.get $addr) (i32.const 8))))
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then
        (return (call $level_mk_max (call $level_normalize (local.get $a)) (call $level_normalize (local.get $b))))
      )
    )
    ;; tag == 3 (IMax)
    (local.set $r2 (call $level_normalize (local.get $b)))
    (if (i32.eqz (local.get $r2)) (then (return (i32.const 0))))
    (if (call $level_is_nonzero (local.get $r2))
      (then (return (call $level_mk_max (call $level_normalize (local.get $a)) (local.get $r2))))
    )
    (local.set $r1 (call $level_normalize (local.get $a)))
    (local.set $r2_addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $r2) (i32.const 4))))
    (local.set $r2_tag (i32.load (local.get $r2_addr)))
    ;; imax(r1, max(x, y)) = max(imax(r1, x), imax(r1, y))
    (if (i32.eq (local.get $r2_tag) (i32.const 2))
      (then
        (return
          (call $level_mk_max
            (call $level_normalize (call $level_mk_imax (local.get $r1) (i32.load (i32.add (local.get $r2_addr) (i32.const 4)))))
            (call $level_normalize (call $level_mk_imax (local.get $r1) (i32.load (i32.add (local.get $r2_addr) (i32.const 8)))))))
      )
    )
    ;; imax(r1, imax(x, y)) = max(imax(r1, y), imax(x, y))
    (if (i32.eq (local.get $r2_tag) (i32.const 3))
      (then
        (return
          (call $level_mk_max
            (call $level_normalize (call $level_mk_imax (local.get $r1) (i32.load (i32.add (local.get $r2_addr) (i32.const 8)))))
            (local.get $r2)))
      )
    )
    (call $level_mk_imax (local.get $r1) (local.get $r2))
  )

  (func $level_is_geq_core (param $l1 i32) (param $l2 i32) (result i32)
    (local $a1 i32)
    (local $a2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $b1 i32)
    (local $b2 i32)
    (local $o1 i32)
    (local $o2 i32)
    (local $b1_addr i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (if (i32.eqz (local.get $l2)) (then (return (i32.const 1))))

    (local.set $a1 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l1) (i32.const 4))))
    (local.set $a2 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l2) (i32.const 4))))
    (local.set $t1 (i32.load (local.get $a1)))
    (local.set $t2 (i32.load (local.get $a2)))

    ;; If both are Succ, strip one Succ from each
    (if (i32.and (i32.eq (local.get $t1) (i32.const 1)) (i32.eq (local.get $t2) (i32.const 1)))
      (then
        (return
          (call $level_is_geq_core
            (i32.load (i32.add (local.get $a1) (i32.const 4)))
            (i32.load (i32.add (local.get $a2) (i32.const 4)))))
      )
    )

    ;; l1 >= max(x, y) iff l1 >= x && l1 >= y
    (if (i32.eq (local.get $t2) (i32.const 2))
      (then
        (if (i32.eqz (call $level_is_geq_core (local.get $l1) (i32.load (i32.add (local.get $a2) (i32.const 4)))))
          (then (return (i32.const 0)))
        )
        (return (call $level_is_geq_core (local.get $l1) (i32.load (i32.add (local.get $a2) (i32.const 8)))))
      )
    )

    ;; l1 >= imax(x2, y2)
    (if (i32.eq (local.get $t2) (i32.const 3))
      (then
        ;; If l1 is also imax(x1, y1), x1 >= x2 && y1 >= y2 implies imax(x1, y1) >= imax(x2, y2)
        (if (i32.eq (local.get $t1) (i32.const 3))
          (then
            (if (i32.and
                  (call $level_is_geq_core
                    (i32.load (i32.add (local.get $a1) (i32.const 4)))
                    (i32.load (i32.add (local.get $a2) (i32.const 4))))
                  (call $level_is_geq_core
                    (i32.load (i32.add (local.get $a1) (i32.const 8)))
                    (i32.load (i32.add (local.get $a2) (i32.const 8)))))
              (then (return (i32.const 1)))
            )
          )
        )
        ;; Always sound: l1 >= x2 && l1 >= y2 => l1 >= max(x2, y2) >= imax(x2, y2)
        (if (i32.and
              (call $level_is_geq_core (local.get $l1) (i32.load (i32.add (local.get $a2) (i32.const 4))))
              (call $level_is_geq_core (local.get $l1) (i32.load (i32.add (local.get $a2) (i32.const 8)))))
          (then (return (i32.const 1)))
        )
      )
    )

    ;; max(x, y) >= l2 if x >= l2 || y >= l2
    (if (i32.eq (local.get $t1) (i32.const 2))
      (then
        (if (call $level_is_geq_core (i32.load (i32.add (local.get $a1) (i32.const 4))) (local.get $l2))
          (then (return (i32.const 1)))
        )
        (return (call $level_is_geq_core (i32.load (i32.add (local.get $a1) (i32.const 8))) (local.get $l2)))
      )
    )

    ;; imax(x1, y1) >= l2 if y1 >= l2 (since imax(x1, y1) >= y1 always)
    (if (i32.eq (local.get $t1) (i32.const 3))
      (then
        (return (call $level_is_geq_core (i32.load (i32.add (local.get $a1) (i32.const 8))) (local.get $l2)))
      )
    )

    ;; Compare base & offset
    (local.set $b1 (call $level_get_base (local.get $l1)))
    (local.set $o1 (call $level_get_offset (local.get $l1)))
    (local.set $b2 (call $level_get_base (local.get $l2)))
    (local.set $o2 (call $level_get_offset (local.get $l2)))

    (if (i32.eq (local.get $b1) (local.get $b2))
      (then (return (i32.ge_u (local.get $o1) (local.get $o2))))
    )
    ;; If l2 is constant (b2 == 0), l1 >= o2 whenever o1 >= o2
    (if (i32.eqz (local.get $b2))
      (then
        (if (i32.ge_u (local.get $o1) (local.get $o2))
          (then (return (i32.const 1)))
        )
      )
    )
    ;; If l1 = succ^o1(base1) with o1 > 0 and o2 == 0, check base1 >= l2 or push o1 into Max
    (if (i32.gt_u (local.get $o1) (i32.const 0))
      (then
        (if (call $level_is_geq_core (local.get $b1) (local.get $l2))
          (then (return (i32.const 1)))
        )
        (local.set $b1_addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $b1) (i32.const 4))))
        (if (i32.eq (i32.load (local.get $b1_addr)) (i32.const 2))
          (then
            (if (call $level_is_geq_core
                  (call $level_mk_succ_n (i32.load (i32.add (local.get $b1_addr) (i32.const 4))) (local.get $o1))
                  (local.get $l2))
              (then (return (i32.const 1)))
            )
            (return
              (call $level_is_geq_core
                (call $level_mk_succ_n (i32.load (i32.add (local.get $b1_addr) (i32.const 8))) (local.get $o1))
                (local.get $l2)))
          )
        )
      )
    )
    (i32.const 0)
  )

  (func $level_is_geq (param $l1 i32) (param $l2 i32) (result i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (if (i32.eqz (local.get $l2)) (then (return (i32.const 1))))
    (call $level_is_geq_core (call $level_normalize (local.get $l1)) (call $level_normalize (local.get $l2)))
  )

  (func $level_is_equiv (param $l1 i32) (param $l2 i32) (result i32)
    (local $n1 i32)
    (local $n2 i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (local.set $n1 (call $level_normalize (local.get $l1)))
    (local.set $n2 (call $level_normalize (local.get $l2)))
    (if (i32.eq (local.get $n1) (local.get $n2)) (then (return (i32.const 1))))
    (if (i32.eqz (call $level_is_geq_core (local.get $n1) (local.get $n2)))
      (then (return (i32.const 0)))
    )
    (call $level_is_geq_core (local.get $n2) (local.get $n1))
  )

  (func $level_subst (param $l i32) (param $params_off i32) (param $args_off i32) (param $len i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local $a i32)
    (local $b i32)
    (local $s1 i32)
    (local $s2 i32)
    (local $i i32)
    (if (i32.or (i32.eqz (local.get $l)) (i32.eqz (local.get $len)))
      (then (return (local.get $l)))
    )
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (local.set $a (i32.load (i32.add (local.get $addr) (i32.const 4))))
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (local.set $s1 (call $level_subst (local.get $a) (local.get $params_off) (local.get $args_off) (local.get $len)))
        (if (i32.eq (local.get $s1) (local.get $a)) (then (return (local.get $l))))
        (return (call $level_mk_succ (local.get $s1)))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then
        (local.set $b (i32.load (i32.add (local.get $addr) (i32.const 8))))
        (local.set $s1 (call $level_subst (local.get $a) (local.get $params_off) (local.get $args_off) (local.get $len)))
        (local.set $s2 (call $level_subst (local.get $b) (local.get $params_off) (local.get $args_off) (local.get $len)))
        (if (i32.and (i32.eq (local.get $s1) (local.get $a)) (i32.eq (local.get $s2) (local.get $b)))
          (then (return (local.get $l)))
        )
        (return (call $level_mk_max (local.get $s1) (local.get $s2)))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (local.set $b (i32.load (i32.add (local.get $addr) (i32.const 8))))
        (local.set $s1 (call $level_subst (local.get $a) (local.get $params_off) (local.get $args_off) (local.get $len)))
        (local.set $s2 (call $level_subst (local.get $b) (local.get $params_off) (local.get $args_off) (local.get $len)))
        (if (i32.and (i32.eq (local.get $s1) (local.get $a)) (i32.eq (local.get $s2) (local.get $b)))
          (then (return (local.get $l)))
        )
        (return (call $level_mk_imax (local.get $s1) (local.get $s2)))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (block $not_found
          (loop $lp
            (br_if $not_found (i32.ge_u (local.get $i) (local.get $len)))
            (if (i32.eq (i32.load (i32.add (local.get $params_off) (i32.shl (local.get $i) (i32.const 2)))) (local.get $a))
              (then
                (return (i32.load (i32.add (local.get $args_off) (i32.shl (local.get $i) (i32.const 2)))))
              )
            )
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
      )
    )
    (local.get $l)
  )

  ;; ===========================================================================
  ;; Exprs (Arena 0x00A00000, HT 0x01A00000, mask 0x7FFFF)
  ;; ===========================================================================
  (func $lvl_list_eq (param $off1 i32) (param $off2 i32) (param $len i32) (result i32)
    (local $i i32)
    (if (i32.eq (local.get $off1) (local.get $off2)) (then (return (i32.const 1))))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (if (i32.ne
              (i32.load (i32.add (local.get $off1) (i32.shl (local.get $i) (i32.const 2))))
              (i32.load (i32.add (local.get $off2) (i32.shl (local.get $i) (i32.const 2)))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  ;; Core Expr interning with precomputed hash, loose_bvar_range, flags
  (func $expr_intern
    (param $tag i32) (param $a i32) (param $b i32) (param $c i32) (param $d i32)
    (param $h i32) (param $lbr i32) (param $flags i32)
    (result i32)
    (local $slot i32)
    (local $ht_addr i32)
    (local $cur i32)
    (local $eaddr i32)
    (local $id i32)
    (local.set $slot (i32.and (local.get $h) (i32.const 0x7FFFF)))
    (loop $probe
      (local.set $ht_addr (i32.add (i32.const 0x01A00000) (i32.shl (local.get $slot) (i32.const 2))))
      (local.set $cur (i32.load (local.get $ht_addr)))
      (if (i32.eqz (local.get $cur))
        (then
          (call $stat_inc (i32.const 0x14))
          (local.set $id (global.get $g_expr_cnt))
          (if (i32.ge_u (local.get $id) (i32.const 524286))
            (then
              (call $set_error (i32.const 1) (local.get $id) (i32.const 4))
              (return (i32.const 0))
            )
          )
          (global.set $g_expr_cnt (i32.add (local.get $id) (i32.const 1)))
          (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $id) (i32.const 5))))
          (i32.store (local.get $eaddr) (local.get $tag))
          (i32.store (i32.add (local.get $eaddr) (i32.const 4)) (local.get $a))
          (i32.store (i32.add (local.get $eaddr) (i32.const 8)) (local.get $b))
          (i32.store (i32.add (local.get $eaddr) (i32.const 12)) (local.get $c))
          (i32.store (i32.add (local.get $eaddr) (i32.const 16)) (local.get $d))
          (i32.store (i32.add (local.get $eaddr) (i32.const 20)) (local.get $h))
          (i32.store (i32.add (local.get $eaddr) (i32.const 24)) (local.get $lbr))
          (i32.store (i32.add (local.get $eaddr) (i32.const 28)) (local.get $flags))
          (i32.store (local.get $ht_addr) (local.get $id))
          (return (local.get $id))
        )
      )
      (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
      (if (i32.and
            (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 20))) (local.get $h))
            (i32.eq (i32.load (local.get $eaddr)) (local.get $tag)))
        (then
          ;; Special equality for Const (tag 3) and LitStr (tag 9)
          (if (i32.eq (local.get $tag) (i32.const 3))
            (then
              (if (i32.and
                    (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $a))
                    (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $c)))
                (then
                  (if (call $lvl_list_eq (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $b) (local.get $c))
                    (then
                      (call $stat_inc (i32.const 0x10))
                      (return (local.get $cur))
                    )
                  )
                )
              )
            )
            (else
              (if (i32.eq (local.get $tag) (i32.const 9))
                (then
                  (if (call $str_eq (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $a))
                    (then
                      (call $stat_inc (i32.const 0x10))
                      (return (local.get $cur))
                    )
                  )
                )
                (else
                  (if (i32.and
                        (i32.and
                          (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $a))
                          (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $b)))
                        (i32.and
                          (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $c))
                          (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 16))) (local.get $d))))
                    (then
                      (call $stat_inc (i32.const 0x10))
                      (return (local.get $cur))
                    )
                  )
                )
              )
            )
          )
        )
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (i32.const 0x7FFFF)))
      (br $probe)
    )
    (i32.const 0)
  )

  ;; 0 = BVar
  (func $expr_mk_bvar (param $idx i32) (result i32)
    (local $h i32)
    (local.set $h (call $hash_mix (i32.const 0x100) (local.get $idx)))
    (call $expr_intern
      (i32.const 0) (local.get $idx) (i32.const 0) (i32.const 0) (i32.const 0)
      (local.get $h) (i32.add (local.get $idx) (i32.const 1)) (i32.const 0))
  )

  ;; 1 = FVar
  (func $expr_mk_fvar (param $fvar_id i32) (result i32)
    (local $h i32)
    (local.set $h (call $hash_mix (i32.const 0x101) (local.get $fvar_id)))
    (call $expr_intern
      (i32.const 1) (local.get $fvar_id) (i32.const 0) (i32.const 0) (i32.const 0)
      (local.get $h) (i32.const 0) (i32.const 1))
  )

  ;; 2 = Sort
  (func $expr_mk_sort (param $lvl i32) (result i32)
    (local $h i32)
    (local.set $h (call $hash_mix (i32.const 0x102) (local.get $lvl)))
    (call $expr_intern
      (i32.const 2) (local.get $lvl) (i32.const 0) (i32.const 0) (i32.const 0)
      (local.get $h) (i32.const 0) (i32.const 0))
  )

  ;; 3 = Const
  (func $expr_mk_const (param $name i32) (param $lvls_off i32) (param $lvls_len i32) (result i32)
    (local $h i32)
    (local $i i32)
    (local.set $h (call $hash_mix (i32.const 0x103) (local.get $name)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $lvls_len)))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $lvls_len)))
        (local.set $h
          (call $hash_mix (local.get $h)
            (i32.load (i32.add (local.get $lvls_off) (i32.shl (local.get $i) (i32.const 2))))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (call $expr_intern
      (i32.const 3) (local.get $name) (local.get $lvls_off) (local.get $lvls_len) (i32.const 0)
      (local.get $h) (i32.const 0) (i32.const 0))
  )

  ;; 4 = App
  (func $expr_mk_app (param $fn i32) (param $arg i32) (result i32)
    (local $h i32)
    (local $fn_addr i32)
    (local $arg_addr i32)
    (local $lbr i32)
    (local $flags i32)
    (local.set $fn_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $fn) (i32.const 5))))
    (local.set $arg_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $arg) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x104) (local.get $fn)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $arg)))
    (local.set $lbr
      (call $u32_max
        (i32.load (i32.add (local.get $fn_addr) (i32.const 24)))
        (i32.load (i32.add (local.get $arg_addr) (i32.const 24)))))
    (local.set $flags
      (i32.or
        (i32.load (i32.add (local.get $fn_addr) (i32.const 28)))
        (i32.load (i32.add (local.get $arg_addr) (i32.const 28)))))
    (call $expr_intern
      (i32.const 4) (local.get $fn) (local.get $arg) (i32.const 0) (i32.const 0)
      (local.get $h) (local.get $lbr) (local.get $flags))
  )

  ;; 5 = Lam
  (func $expr_mk_lam (param $name i32) (param $dom i32) (param $body i32) (param $binfo i32) (result i32)
    (local $h i32)
    (local $dom_addr i32)
    (local $body_addr i32)
    (local $blbr i32)
    (local $lbr i32)
    (local $flags i32)
    (local.set $dom_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $dom) (i32.const 5))))
    (local.set $body_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $body) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x105) (local.get $name)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $dom)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $body)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $binfo)))
    (local.set $blbr (i32.load (i32.add (local.get $body_addr) (i32.const 24))))
    (if (i32.gt_u (local.get $blbr) (i32.const 0))
      (then (local.set $blbr (i32.sub (local.get $blbr) (i32.const 1))))
    )
    (local.set $lbr (call $u32_max (i32.load (i32.add (local.get $dom_addr) (i32.const 24))) (local.get $blbr)))
    (local.set $flags
      (i32.or
        (i32.load (i32.add (local.get $dom_addr) (i32.const 28)))
        (i32.load (i32.add (local.get $body_addr) (i32.const 28)))))
    (call $expr_intern
      (i32.const 5) (local.get $name) (local.get $dom) (local.get $body) (local.get $binfo)
      (local.get $h) (local.get $lbr) (local.get $flags))
  )

  ;; 6 = ForallE
  (func $expr_mk_forall (param $name i32) (param $dom i32) (param $body i32) (param $binfo i32) (result i32)
    (local $h i32)
    (local $dom_addr i32)
    (local $body_addr i32)
    (local $blbr i32)
    (local $lbr i32)
    (local $flags i32)
    (local.set $dom_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $dom) (i32.const 5))))
    (local.set $body_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $body) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x106) (local.get $name)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $dom)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $body)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $binfo)))
    (local.set $blbr (i32.load (i32.add (local.get $body_addr) (i32.const 24))))
    (if (i32.gt_u (local.get $blbr) (i32.const 0))
      (then (local.set $blbr (i32.sub (local.get $blbr) (i32.const 1))))
    )
    (local.set $lbr (call $u32_max (i32.load (i32.add (local.get $dom_addr) (i32.const 24))) (local.get $blbr)))
    (local.set $flags
      (i32.or
        (i32.load (i32.add (local.get $dom_addr) (i32.const 28)))
        (i32.load (i32.add (local.get $body_addr) (i32.const 28)))))
    (call $expr_intern
      (i32.const 6) (local.get $name) (local.get $dom) (local.get $body) (local.get $binfo)
      (local.get $h) (local.get $lbr) (local.get $flags))
  )

  ;; 7 = LetE
  (func $expr_mk_let (param $name i32) (param $ty i32) (param $val i32) (param $body i32) (result i32)
    (local $h i32)
    (local $ty_addr i32)
    (local $val_addr i32)
    (local $body_addr i32)
    (local $blbr i32)
    (local $lbr i32)
    (local $flags i32)
    (local.set $ty_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $ty) (i32.const 5))))
    (local.set $val_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $val) (i32.const 5))))
    (local.set $body_addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $body) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x107) (local.get $name)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $ty)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $val)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $body)))
    (local.set $blbr (i32.load (i32.add (local.get $body_addr) (i32.const 24))))
    (if (i32.gt_u (local.get $blbr) (i32.const 0))
      (then (local.set $blbr (i32.sub (local.get $blbr) (i32.const 1))))
    )
    (local.set $lbr
      (call $u32_max
        (call $u32_max
          (i32.load (i32.add (local.get $ty_addr) (i32.const 24)))
          (i32.load (i32.add (local.get $val_addr) (i32.const 24))))
        (local.get $blbr)))
    (local.set $flags
      (i32.or
        (i32.or
          (i32.load (i32.add (local.get $ty_addr) (i32.const 28)))
          (i32.load (i32.add (local.get $val_addr) (i32.const 28))))
        (i32.load (i32.add (local.get $body_addr) (i32.const 28)))))
    (call $expr_intern
      (i32.const 7) (local.get $name) (local.get $ty) (local.get $val) (local.get $body)
      (local.get $h) (local.get $lbr) (local.get $flags))
  )

  ;; 8 = LitNat
  (func $expr_mk_lit_nat (param $lo i32) (param $hi i32) (result i32)
    (local $h i32)
    (local.set $h (call $hash_mix (i32.const 0x108) (local.get $lo)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $hi)))
    (call $expr_intern
      (i32.const 8) (local.get $lo) (local.get $hi) (i32.const 0) (i32.const 0)
      (local.get $h) (i32.const 0) (i32.const 0))
  )

  ;; 9 = LitStr
  (func $expr_mk_lit_str (param $str_off i32) (result i32)
    (local $h i32)
    (local.set $h (call $hash_mix (i32.const 0x109) (call $str_hash (local.get $str_off))))
    (call $expr_intern
      (i32.const 9) (local.get $str_off) (i32.const 0) (i32.const 0) (i32.const 0)
      (local.get $h) (i32.const 0) (i32.const 0))
  )

  ;; 10 = Proj
  (func $expr_mk_proj (param $sname i32) (param $idx i32) (param $expr i32) (result i32)
    (local $h i32)
    (local $eaddr i32)
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $expr) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x10A) (local.get $sname)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $idx)))
    (local.set $h (call $hash_mix (local.get $h) (local.get $expr)))
    (call $expr_intern
      (i32.const 10) (local.get $sname) (local.get $idx) (local.get $expr) (i32.const 0)
      (local.get $h)
      (i32.load (i32.add (local.get $eaddr) (i32.const 24)))
      (i32.load (i32.add (local.get $eaddr) (i32.const 28))))
  )

  ;; 11 = MData
  (func $expr_mk_mdata (param $inner i32) (result i32)
    (local $h i32)
    (local $eaddr i32)
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $inner) (i32.const 5))))
    (local.set $h (call $hash_mix (i32.const 0x10B) (local.get $inner)))
    (call $expr_intern
      (i32.const 11) (local.get $inner) (i32.const 0) (i32.const 0) (i32.const 0)
      (local.get $h)
      (i32.load (i32.add (local.get $eaddr) (i32.const 24)))
      (i32.load (i32.add (local.get $eaddr) (i32.const 28))))
  )

  ;; ===========================================================================
  ;; Subst Cache Helpers (0x02700000, mask 0x7FFF, 16 B/entry)
  ;; Entry: [expr_id, offset, result_id, epoch]
  ;; ===========================================================================
  (func $subst_next_epoch (result i32)
    (local $e i32)
    (local.set $e (i32.add (global.get $g_subst_epoch) (i32.const 1)))
    (if (i32.eqz (local.get $e)) (then (local.set $e (i32.const 1))))
    (global.set $g_subst_epoch (local.get $e))
    (local.get $e)
  )

  (func $subst_cache_get (param $expr i32) (param $off i32) (param $epoch i32) (result i32)
    (local $slot i32)
    (local $addr i32)
    (local.set $slot (i32.and (call $hash_mix (local.get $expr) (local.get $off)) (i32.const 0x7FFF)))
    (local.set $addr (i32.add (i32.const 0x02700000) (i32.shl (local.get $slot) (i32.const 4))))
    (if (i32.and
          (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 12))) (local.get $epoch))
          (i32.and
            (i32.eq (i32.load (local.get $addr)) (local.get $expr))
            (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $off))))
      (then (return (i32.load (i32.add (local.get $addr) (i32.const 8)))))
    )
    (i32.const 0)
  )

  (func $subst_cache_put (param $expr i32) (param $off i32) (param $res i32) (param $epoch i32)
    (local $slot i32)
    (local $addr i32)
    (local.set $slot (i32.and (call $hash_mix (local.get $expr) (local.get $off)) (i32.const 0x7FFF)))
    (local.set $addr (i32.add (i32.const 0x02700000) (i32.shl (local.get $slot) (i32.const 4))))
    (i32.store (local.get $addr) (local.get $expr))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $off))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $res))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $epoch))
  )

  ;; Work Stack A frame push helper (24 B/frame: [state, expr, depth, r1, r2, r3])
  ;; Returns 1 on success, 0 on stack overflow (sets error 13).
  (func $spa_push_frame (param $expr i32) (param $depth i32) (result i32)
    (local $sp i32)
    (local $next i32)
    (local.set $sp (global.get $g_sp_a))
    (local.set $next (i32.add (local.get $sp) (i32.const 24)))
    (if (i32.gt_u (local.get $next) (i32.const 0x02BFFFF0))
      (then
        (call $set_error (i32.const 13) (local.get $sp) (i32.const 24))
        (return (i32.const 0))
      )
    )
    (i32.store (local.get $sp) (i32.const 0))
    (i32.store (i32.add (local.get $sp) (i32.const 4)) (local.get $expr))
    (i32.store (i32.add (local.get $sp) (i32.const 8)) (local.get $depth))
    (global.set $g_sp_a (local.get $next))
    (i32.const 1)
  )

  ;; ===========================================================================
  ;; $expr_lift_bvars(e, start, delta) -> ExprId (iterative on Work Stack A)
  ;; ===========================================================================
  (func $expr_lift_bvars (param $e i32) (param $start i32) (param $delta i32) (result i32)
    (local $eaddr i32)
    (local $epoch i32)
    (local $base_sp i32)
    (local $fp i32)
    (local $state i32)
    (local $cur i32)
    (local $cutoff i32)
    (local $tag i32)
    (local $res i32)
    (local $cached i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $idx i32)

    ;; O(1) fast path
    (if (i32.eqz (local.get $delta)) (then (return (local.get $e))))
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.le_u (i32.load (i32.add (local.get $eaddr) (i32.const 24))) (local.get $start))
      (then (return (local.get $e)))
    )

    (local.set $epoch (call $subst_next_epoch))
    (local.set $base_sp (global.get $g_sp_a))
    (if (i32.eqz (call $spa_push_frame (local.get $e) (local.get $start)))
      (then (return (i32.const 0)))
    )

    (block $done
      (loop $lp
        (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 24)))
        (local.set $state (i32.load (local.get $fp)))
        (local.set $cur (i32.load (i32.add (local.get $fp) (i32.const 4))))
        (local.set $cutoff (i32.load (i32.add (local.get $fp) (i32.const 8))))
        (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
        (local.set $tag (i32.load (local.get $eaddr)))

        (if (i32.eqz (local.get $state))
          (then
            ;; Subtree fast path
            (if (i32.le_u (i32.load (i32.add (local.get $eaddr) (i32.const 24))) (local.get $cutoff))
              (then
                (local.set $res (local.get $cur))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; Cache lookup
            (local.set $cached (call $subst_cache_get (local.get $cur) (local.get $cutoff) (local.get $epoch)))
            (if (local.get $cached)
              (then
                (local.set $res (local.get $cached))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; BVar
            (if (i32.eqz (local.get $tag))
              (then
                (local.set $idx (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                (if (i32.ge_u (local.get $idx) (local.get $cutoff))
                  (then (local.set $res (call $expr_mk_bvar (i32.add (local.get $idx) (local.get $delta)))))
                  (else (local.set $res (local.get $cur)))
                )
                (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; App (4), MData (11) -> child1 at +4
            (if (i32.or (i32.eq (local.get $tag) (i32.const 4)) (i32.eq (local.get $tag) (i32.const 11)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $cutoff)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Lam (5), ForallE (6), LetE (7) -> child1 (dom/ty) at +8
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $cutoff)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Proj (10) -> child1 (expr) at +12
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $cutoff)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Fallback
            (local.set $res (local.get $cur))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 1))
          (then
            ;; App (4): push arg (+8) at cutoff
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $cutoff)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Lam (5) / ForallE (6): push body (+12) at cutoff + 1
            (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame
                      (i32.load (i32.add (local.get $eaddr) (i32.const 12)))
                      (i32.add (local.get $cutoff) (i32.const 1))))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; LetE (7): push val (+12) at cutoff
            (if (i32.eq (local.get $tag) (i32.const 7))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $cutoff)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Proj (10)
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_proj
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (i32.load (i32.add (local.get $eaddr) (i32.const 8)))
                        (local.get $res)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; MData (11)
            (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
              (then (local.set $res (local.get $cur)))
              (else (local.set $res (call $expr_mk_mdata (local.get $res))))
            )
            (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
            ;; App (4)
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 8)))))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $res))))
                )
                (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; Lam (5)
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_lam
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; ForallE (6)
            (if (i32.eq (local.get $tag) (i32.const 6))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_forall
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; LetE (7): save r2, push body (+16) at cutoff + 1
            (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $res))
            (i32.store (local.get $fp) (i32.const 3))
            (if (i32.eqz (call $spa_push_frame
                  (i32.load (i32.add (local.get $eaddr) (i32.const 16)))
                  (i32.add (local.get $cutoff) (i32.const 1))))
              (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
            )
            (br $lp)
          )
        )

        ;; state == 3 (LetE finish)
        (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
        (local.set $r2 (i32.load (i32.add (local.get $fp) (i32.const 16))))
        (if (i32.and
              (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
              (i32.and
                (i32.eq (local.get $r2) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 16))))))
          (then (local.set $res (local.get $cur)))
          (else
            (local.set $res
              (call $expr_mk_let
                (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                (local.get $r1)
                (local.get $r2)
                (local.get $res)))
          )
        )
        (call $subst_cache_put (local.get $cur) (local.get $cutoff) (local.get $res) (local.get $epoch))
        (global.set $g_sp_a (local.get $fp))
        (br $lp)
      )
    )
    (local.get $res)
  )

  ;; ===========================================================================
  ;; $expr_instantiate1(e, subst) -> ExprId (iterative on Work Stack A)
  ;; ===========================================================================
  (func $expr_instantiate1 (param $e i32) (param $subst i32) (result i32)
    (local $eaddr i32)
    (local $epoch i32)
    (local $base_sp i32)
    (local $fp i32)
    (local $state i32)
    (local $cur i32)
    (local $depth i32)
    (local $tag i32)
    (local $res i32)
    (local $cached i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $idx i32)

    ;; O(1) fast path: closed expression
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.eqz (i32.load (i32.add (local.get $eaddr) (i32.const 24))))
      (then (return (local.get $e)))
    )

    (local.set $epoch (call $subst_next_epoch))
    (local.set $base_sp (global.get $g_sp_a))
    (if (i32.eqz (call $spa_push_frame (local.get $e) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (block $done
      (loop $lp
        (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 24)))
        (local.set $state (i32.load (local.get $fp)))
        (local.set $cur (i32.load (i32.add (local.get $fp) (i32.const 4))))
        (local.set $depth (i32.load (i32.add (local.get $fp) (i32.const 8))))
        (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
        (local.set $tag (i32.load (local.get $eaddr)))

        (if (i32.eqz (local.get $state))
          (then
            ;; Subtree fast path: loose_bvar_range <= depth
            (if (i32.le_u (i32.load (i32.add (local.get $eaddr) (i32.const 24))) (local.get $depth))
              (then
                (local.set $res (local.get $cur))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; Cache lookup
            (local.set $cached (call $subst_cache_get (local.get $cur) (local.get $depth) (local.get $epoch)))
            (if (local.get $cached)
              (then
                (local.set $res (local.get $cached))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; BVar
            (if (i32.eqz (local.get $tag))
              (then
                (local.set $idx (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                (if (i32.eq (local.get $idx) (local.get $depth))
                  (then
                    (local.set $res (call $expr_lift_bvars (local.get $subst) (i32.const 0) (local.get $depth)))
                  )
                  (else
                    (if (i32.gt_u (local.get $idx) (local.get $depth))
                      (then (local.set $res (call $expr_mk_bvar (i32.sub (local.get $idx) (i32.const 1)))))
                      (else (local.set $res (local.get $cur)))
                    )
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; App (4), MData (11)
            (if (i32.or (i32.eq (local.get $tag) (i32.const 4)) (i32.eq (local.get $tag) (i32.const 11)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Lam (5), ForallE (6), LetE (7)
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Proj (10)
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (local.set $res (local.get $cur))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 1))
          (then
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame
                      (i32.load (i32.add (local.get $eaddr) (i32.const 12)))
                      (i32.add (local.get $depth) (i32.const 1))))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 7))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_proj
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (i32.load (i32.add (local.get $eaddr) (i32.const 8)))
                        (local.get $res)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; MData (11)
            (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
              (then (local.set $res (local.get $cur)))
              (else (local.set $res (call $expr_mk_mdata (local.get $res))))
            )
            (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 8)))))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $res))))
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_lam
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 6))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_forall
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; LetE (7): save r2, push body (+16) at depth + 1
            (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $res))
            (i32.store (local.get $fp) (i32.const 3))
            (if (i32.eqz (call $spa_push_frame
                  (i32.load (i32.add (local.get $eaddr) (i32.const 16)))
                  (i32.add (local.get $depth) (i32.const 1))))
              (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
            )
            (br $lp)
          )
        )

        ;; state == 3 (LetE finish)
        (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
        (local.set $r2 (i32.load (i32.add (local.get $fp) (i32.const 16))))
        (if (i32.and
              (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
              (i32.and
                (i32.eq (local.get $r2) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 16))))))
          (then (local.set $res (local.get $cur)))
          (else
            (local.set $res
              (call $expr_mk_let
                (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                (local.get $r1)
                (local.get $r2)
                (local.get $res)))
          )
        )
        (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
        (global.set $g_sp_a (local.get $fp))
        (br $lp)
      )
    )
    (local.get $res)
  )

  ;; ===========================================================================
  ;; $expr_instantiate_rev(e, args_ptr, n) -> ExprId (iterative on Work Stack A)
  ;; Substitutes BVar(0)..BVar(n-1) from args[n-1]..args[0]
  ;; ===========================================================================
  (func $expr_instantiate_rev (param $e i32) (param $args_ptr i32) (param $n i32) (result i32)
    (local $eaddr i32)
    (local $epoch i32)
    (local $base_sp i32)
    (local $fp i32)
    (local $state i32)
    (local $cur i32)
    (local $depth i32)
    (local $tag i32)
    (local $res i32)
    (local $cached i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $idx i32)
    (local $k i32)
    (local $subst i32)

    ;; O(1) fast path
    (if (i32.eqz (local.get $n)) (then (return (local.get $e))))
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.eqz (i32.load (i32.add (local.get $eaddr) (i32.const 24))))
      (then (return (local.get $e)))
    )

    (local.set $epoch (call $subst_next_epoch))
    (local.set $base_sp (global.get $g_sp_a))
    (if (i32.eqz (call $spa_push_frame (local.get $e) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (block $done
      (loop $lp
        (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 24)))
        (local.set $state (i32.load (local.get $fp)))
        (local.set $cur (i32.load (i32.add (local.get $fp) (i32.const 4))))
        (local.set $depth (i32.load (i32.add (local.get $fp) (i32.const 8))))
        (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
        (local.set $tag (i32.load (local.get $eaddr)))

        (if (i32.eqz (local.get $state))
          (then
            (if (i32.le_u (i32.load (i32.add (local.get $eaddr) (i32.const 24))) (local.get $depth))
              (then
                (local.set $res (local.get $cur))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (local.set $cached (call $subst_cache_get (local.get $cur) (local.get $depth) (local.get $epoch)))
            (if (local.get $cached)
              (then
                (local.set $res (local.get $cached))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eqz (local.get $tag))
              (then
                (local.set $idx (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                (if (i32.lt_u (local.get $idx) (local.get $depth))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
                    (if (i32.lt_u (local.get $k) (local.get $n))
                      (then
                        (local.set $subst
                          (i32.load
                            (i32.add (local.get $args_ptr)
                              (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
                        (local.set $res (call $expr_lift_bvars (local.get $subst) (i32.const 0) (local.get $depth)))
                      )
                      (else
                        (local.set $res (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n))))
                      )
                    )
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.or (i32.eq (local.get $tag) (i32.const 4)) (i32.eq (local.get $tag) (i32.const 11)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (local.set $res (local.get $cur))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 1))
          (then
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame
                      (i32.load (i32.add (local.get $eaddr) (i32.const 12)))
                      (i32.add (local.get $depth) (i32.const 1))))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 7))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_proj
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (i32.load (i32.add (local.get $eaddr) (i32.const 8)))
                        (local.get $res)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
              (then (local.set $res (local.get $cur)))
              (else (local.set $res (call $expr_mk_mdata (local.get $res))))
            )
            (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 8)))))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $res))))
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_lam
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 6))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_forall
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $res))
            (i32.store (local.get $fp) (i32.const 3))
            (if (i32.eqz (call $spa_push_frame
                  (i32.load (i32.add (local.get $eaddr) (i32.const 16)))
                  (i32.add (local.get $depth) (i32.const 1))))
              (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
            )
            (br $lp)
          )
        )

        ;; state == 3 (LetE finish)
        (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
        (local.set $r2 (i32.load (i32.add (local.get $fp) (i32.const 16))))
        (if (i32.and
              (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
              (i32.and
                (i32.eq (local.get $r2) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 16))))))
          (then (local.set $res (local.get $cur)))
          (else
            (local.set $res
              (call $expr_mk_let
                (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                (local.get $r1)
                (local.get $r2)
                (local.get $res)))
          )
        )
        (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
        (global.set $g_sp_a (local.get $fp))
        (br $lp)
      )
    )
    (local.get $res)
  )

  ;; ===========================================================================
  ;; $expr_abstract1(e, fvar_id) -> ExprId (iterative on Work Stack A)
  ;; ===========================================================================
  (func $expr_abstract1 (param $e i32) (param $fvar_id i32) (result i32)
    (local $eaddr i32)
    (local $epoch i32)
    (local $base_sp i32)
    (local $fp i32)
    (local $state i32)
    (local $cur i32)
    (local $depth i32)
    (local $tag i32)
    (local $res i32)
    (local $cached i32)
    (local $r1 i32)
    (local $r2 i32)

    ;; O(1) fast path: no FVars anywhere in e
    (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $e) (i32.const 5))))
    (if (i32.eqz (i32.and (i32.load (i32.add (local.get $eaddr) (i32.const 28))) (i32.const 1)))
      (then (return (local.get $e)))
    )

    (local.set $epoch (call $subst_next_epoch))
    (local.set $base_sp (global.get $g_sp_a))
    (if (i32.eqz (call $spa_push_frame (local.get $e) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (block $done
      (loop $lp
        (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 24)))
        (local.set $state (i32.load (local.get $fp)))
        (local.set $cur (i32.load (i32.add (local.get $fp) (i32.const 4))))
        (local.set $depth (i32.load (i32.add (local.get $fp) (i32.const 8))))
        (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
        (local.set $tag (i32.load (local.get $eaddr)))

        (if (i32.eqz (local.get $state))
          (then
            ;; Subtree fast path: has_fvar == 0
            (if (i32.eqz (i32.and (i32.load (i32.add (local.get $eaddr) (i32.const 28))) (i32.const 1)))
              (then
                (local.set $res (local.get $cur))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (local.set $cached (call $subst_cache_get (local.get $cur) (local.get $depth) (local.get $epoch)))
            (if (local.get $cached)
              (then
                (local.set $res (local.get $cached))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; FVar (1)
            (if (i32.eq (local.get $tag) (i32.const 1))
              (then
                (if (i32.eq (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $fvar_id))
                  (then (local.set $res (call $expr_mk_bvar (local.get $depth))))
                  (else (local.set $res (local.get $cur)))
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.or (i32.eq (local.get $tag) (i32.const 4)) (i32.eq (local.get $tag) (i32.const 11)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (local.set $res (local.get $cur))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 1))
          (then
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.or (i32.eq (local.get $tag) (i32.const 5)) (i32.eq (local.get $tag) (i32.const 6)))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame
                      (i32.load (i32.add (local.get $eaddr) (i32.const 12)))
                      (i32.add (local.get $depth) (i32.const 1))))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 7))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (local.get $depth)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_proj
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (i32.load (i32.add (local.get $eaddr) (i32.const 8)))
                        (local.get $res)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
              (then (local.set $res (local.get $cur)))
              (else (local.set $res (call $expr_mk_mdata (local.get $res))))
            )
            (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 8)))))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $res))))
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_lam
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 6))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_forall
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $res))
            (i32.store (local.get $fp) (i32.const 3))
            (if (i32.eqz (call $spa_push_frame
                  (i32.load (i32.add (local.get $eaddr) (i32.const 16)))
                  (i32.add (local.get $depth) (i32.const 1))))
              (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
            )
            (br $lp)
          )
        )

        ;; state == 3 (LetE finish)
        (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
        (local.set $r2 (i32.load (i32.add (local.get $fp) (i32.const 16))))
        (if (i32.and
              (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
              (i32.and
                (i32.eq (local.get $r2) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 16))))))
          (then (local.set $res (local.get $cur)))
          (else
            (local.set $res
              (call $expr_mk_let
                (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                (local.get $r1)
                (local.get $r2)
                (local.get $res)))
          )
        )
        (call $subst_cache_put (local.get $cur) (local.get $depth) (local.get $res) (local.get $epoch))
        (global.set $g_sp_a (local.get $fp))
        (br $lp)
      )
    )
    (local.get $res)
  )

  ;; ===========================================================================
  ;; $expr_subst_levels(e, params_off, args_off, len) -> ExprId (iterative)
  ;; ===========================================================================
  (func $expr_subst_levels (param $e i32) (param $params_off i32) (param $args_off i32) (param $len i32) (result i32)
    (local $eaddr i32)
    (local $epoch i32)
    (local $base_sp i32)
    (local $fp i32)
    (local $state i32)
    (local $cur i32)
    (local $tag i32)
    (local $res i32)
    (local $cached i32)
    (local $r1 i32)
    (local $r2 i32)
    (local $lvl i32)
    (local $nlvl i32)
    (local $lvls_off i32)
    (local $lvls_len i32)
    (local $i i32)
    (local $changed i32)
    (local $new_off i32)

    (if (i32.eqz (local.get $len)) (then (return (local.get $e))))

    (local.set $epoch (call $subst_next_epoch))
    (local.set $base_sp (global.get $g_sp_a))
    (if (i32.eqz (call $spa_push_frame (local.get $e) (i32.const 0)))
      (then (return (i32.const 0)))
    )

    (block $done
      (loop $lp
        (br_if $done (i32.le_u (global.get $g_sp_a) (local.get $base_sp)))
        (local.set $fp (i32.sub (global.get $g_sp_a) (i32.const 24)))
        (local.set $state (i32.load (local.get $fp)))
        (local.set $cur (i32.load (i32.add (local.get $fp) (i32.const 4))))
        (local.set $eaddr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $cur) (i32.const 5))))
        (local.set $tag (i32.load (local.get $eaddr)))

        (if (i32.eqz (local.get $state))
          (then
            (local.set $cached (call $subst_cache_get (local.get $cur) (i32.const 0) (local.get $epoch)))
            (if (local.get $cached)
              (then
                (local.set $res (local.get $cached))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; Sort (2)
            (if (i32.eq (local.get $tag) (i32.const 2))
              (then
                (local.set $lvl (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                (local.set $nlvl (call $level_subst (local.get $lvl) (local.get $params_off) (local.get $args_off) (local.get $len)))
                (if (i32.eq (local.get $nlvl) (local.get $lvl))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_sort (local.get $nlvl))))
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; Const (3)
            (if (i32.eq (local.get $tag) (i32.const 3))
              (then
                (local.set $lvls_off (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                (local.set $lvls_len (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (local.set $changed (i32.const 0))
                (local.set $i (i32.const 0))
                (block $chk_done
                  (loop $chk_lp
                    (br_if $chk_done (i32.ge_u (local.get $i) (local.get $lvls_len)))
                    (local.set $lvl (i32.load (i32.add (local.get $lvls_off) (i32.shl (local.get $i) (i32.const 2)))))
                    (if (i32.ne
                          (call $level_subst (local.get $lvl) (local.get $params_off) (local.get $args_off) (local.get $len))
                          (local.get $lvl))
                      (then
                        (local.set $changed (i32.const 1))
                        (br $chk_done)
                      )
                    )
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br $chk_lp)
                  )
                )
                (if (i32.eqz (local.get $changed))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $new_off (call $aux_alloc (local.get $lvls_len)))
                    (if (i32.eqz (local.get $new_off))
                      (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                    )
                    (local.set $i (i32.const 0))
                    (block $fill_done
                      (loop $fill_lp
                        (br_if $fill_done (i32.ge_u (local.get $i) (local.get $lvls_len)))
                        (local.set $lvl (i32.load (i32.add (local.get $lvls_off) (i32.shl (local.get $i) (i32.const 2)))))
                        (i32.store
                          (i32.add (local.get $new_off) (i32.shl (local.get $i) (i32.const 2)))
                          (call $level_subst (local.get $lvl) (local.get $params_off) (local.get $args_off) (local.get $len)))
                        (local.set $i (i32.add (local.get $i) (i32.const 1)))
                        (br $fill_lp)
                      )
                    )
                    (local.set $res
                      (call $expr_mk_const
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $new_off)
                        (local.get $lvls_len)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            ;; App (4), MData (11)
            (if (i32.or (i32.eq (local.get $tag) (i32.const 4)) (i32.eq (local.get $tag) (i32.const 11)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 4))) (i32.const 0)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Lam (5), ForallE (6), LetE (7)
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (i32.const 0)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; Proj (10)
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (i32.store (local.get $fp) (i32.const 1))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (i32.const 0)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            ;; BVar (0), FVar (1), LitNat (8), LitStr (9)
            (local.set $res (local.get $cur))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 1))
          (then
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 8))) (i32.const 0)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.and (i32.ge_u (local.get $tag) (i32.const 5)) (i32.le_u (local.get $tag) (i32.const 7)))
              (then
                (i32.store (i32.add (local.get $fp) (i32.const 12)) (local.get $res))
                (i32.store (local.get $fp) (i32.const 2))
                (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 12))) (i32.const 0)))
                  (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
                )
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 10))
              (then
                (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_proj
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (i32.load (i32.add (local.get $eaddr) (i32.const 8)))
                        (local.get $res)))
                  )
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
              (then (local.set $res (local.get $cur)))
              (else (local.set $res (call $expr_mk_mdata (local.get $res))))
            )
            (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
            (global.set $g_sp_a (local.get $fp))
            (br $lp)
          )
        )

        (if (i32.eq (local.get $state) (i32.const 2))
          (then
            (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
            (if (i32.eq (local.get $tag) (i32.const 4))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 4))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 8)))))
                  (then (local.set $res (local.get $cur)))
                  (else (local.set $res (call $expr_mk_app (local.get $r1) (local.get $res))))
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 5))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_lam
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (if (i32.eq (local.get $tag) (i32.const 6))
              (then
                (if (i32.and
                      (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
                      (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 12)))))
                  (then (local.set $res (local.get $cur)))
                  (else
                    (local.set $res
                      (call $expr_mk_forall
                        (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                        (local.get $r1)
                        (local.get $res)
                        (i32.load (i32.add (local.get $eaddr) (i32.const 16)))))
                  )
                )
                (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
                (global.set $g_sp_a (local.get $fp))
                (br $lp)
              )
            )
            (i32.store (i32.add (local.get $fp) (i32.const 16)) (local.get $res))
            (i32.store (local.get $fp) (i32.const 3))
            (if (i32.eqz (call $spa_push_frame (i32.load (i32.add (local.get $eaddr) (i32.const 16))) (i32.const 0)))
              (then (global.set $g_sp_a (local.get $base_sp)) (return (i32.const 0)))
            )
            (br $lp)
          )
        )

        ;; state == 3 (LetE finish)
        (local.set $r1 (i32.load (i32.add (local.get $fp) (i32.const 12))))
        (local.set $r2 (i32.load (i32.add (local.get $fp) (i32.const 16))))
        (if (i32.and
              (i32.eq (local.get $r1) (i32.load (i32.add (local.get $eaddr) (i32.const 8))))
              (i32.and
                (i32.eq (local.get $r2) (i32.load (i32.add (local.get $eaddr) (i32.const 12))))
                (i32.eq (local.get $res) (i32.load (i32.add (local.get $eaddr) (i32.const 16))))))
          (then (local.set $res (local.get $cur)))
          (else
            (local.set $res
              (call $expr_mk_let
                (i32.load (i32.add (local.get $eaddr) (i32.const 4)))
                (local.get $r1)
                (local.get $r2)
                (local.get $res)))
          )
        )
        (call $subst_cache_put (local.get $cur) (i32.const 0) (local.get $res) (local.get $epoch))
        (global.set $g_sp_a (local.get $fp))
        (br $lp)
      )
    )
    (local.get $res)
  )
