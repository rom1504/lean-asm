  ;; ===========================================================================
  ;; 06_wasi.wat — Standalone WASI Preview 1 CLI Entry Point (`_start`)
  ;; ===========================================================================
  ;; Scratch memory layout (inside reserved 0x0000..0x0000FFFC, after 0x0000..0x003F):
  ;;   0x00000100 : iov.buf_ptr (u32)
  ;;   0x00000104 : iov.buf_len (u32)
  ;;   0x00000108 : nread / nwritten (u32)
  ;;   0x00000110 : decimal digit reversal scratch (16 bytes)
  ;;   0x00000120 : stdout/stderr formatted message buffer ("OK <decls>\n" / "ERR <code>\n")
  ;;
  ;; Expects WASI Preview 1 imports prepended at top of module:
  ;;   $wasi_fd_read  (param i32 i32 i32 i32) (result i32)
  ;;   $wasi_fd_write (param i32 i32 i32 i32) (result i32)
  ;;   $wasi_proc_exit (param i32)

  ;; ---------------------------------------------------------------------------
  ;; Format unsigned 32-bit integer in decimal at $dst; returns bytes written
  ;; ---------------------------------------------------------------------------
  (func $wasi_fmt_u32 (param $val i32) (param $dst i32) (result i32)
    (local $len i32)
    (local $i i32)
    (local $digit i32)
    (if (i32.eqz (local.get $val))
      (then
        (i32.store8 (local.get $dst) (i32.const 48)) ;; '0'
        (return (i32.const 1))
      )
    )
    (local.set $len (i32.const 0))
    (block $done_digits
      (loop $digit_loop
        (br_if $done_digits (i32.eqz (local.get $val)))
        (local.set $digit (i32.rem_u (local.get $val) (i32.const 10)))
        (local.set $val (i32.div_u (local.get $val) (i32.const 10)))
        (i32.store8
          (i32.add (i32.const 0x00000110) (local.get $len))
          (i32.add (local.get $digit) (i32.const 48))
        )
        (local.set $len (i32.add (local.get $len) (i32.const 1)))
        (br $digit_loop)
      )
    )
    ;; Reverse into $dst
    (local.set $i (i32.const 0))
    (block $done_rev
      (loop $rev_loop
        (br_if $done_rev (i32.ge_u (local.get $i) (local.get $len)))
        (i32.store8
          (i32.add (local.get $dst) (local.get $i))
          (i32.load8_u
            (i32.add
              (i32.const 0x00000110)
              (i32.sub (i32.sub (local.get $len) (i32.const 1)) (local.get $i))
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $rev_loop)
      )
    )
    (local.get $len)
  )

  ;; ---------------------------------------------------------------------------
  ;; Write $len bytes starting at $ptr to WASI file descriptor $fd
  ;; ---------------------------------------------------------------------------
  (func $wasi_write_all (param $fd i32) (param $ptr i32) (param $len i32)
    (local $errno i32)
    (local $nw i32)
    (block $done
      (loop $write_loop
        (br_if $done (i32.eqz (local.get $len)))
        (i32.store (i32.const 0x00000100) (local.get $ptr))
        (i32.store (i32.const 0x00000104) (local.get $len))
        (i32.store (i32.const 0x00000108) (i32.const 0))
        (local.set $errno
          (call $wasi_fd_write
            (local.get $fd)
            (i32.const 0x00000100)
            (i32.const 1)
            (i32.const 0x00000108)
          )
        )
        (br_if $done (i32.ne (local.get $errno) (i32.const 0)))
        (local.set $nw (i32.load (i32.const 0x00000108)))
        (br_if $done (i32.eqz (local.get $nw)))
        (local.set $ptr (i32.add (local.get $ptr) (local.get $nw)))
        (local.set $len (i32.sub (local.get $len) (local.get $nw)))
        (br $write_loop)
      )
    )
  )

  ;; ---------------------------------------------------------------------------
  ;; Write "ERR <code>\n" to stderr (fd=2) and exit with status 1
  ;; ---------------------------------------------------------------------------
  (func $wasi_fail (param $code i32)
    (local $n i32)
    (i32.store8 (i32.const 0x00000120) (i32.const 69)) ;; 'E'
    (i32.store8 (i32.const 0x00000121) (i32.const 82)) ;; 'R'
    (i32.store8 (i32.const 0x00000122) (i32.const 82)) ;; 'R'
    (i32.store8 (i32.const 0x00000123) (i32.const 32)) ;; ' '
    (local.set $n (call $wasi_fmt_u32 (local.get $code) (i32.const 0x00000124)))
    (i32.store8 (i32.add (i32.const 0x00000124) (local.get $n)) (i32.const 10)) ;; '\n'
    (call $wasi_write_all (i32.const 2) (i32.const 0x00000120) (i32.add (i32.const 5) (local.get $n)))
    (call $wasi_proc_exit (i32.const 1))
  )

  ;; ---------------------------------------------------------------------------
  ;; WASI Preview 1 CLI Entry Point: _start
  ;; ---------------------------------------------------------------------------
  (func $wasi_start (export "_start")
    (local $total i32)
    (local $needed_end i32)
    (local $mem_bytes i32)
    (local $errno i32)
    (local $nread i32)
    (local $ok i32)
    (local $canaries i32)
    (local $n i32)

    ;; 1. Initialize kernel arenas, tables, and canaries
    (call $kernel_init)

    ;; 2. Stream stdin (fd=0) into Input Buffer at 0x03000000 in 64 KiB chunks
    (local.set $total (i32.const 0))
    (block $read_done
      (loop $read_loop
        ;; Ensure [0x03000000 + total, 0x03000000 + total + 65536) is within linear memory
        (local.set $needed_end
          (i32.add (i32.add (i32.const 0x03000000) (local.get $total)) (i32.const 65536))
        )
        (block $mem_ok
          (loop $grow_loop
            (local.set $mem_bytes (i32.shl (memory.size) (i32.const 16)))
            (br_if $mem_ok (i32.le_u (local.get $needed_end) (local.get $mem_bytes)))
            ;; Grow in 64-page (4 MiB) increments
            (if (i32.eq (memory.grow (i32.const 64)) (i32.const -1))
              (then
                (call $set_error (i32.const 1) (local.get $total) (i32.const 64))
                (call $wasi_fail (i32.const 1))
                (return)
              )
            )
            (br $grow_loop)
          )
        )

        ;; Set up iov at 0x00000100: { buf_ptr = 0x03000000 + total, buf_len = 65536 }
        (i32.store (i32.const 0x00000100) (i32.add (i32.const 0x03000000) (local.get $total)))
        (i32.store (i32.const 0x00000104) (i32.const 65536))
        (i32.store (i32.const 0x00000108) (i32.const 0))

        (local.set $errno
          (call $wasi_fd_read
            (i32.const 0)
            (i32.const 0x00000100)
            (i32.const 1)
            (i32.const 0x00000108)
          )
        )
        (if (i32.ne (local.get $errno) (i32.const 0))
          (then
            (call $set_error (i32.const 98) (local.get $errno) (local.get $total))
            (call $wasi_fail (i32.const 98))
            (return)
          )
        )

        (local.set $nread (i32.load (i32.const 0x00000108)))
        (br_if $read_done (i32.eqz (local.get $nread)))
        (local.set $total (i32.add (local.get $total) (local.get $nread)))
        (br $read_loop)
      )
    )

    ;; 3. Type-check streamed NDJSON payload
    (local.set $ok (call $check_ndjson (i32.const 0x03000000) (local.get $total)))
    (local.set $canaries (call $check_canaries))

    ;; 4. Report result and exit
    (if (i32.and (i32.eq (local.get $ok) (i32.const 1)) (i32.eq (local.get $canaries) (i32.const 1)))
      (then
        ;; Format "OK <decls>\n" at 0x00000120 and write to stdout (fd=1)
        (i32.store8 (i32.const 0x00000120) (i32.const 79)) ;; 'O'
        (i32.store8 (i32.const 0x00000121) (i32.const 75)) ;; 'K'
        (i32.store8 (i32.const 0x00000122) (i32.const 32)) ;; ' '
        (local.set $n (call $wasi_fmt_u32 (call $get_ndjson_decls_checked) (i32.const 0x00000123)))
        (i32.store8 (i32.add (i32.const 0x00000123) (local.get $n)) (i32.const 10)) ;; '\n'
        (call $wasi_write_all (i32.const 1) (i32.const 0x00000120) (i32.add (i32.const 4) (local.get $n)))
        (call $wasi_proc_exit (i32.const 0))
      )
      (else
        ;; Format "ERR <code>\n" (99 if canary failed, else $get_error()) to stderr (fd=2)
        (if (i32.eqz (local.get $canaries))
          (then (call $wasi_fail (i32.const 99)))
          (else (call $wasi_fail (call $get_error)))
        )
      )
    )
  )
