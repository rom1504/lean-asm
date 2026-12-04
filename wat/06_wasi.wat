  ;; ===========================================================================
  ;; 06_wasi.wat — Standalone WASI Preview 1 Streaming CLI Entry Point (`_start`)
  ;; ===========================================================================
  ;; Scratch memory layout (inside reserved 0x0000..0x0000FFFC, after 0x0000..0x003F):
  ;;   0x00000100 : iov.buf_ptr (u32)
  ;;   0x00000104 : iov.buf_len (u32)
  ;;   0x00000108 : nread / nwritten (u32)
  ;;   0x00000110 : decimal digit reversal scratch (16 bytes)
  ;;   0x00000120 : stdout/stderr formatted message buffer ("OK <decls> (<ms> ms)\n" / "ERR <code>\n")
  ;;   0x00000180 : start timestamp (u64 nanoseconds, CLOCK_MONOTONIC)
  ;;   0x00000188 : end timestamp (u64 nanoseconds, CLOCK_MONOTONIC)
  ;;
  ;; Streaming Line Buffer:
  ;;   0x42000000 .. 0x43FFFFF0 (32 MiB capacity = 0x01FFFFF0 bytes, 256 KiB read chunks)
  ;;
  ;; Expects WASI Preview 1 imports prepended at top of module:
  ;;   $wasi_fd_read        (param i32 i32 i32 i32) (result i32)
  ;;   $wasi_fd_write       (param i32 i32 i32 i32) (result i32)
  ;;   $wasi_clock_time_get (param i32 i64 i32) (result i32)
  ;;   $wasi_proc_exit      (param i32)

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
  ;; WASI Preview 1 CLI Entry Point: _start (Streaming Line-by-Line NDJSON)
  ;; ---------------------------------------------------------------------------
  (func $wasi_start (export "_start")
    (local $valid_len i32)
    (local $avail i32)
    (local $chunk i32)
    (local $errno i32)
    (local $nread i32)
    (local $line_start i32)
    (local $cur i32)
    (local $end i32)
    (local $tail_len i32)
    (local $ok i32)
    (local $canaries i32)
    (local $start_ns i64)
    (local $end_ns i64)
    (local $elapsed_ms i32)
    (local $p i32)

    ;; 1. Record start timestamp (CLOCK_MONOTONIC = 1, precision = 0)
    (drop (call $wasi_clock_time_get (i32.const 1) (i64.const 0) (i32.const 0x00000180)))

    ;; 2. Initialize kernel arenas, tables, canaries, and NDJSON streaming state
    (call $kernel_init)
    (call $ndj_stream_init)

    ;; 3. Stream stdin (fd=0) in 256 KiB chunks into 0x42000000..0x43FFFFF0 (32 MiB cap)
    (local.set $valid_len (i32.const 0))
    (block $read_done
      (loop $read_loop
        ;; Available space in 32 MiB line buffer (0x01FFFFF0 bytes)
        (local.set $avail (i32.sub (i32.const 0x01FFFFF0) (local.get $valid_len)))
        (if (i32.eqz (local.get $avail))
          (then
            ;; Single NDJSON line exceeded 32 MiB buffer capacity
            (call $set_error (i32.const 1) (local.get $valid_len) (i32.const 0x01FFFFF0))
            (call $wasi_fail (i32.const 1))
            (return)
          )
        )
        ;; Read up to min(avail, 262144) bytes
        (local.set $chunk (i32.const 262144))
        (if (i32.lt_u (local.get $avail) (local.get $chunk))
          (then (local.set $chunk (local.get $avail)))
        )

        ;; Set up iov at 0x00000100: { buf_ptr = 0x42000000 + valid_len, buf_len = chunk }
        (i32.store (i32.const 0x00000100) (i32.add (i32.const 0x42000000) (local.get $valid_len)))
        (i32.store (i32.const 0x00000104) (local.get $chunk))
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
            (call $set_error (i32.const 98) (local.get $errno) (local.get $valid_len))
            (call $wasi_fail (i32.const 98))
            (return)
          )
        )

        (local.set $nread (i32.load (i32.const 0x00000108)))
        (br_if $read_done (i32.eqz (local.get $nread)))

        ;; Scan newly read bytes [0x42000000 + valid_len .. 0x42000000 + valid_len + nread) for '\n'
        (local.set $line_start (i32.const 0x42000000))
        (local.set $cur (i32.add (i32.const 0x42000000) (local.get $valid_len)))
        (local.set $end (i32.add (local.get $cur) (local.get $nread)))

        (block $scan_done
          (loop $scan_loop
            (br_if $scan_done (i32.ge_u (local.get $cur) (local.get $end)))
            (if (i32.eq (i32.load8_u (local.get $cur)) (i32.const 10)) ;; '\n'
              (then
                (local.set $ok
                  (call $ndj_process_line
                    (local.get $line_start)
                    (i32.sub (local.get $cur) (local.get $line_start))
                  )
                )
                (if (i32.eqz (local.get $ok))
                  (then
                    (if (i32.eqz (call $check_canaries))
                      (then (call $wasi_fail (i32.const 99)))
                      (else (call $wasi_fail (call $get_error)))
                    )
                    (return)
                  )
                )
                (local.set $cur (i32.add (local.get $cur) (i32.const 1)))
                (local.set $line_start (local.get $cur))
                (br $scan_loop)
              )
            )
            (local.set $cur (i32.add (local.get $cur) (i32.const 1)))
            (br $scan_loop)
          )
        )

        ;; Shift any remaining partial line to 0x42000000
        (local.set $tail_len (i32.sub (local.get $end) (local.get $line_start)))
        (if (i32.and (i32.gt_u (local.get $tail_len) (i32.const 0))
                     (i32.ne (local.get $line_start) (i32.const 0x42000000)))
          (then
            (memory.copy (i32.const 0x42000000) (local.get $line_start) (local.get $tail_len))
          )
        )
        (local.set $valid_len (local.get $tail_len))
        (br $read_loop)
      )
    )

    ;; 4. On EOF, process final partial line if non-empty
    (if (i32.gt_u (local.get $valid_len) (i32.const 0))
      (then
        (local.set $ok (call $ndj_process_line (i32.const 0x42000000) (local.get $valid_len)))
        (if (i32.eqz (local.get $ok))
          (then
            (if (i32.eqz (call $check_canaries))
              (then (call $wasi_fail (i32.const 99)))
              (else (call $wasi_fail (call $get_error)))
            )
            (return)
          )
        )
      )
    )

    ;; 5. Record end timestamp and compute elapsed_ms = (end_ns - start_ns) / 1_000_000
    (drop (call $wasi_clock_time_get (i32.const 1) (i64.const 0) (i32.const 0x00000188)))
    (local.set $start_ns (i64.load (i32.const 0x00000180)))
    (local.set $end_ns (i64.load (i32.const 0x00000188)))
    (if (i64.ge_u (local.get $end_ns) (local.get $start_ns))
      (then
        (local.set $elapsed_ms
          (i32.wrap_i64 (i64.div_u (i64.sub (local.get $end_ns) (local.get $start_ns)) (i64.const 1000000)))
        )
      )
      (else
        (local.set $elapsed_ms (i32.const 0))
      )
    )

    ;; 6. Verify canaries and report result
    (local.set $canaries (call $check_canaries))
    (if (i32.eq (local.get $canaries) (i32.const 1))
      (then
        ;; Format "OK <decls> (<ms> ms)\n" at 0x00000120 and write to stdout (fd=1)
        (i32.store8 (i32.const 0x00000120) (i32.const 79))  ;; 'O'
        (i32.store8 (i32.const 0x00000121) (i32.const 75))  ;; 'K'
        (i32.store8 (i32.const 0x00000122) (i32.const 32))  ;; ' '
        (local.set $p (i32.const 0x00000123))
        (local.set $p (i32.add (local.get $p) (call $wasi_fmt_u32 (call $get_ndjson_decls_checked) (local.get $p))))
        (i32.store8 (local.get $p) (i32.const 32))          ;; ' '
        (i32.store8 (i32.add (local.get $p) (i32.const 1)) (i32.const 40)) ;; '('
        (local.set $p (i32.add (local.get $p) (i32.const 2)))
        (local.set $p (i32.add (local.get $p) (call $wasi_fmt_u32 (local.get $elapsed_ms) (local.get $p))))
        (i32.store8 (local.get $p) (i32.const 32))          ;; ' '
        (i32.store8 (i32.add (local.get $p) (i32.const 1)) (i32.const 109)) ;; 'm'
        (i32.store8 (i32.add (local.get $p) (i32.const 2)) (i32.const 115)) ;; 's'
        (i32.store8 (i32.add (local.get $p) (i32.const 3)) (i32.const 41))  ;; ')'
        (i32.store8 (i32.add (local.get $p) (i32.const 4)) (i32.const 10))  ;; '\n'
        (local.set $p (i32.add (local.get $p) (i32.const 5)))
        (call $wasi_write_all (i32.const 1) (i32.const 0x00000120) (i32.sub (local.get $p) (i32.const 0x00000120)))
        (call $wasi_proc_exit (i32.const 0))
      )
      (else
        (call $wasi_fail (i32.const 99))
      )
    )
  )
