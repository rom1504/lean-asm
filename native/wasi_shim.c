#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "wasm-rt.h"
#include "wasm-rt-impl.h"
#include "lean_kernel_wasi.h"

/* WASI Preview 1 errno subset */
#define WASI_ESUCCESS 0u
#define WASI_EBADF    8u
#define WASI_EFAULT   21u
#define WASI_EINVAL   28u
#define WASI_EIO      29u
#define WASI_EPIPE    32u

#define LINE_BUF_BASE 0x42000000u
#define LINE_BUF_CAP  0x01FFFFF0u
#define BATCH_LIMIT   (256u * 1024u)
#define MAX_JOBS      16
#define WORKER_CHUNK  4u

typedef struct {
  size_t next_idx;
  u32 err_code;
} ParShared;

struct w2c_wasi__snapshot__preview1 {
  wasm_rt_memory_t* mem;
};

static u32 posix_errno_to_wasi(int err) {
  switch (err) {
    case 0:      return WASI_ESUCCESS;
    case EBADF:  return WASI_EBADF;
    case EFAULT: return WASI_EFAULT;
    case EINVAL: return WASI_EINVAL;
    case EPIPE:  return WASI_EPIPE;
    default:     return WASI_EIO;
  }
}

static inline int mem_range_ok(const wasm_rt_memory_t* mem, u64 ptr, u64 len) {
  return mem != NULL && ptr <= mem->size && len <= mem->size - ptr;
}

static inline u32 read_u32_le(const uint8_t* p) {
  u32 v;
  memcpy(&v, p, sizeof(v));
  return v;
}

static inline void write_u32_le(uint8_t* p, u32 v) {
  memcpy(p, &v, sizeof(v));
}

static inline void write_u64_le(uint8_t* p, u64 v) {
  memcpy(p, &v, sizeof(v));
}

u32 w2c_wasi__snapshot__preview1_fd_read(
    struct w2c_wasi__snapshot__preview1* ctx,
    u32 fd,
    u32 iovs_ptr,
    u32 iovs_len,
    u32 nread_ptr) {
  wasm_rt_memory_t* mem = ctx ? ctx->mem : NULL;
  if (!mem_range_ok(mem, (u64)iovs_ptr, (u64)iovs_len * 8u) ||
      !mem_range_ok(mem, (u64)nread_ptr, 4u)) {
    return WASI_EFAULT;
  }

  u32 total = 0;
  for (u32 i = 0; i < iovs_len; ++i) {
    const uint8_t* iov = mem->data + (u64)iovs_ptr + (u64)i * 8u;
    u32 buf_ptr = read_u32_le(iov);
    u32 buf_len = read_u32_le(iov + 4);
    if (!mem_range_ok(mem, (u64)buf_ptr, (u64)buf_len)) {
      return WASI_EFAULT;
    }
    if (buf_len == 0) {
      continue;
    }
    ssize_t r;
    do {
      r = read((int)fd, mem->data + buf_ptr, (size_t)buf_len);
    } while (r < 0 && errno == EINTR);
    if (r < 0) {
      return posix_errno_to_wasi(errno);
    }
    total += (u32)r;
    if ((size_t)r < (size_t)buf_len) {
      break;
    }
  }

  write_u32_le(mem->data + nread_ptr, total);
  return WASI_ESUCCESS;
}

u32 w2c_wasi__snapshot__preview1_fd_write(
    struct w2c_wasi__snapshot__preview1* ctx,
    u32 fd,
    u32 iovs_ptr,
    u32 iovs_len,
    u32 nwritten_ptr) {
  wasm_rt_memory_t* mem = ctx ? ctx->mem : NULL;
  if (!mem_range_ok(mem, (u64)iovs_ptr, (u64)iovs_len * 8u) ||
      !mem_range_ok(mem, (u64)nwritten_ptr, 4u)) {
    return WASI_EFAULT;
  }

  u32 total = 0;
  for (u32 i = 0; i < iovs_len; ++i) {
    const uint8_t* iov = mem->data + (u64)iovs_ptr + (u64)i * 8u;
    u32 buf_ptr = read_u32_le(iov);
    u32 buf_len = read_u32_le(iov + 4);
    if (!mem_range_ok(mem, (u64)buf_ptr, (u64)buf_len)) {
      return WASI_EFAULT;
    }
    if (buf_len == 0) {
      continue;
    }
    ssize_t w;
    do {
      w = write((int)fd, mem->data + buf_ptr, (size_t)buf_len);
    } while (w < 0 && errno == EINTR);
    if (w < 0) {
      return posix_errno_to_wasi(errno);
    }
    total += (u32)w;
    if ((size_t)w < (size_t)buf_len) {
      break;
    }
  }

  write_u32_le(mem->data + nwritten_ptr, total);
  return WASI_ESUCCESS;
}

u32 w2c_wasi__snapshot__preview1_clock_time_get(
    struct w2c_wasi__snapshot__preview1* ctx,
    u32 clock_id,
    u64 precision,
    u32 time_ptr) {
  (void)precision;
  wasm_rt_memory_t* mem = ctx ? ctx->mem : NULL;
  if (!mem_range_ok(mem, (u64)time_ptr, 8u)) {
    return WASI_EFAULT;
  }

  clockid_t cid;
  if (clock_id == 0u) {
    cid = CLOCK_REALTIME;
  } else if (clock_id == 1u) {
    cid = CLOCK_MONOTONIC;
  } else {
    return WASI_EINVAL;
  }

  struct timespec ts;
  if (clock_gettime(cid, &ts) != 0) {
    return posix_errno_to_wasi(errno);
  }

  u64 ns = (u64)ts.tv_sec * 1000000000ULL + (u64)ts.tv_nsec;
  write_u64_le(mem->data + time_ptr, ns);
  return WASI_ESUCCESS;
}

void w2c_wasi__snapshot__preview1_proc_exit(
    struct w2c_wasi__snapshot__preview1* ctx,
    u32 rval) {
  (void)ctx;
  exit((int)rval);
}

/* ========================================================================= */
/* Parallel Theorem Verification Driver (-j N, N > 1)                        */
/* ========================================================================= */

typedef struct {
  u32 decl_id;
  u32 val_ie;
} DeferredThm;

typedef struct {
  DeferredThm* items;
  size_t len;
  size_t cap;
} ThmVec;

static int thm_vec_push(ThmVec* v, u32 decl_id, u32 val_ie) {
  if (v->len == v->cap) {
    size_t ncap = v->cap ? (v->cap * 2u) : 4096u;
    DeferredThm* nitems = (DeferredThm*)realloc(v->items, ncap * sizeof(DeferredThm));
    if (!nitems) {
      return 0;
    }
    v->items = nitems;
    v->cap = ncap;
  }
  v->items[v->len].decl_id = decl_id;
  v->items[v->len].val_ie = val_ie;
  v->len++;
  return 1;
}

static inline int is_json_ws(uint8_t c) {
  return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static inline size_t skip_ws(const uint8_t* s, size_t len, size_t pos) {
  while (pos < len && is_json_ws(s[pos])) {
    pos++;
  }
  return pos;
}

static size_t skip_json_string(const uint8_t* s, size_t len, size_t pos) {
  /* s[pos] must be '"' */
  pos++;
  while (pos < len) {
    uint8_t c = s[pos++];
    if (c == '"') {
      return pos;
    }
    if (c == '\\') {
      if (pos >= len) {
        return len + 1;
      }
      pos++;
    }
  }
  return len + 1;
}

/*
 * Check whether [line, line + len) is a single top-level JSON object of shape
 *   {"thm": { ..., "value": <u32>, ... }}
 * If so, writes the byte offset of `"thm"` into *thm_key_off and the parsed
 * u32 value index into *val_ie, returning 1. Otherwise returns 0 (caller falls
 * back to passing the original line untouched to ndj_process_line).
 */
static int try_extract_thm(
    const uint8_t* line,
    size_t len,
    size_t* thm_key_off,
    u32* val_ie) {
  size_t p = skip_ws(line, len, 0);
  if (p >= len || line[p] != '{') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p + 5u > len || memcmp(line + p, "\"thm\"", 5) != 0) {
    return 0;
  }
  size_t key_off = p;
  p = skip_ws(line, len, p + 5);
  if (p >= len || line[p] != ':') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p >= len || line[p] != '{') {
    return 0;
  }
  p++; /* enter inner thm object at depth 1 */

  int depth = 1;
  int found_value = 0;
  u32 parsed_val = 0;
  int expect_key = 1;

  while (p < len && depth > 0) {
    p = skip_ws(line, len, p);
    if (p >= len) {
      return 0;
    }
    uint8_t c = line[p];
    if (c == '"') {
      size_t str_start = p;
      size_t str_end = skip_json_string(line, len, p);
      if (str_end > len) {
        return 0;
      }
      p = str_end;
      if (depth == 1 && expect_key) {
        int is_val_key = ((str_end - str_start) == 7u &&
                          memcmp(line + str_start, "\"value\"", 7) == 0);
        p = skip_ws(line, len, p);
        if (p >= len || line[p] != ':') {
          return 0;
        }
        p = skip_ws(line, len, p + 1);
        expect_key = 0;
        if (is_val_key) {
          if (found_value || p >= len || line[p] < '0' || line[p] > '9') {
            return 0;
          }
          uint64_t acc = 0;
          while (p < len && line[p] >= '0' && line[p] <= '9') {
            acc = acc * 10u + (uint64_t)(line[p] - '0');
            if (acc > 0xFFFFFFFFULL) {
              return 0;
            }
            p++;
          }
          if (p < len && !is_json_ws(line[p]) && line[p] != ',' && line[p] != '}') {
            return 0;
          }
          parsed_val = (u32)acc;
          found_value = 1;
        }
      }
      continue;
    }
    if (c == '{' || c == '[') {
      depth++;
      p++;
      continue;
    }
    if (c == '}' || c == ']') {
      depth--;
      p++;
      continue;
    }
    if (c == ',' && depth == 1) {
      expect_key = 1;
      p++;
      continue;
    }
    p++;
  }

  if (depth != 0 || !found_value) {
    return 0;
  }

  /* Must immediately close outer '{' with no extra keys or trailing objects */
  p = skip_ws(line, len, p);
  if (p >= len || line[p] != '}') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p != len) {
    return 0;
  }

  *thm_key_off = key_off;
  *val_ie = parsed_val;
  return 1;
}

typedef struct {
  w2c_lean__kernel__wasi* inst;
  wasm_rt_memory_t* mem;
  ThmVec thms;
  u32 batch_len;
  u32 err_code;
} ParPass1;

static int par_flush_batch(ParPass1* st) {
  if (st->batch_len == 0u) {
    return 1;
  }
  u32 ok = w2c_lean__kernel__wasi_ndj_process_line(st->inst, LINE_BUF_BASE, st->batch_len);
  st->batch_len = 0u;
  if (!ok) {
    st->err_code = w2c_lean__kernel__wasi_check_canaries(st->inst)
                       ? w2c_lean__kernel__wasi_get_error(st->inst)
                       : 99u;
    if (st->err_code == 0u) {
      st->err_code = 1u;
    }
    return 0;
  }
  return 1;
}

static int par_process_one_line(ParPass1* st, const uint8_t* line, size_t len) {
  /* Fast reject for non-thm lines: >99% of lines do not start with '{' + '"thm"' */
  size_t thm_off = 0;
  u32 val_ie = 0;
  int is_thm = 0;

  if (len >= 10u) {
    if (line[0] == '{' && line[1] == '"' && line[2] == 't' && line[3] == 'h') {
      is_thm = try_extract_thm(line, len, &thm_off, &val_ie);
    } else if (is_json_ws(line[0]) || (line[0] == '{' && is_json_ws(line[1]))) {
      is_thm = try_extract_thm(line, len, &thm_off, &val_ie);
    }
  }

  if (is_thm && (len + 2u) <= LINE_BUF_CAP) {
    if (!par_flush_batch(st)) {
      return 0;
    }
    uint8_t* dst = st->mem->data + LINE_BUF_BASE;
    if (thm_off > 0u) {
      memcpy(dst, line, thm_off);
    }
    memcpy(dst + thm_off, "\"axiom\"", 7u);
    size_t tail_off = thm_off + 5u;
    memcpy(dst + thm_off + 7u, line + tail_off, len - tail_off);

    u32 decl_before = w2c_lean__kernel__wasi_par_get_decl_cnt(st->inst);
    u32 ok = w2c_lean__kernel__wasi_ndj_process_line(st->inst, LINE_BUF_BASE, (u32)(len + 2u));
    if (!ok) {
      st->err_code = w2c_lean__kernel__wasi_check_canaries(st->inst)
                         ? w2c_lean__kernel__wasi_get_error(st->inst)
                         : 99u;
      if (st->err_code == 0u) {
        st->err_code = 1u;
      }
      return 0;
    }
    u32 decl_after = w2c_lean__kernel__wasi_par_get_decl_cnt(st->inst);
    if (decl_after == decl_before + 1u) {
      if (!thm_vec_push(&st->thms, decl_before, val_ie)) {
        st->err_code = 1u;
        return 0;
      }
    }
    return 1;
  }

  /* Non-thm line (or unusual thm fallback): batch into LINE_BUF_BASE */
  if (len + 1u > LINE_BUF_CAP) {
    st->err_code = 1u;
    return 0;
  }
  if (st->batch_len > 0u &&
      (st->batch_len + (u32)len + 1u > BATCH_LIMIT ||
       st->batch_len + (u32)len + 1u > LINE_BUF_CAP)) {
    if (!par_flush_batch(st)) {
      return 0;
    }
  }
  uint8_t* dst = st->mem->data + LINE_BUF_BASE + st->batch_len;
  if (len > 0u) {
    memcpy(dst, line, len);
  }
  dst[len] = '\n';
  st->batch_len += (u32)len + 1u;
  if (st->batch_len >= BATCH_LIMIT) {
    return par_flush_batch(st);
  }
  return 1;
}

static int par_pass1_buffer(ParPass1* st, const uint8_t* data, size_t size) {
  size_t pos = 0;
  while (pos < size) {
    const uint8_t* nl = (const uint8_t*)memchr(data + pos, '\n', size - pos);
    size_t line_len = nl ? (size_t)(nl - (data + pos)) : (size - pos);
    if (!par_process_one_line(st, data + pos, line_len)) {
      return 0;
    }
    pos += line_len + (nl ? 1u : 0u);
  }
  return par_flush_batch(st);
}

static int par_pass1_stream(ParPass1* st) {
  size_t cap = 512u * 1024u;
  uint8_t* buf = (uint8_t*)malloc(cap);
  if (!buf) {
    st->err_code = 1u;
    return 0;
  }
  size_t valid = 0;
  for (;;) {
    if (valid == cap) {
      if (cap >= LINE_BUF_CAP) {
        free(buf);
        st->err_code = 1u;
        return 0;
      }
      size_t ncap = cap * 2u;
      if (ncap > LINE_BUF_CAP) {
        ncap = LINE_BUF_CAP;
      }
      uint8_t* nbuf = (uint8_t*)realloc(buf, ncap);
      if (!nbuf) {
        free(buf);
        st->err_code = 1u;
        return 0;
      }
      buf = nbuf;
      cap = ncap;
    }
    size_t want = cap - valid;
    if (want > 262144u) {
      want = 262144u;
    }
    ssize_t r;
    do {
      r = read(STDIN_FILENO, buf + valid, want);
    } while (r < 0 && errno == EINTR);
    if (r < 0) {
      free(buf);
      st->err_code = 98u;
      return 0;
    }
    if (r == 0) {
      break;
    }
    size_t end = valid + (size_t)r;
    size_t line_start = 0;
    size_t scan = valid;
    while (scan < end) {
      const uint8_t* nl = (const uint8_t*)memchr(buf + scan, '\n', end - scan);
      if (!nl) {
        break;
      }
      size_t nl_pos = (size_t)(nl - buf);
      if (!par_process_one_line(st, buf + line_start, nl_pos - line_start)) {
        free(buf);
        return 0;
      }
      line_start = nl_pos + 1u;
      scan = line_start;
    }
    size_t tail = end - line_start;
    if (tail > 0u && line_start > 0u) {
      memmove(buf, buf + line_start, tail);
    }
    valid = tail;
  }

  if (valid > 0u) {
    if (!par_process_one_line(st, buf, valid)) {
      free(buf);
      return 0;
    }
  }
  free(buf);
  return par_flush_batch(st);
}

static u32 run_worker(
    w2c_lean__kernel__wasi* inst,
    const DeferredThm* thms,
    size_t n_thms,
    ParShared* shared,
    int rank,
    int n_workers) {
  if (shared) {
    for (;;) {
      if (__atomic_load_n(&shared->err_code, __ATOMIC_ACQUIRE) != 0u) {
        return 0u;
      }
      size_t base = __atomic_fetch_add(&shared->next_idx, WORKER_CHUNK, __ATOMIC_RELAXED);
      if (base >= n_thms) {
        break;
      }
      size_t end = base + WORKER_CHUNK;
      if (end > n_thms) {
        end = n_thms;
      }
      for (size_t i = base; i < end; ++i) {
        if (!w2c_lean__kernel__wasi_par_verify_thm(inst, thms[i].decl_id, thms[i].val_ie)) {
          u32 err = w2c_lean__kernel__wasi_check_canaries(inst)
                        ? w2c_lean__kernel__wasi_get_error(inst)
                        : 99u;
          u32 code = err ? err : 1u;
          u32 expected = 0u;
          __atomic_compare_exchange_n(
              &shared->err_code, &expected, code, 0, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
          return code;
        }
      }
    }
  } else {
    const size_t stride = (size_t)n_workers * WORKER_CHUNK;
    for (size_t base = (size_t)rank * WORKER_CHUNK; base < n_thms; base += stride) {
      size_t end = base + WORKER_CHUNK;
      if (end > n_thms) {
        end = n_thms;
      }
      for (size_t i = base; i < end; ++i) {
        if (!w2c_lean__kernel__wasi_par_verify_thm(inst, thms[i].decl_id, thms[i].val_ie)) {
          u32 err = w2c_lean__kernel__wasi_check_canaries(inst)
                        ? w2c_lean__kernel__wasi_get_error(inst)
                        : 99u;
          return err ? err : 1u;
        }
      }
    }
  }
  if (!w2c_lean__kernel__wasi_check_canaries(inst)) {
    if (shared) {
      u32 expected = 0u;
      __atomic_compare_exchange_n(
          &shared->err_code, &expected, 99u, 0, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
    }
    return 99u;
  }
  return 0u;
}

static uint64_t monotonic_ns(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
    return 0;
  }
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int run_parallel(w2c_lean__kernel__wasi* inst, wasm_rt_memory_t* mem, int jobs) {
  uint64_t start_ns = monotonic_ns();

  w2c_lean__kernel__wasi_kernel_init(inst);
  w2c_lean__kernel__wasi_ndj_stream_init(inst);

  ParPass1 st;
  memset(&st, 0, sizeof(st));
  st.inst = inst;
  st.mem = mem;

  /* Pass 1: zero-copy mmap if stdin is a regular file, else streaming read */
  int ok = 0;
  struct stat sb;
  if (fstat(STDIN_FILENO, &sb) == 0 && S_ISREG(sb.st_mode) && sb.st_size > 0) {
    size_t fsize = (size_t)sb.st_size;
    void* mapped = mmap(NULL, fsize, PROT_READ, MAP_PRIVATE, STDIN_FILENO, 0);
    if (mapped != MAP_FAILED) {
      ok = par_pass1_buffer(&st, (const uint8_t*)mapped, fsize);
      munmap(mapped, fsize);
    } else {
      ok = par_pass1_stream(&st);
    }
  } else {
    ok = par_pass1_stream(&st);
  }

  if (!ok) {
    fprintf(stderr, "ERR %u\n", st.err_code ? st.err_code : 1u);
    free(st.thms.items);
    return 1;
  }

  /* Pass 2: verify all deferred theorem proofs in parallel across fork() COW workers */
  u32 err_code = 0u;
  size_t n_thms = st.thms.len;
  if (n_thms > 0u) {
    int n_workers = jobs;
    if ((size_t)n_workers > n_thms) {
      n_workers = (int)n_thms;
    }

    ParShared* shared = NULL;
    void* sh_mem = mmap(
        NULL, sizeof(ParShared), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (sh_mem != MAP_FAILED) {
      shared = (ParShared*)sh_mem;
      shared->next_idx = 0u;
      shared->err_code = 0u;
    }

    pid_t pids[MAX_JOBS];
    int spawned = 0;
    fflush(NULL);

    int first_unspawned = n_workers;
    for (int r = 1; r < n_workers; ++r) {
      pid_t pid = fork();
      if (pid < 0) {
        first_unspawned = r;
        break;
      }
      if (pid == 0) {
        u32 rc = run_worker(inst, st.thms.items, n_thms, shared, r, n_workers);
        _exit((int)(rc & 0xFFu));
      }
      pids[spawned++] = pid;
    }

    /* Parent executes rank 0 (and any unspawned ranks if fork() failed) */
    u32 parent_rc = run_worker(inst, st.thms.items, n_thms, shared, 0, n_workers);
    if (parent_rc != 0u) {
      err_code = parent_rc;
    }
    if (!shared) {
      for (int r = first_unspawned; r < n_workers && err_code == 0u; ++r) {
        u32 rc = run_worker(inst, st.thms.items, n_thms, NULL, r, n_workers);
        if (rc != 0u) {
          err_code = rc;
        }
      }
    }

    for (int i = 0; i < spawned; ++i) {
      int status = 0;
      while (waitpid(pids[i], &status, 0) < 0 && errno == EINTR) {
      }
      if (WIFEXITED(status)) {
        int code = WEXITSTATUS(status);
        if (code != 0 && err_code == 0u) {
          err_code = (u32)code;
        }
      } else if (err_code == 0u) {
        err_code = 99u;
      }
    }

    if (shared) {
      u32 sh_err = __atomic_load_n(&shared->err_code, __ATOMIC_ACQUIRE);
      if (sh_err != 0u && err_code == 0u) {
        err_code = sh_err;
      }
      munmap(shared, sizeof(ParShared));
    }
  } else {
    if (!w2c_lean__kernel__wasi_check_canaries(inst)) {
      err_code = 99u;
    }
  }

  free(st.thms.items);

  if (err_code != 0u) {
    fprintf(stderr, "ERR %u\n", err_code);
    return 1;
  }

  uint64_t end_ns = monotonic_ns();
  u32 elapsed_ms = (end_ns >= start_ns) ? (u32)((end_ns - start_ns) / 1000000ULL) : 0u;
  u32 decls = w2c_lean__kernel__wasi_get_ndjson_decls_checked(inst);
  printf("OK %u (%u ms)\n", decls, elapsed_ms);
  return 0;
}

static int parse_jobs(int argc, char** argv) {
  int jobs = 1;
  for (int i = 1; i < argc; ++i) {
    const char* arg = argv[i];
    if (strcmp(arg, "-j") == 0) {
      if (i + 1 >= argc) {
        fprintf(stderr, "Usage: %s [-j N] (1 <= N <= %d)\n", argv[0], MAX_JOBS);
        return -1;
      }
      arg = argv[++i];
    } else if (strncmp(arg, "-j", 2) == 0 && arg[2] != '\0') {
      arg = arg + 2;
    } else {
      fprintf(stderr, "Usage: %s [-j N] (1 <= N <= %d)\n", argv[0], MAX_JOBS);
      return -1;
    }
    char* endp = NULL;
    long v = strtol(arg, &endp, 10);
    if (!endp || *endp != '\0' || v < 1 || v > MAX_JOBS) {
      fprintf(stderr, "Invalid -j value: %s (expected 1..%d)\n", arg, MAX_JOBS);
      return -1;
    }
    jobs = (int)v;
  }
  return jobs;
}

int main(int argc, char** argv) {
  int jobs = parse_jobs(argc, argv);
  if (jobs < 0) {
    return 2;
  }

  wasm_rt_init();

  struct w2c_wasi__snapshot__preview1 wasi;
  wasi.mem = NULL;

  w2c_lean__kernel__wasi inst;
  wasm2c_lean__kernel__wasi_instantiate(&inst, &wasi);
  wasi.mem = w2c_lean__kernel__wasi_memory(&inst);

  int rc = 0;
  if (jobs == 1) {
    w2c_lean__kernel__wasi_0x5Fstart(&inst);
  } else {
    rc = run_parallel(&inst, wasi.mem, jobs);
  }

  wasm2c_lean__kernel__wasi_free(&inst);
  wasm_rt_free();
  return rc;
}
