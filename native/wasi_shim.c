#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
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
#define MAX_LPARAMS   256u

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
/* Parallel Declaration Verification Driver (-j N, N > 1)                    */
/* Defers Def, Thm, and Opaque type/value checking to fork() COW workers     */
/* ========================================================================= */

typedef struct {
  u32* items;
  size_t len;
  size_t cap;
} DeclVec;

static int decl_vec_push(DeclVec* v, u32 decl_id) {
  if (v->len == v->cap) {
    size_t ncap = v->cap ? (v->cap * 2u) : 8192u;
    u32* nitems = (u32*)realloc(v->items, ncap * sizeof(u32));
    if (!nitems) {
      return 0;
    }
    v->items = nitems;
    v->cap = ncap;
  }
  v->items[v->len++] = decl_id;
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
  pos++; /* skip opening '"' */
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

static int parse_u32(const uint8_t* s, size_t len, size_t* pos_io, u32* out) {
  size_t p = skip_ws(s, len, *pos_io);
  if (p >= len || s[p] < '0' || s[p] > '9') {
    return 0;
  }
  uint64_t acc = 0;
  while (p < len && s[p] >= '0' && s[p] <= '9') {
    acc = acc * 10u + (uint64_t)(s[p] - '0');
    if (acc > 0xFFFFFFFFULL) {
      return 0;
    }
    p++;
  }
  *pos_io = p;
  *out = (u32)acc;
  return 1;
}

static size_t skip_json_value(const uint8_t* s, size_t len, size_t pos) {
  pos = skip_ws(s, len, pos);
  if (pos >= len) {
    return len + 1;
  }
  uint8_t c = s[pos];
  if (c == '"') {
    return skip_json_string(s, len, pos);
  }
  if (c == '{' || c == '[') {
    int depth = 1;
    pos++;
    while (pos < len && depth > 0) {
      uint8_t ch = s[pos];
      if (ch == '"') {
        pos = skip_json_string(s, len, pos);
        if (pos > len) {
          return len + 1;
        }
        continue;
      }
      if (ch == '{' || ch == '[') {
        depth++;
      } else if (ch == '}' || ch == ']') {
        depth--;
      }
      pos++;
    }
    return (depth == 0) ? pos : (len + 1);
  }
  /* number, true, false, null */
  while (pos < len) {
    uint8_t ch = s[pos];
    if (is_json_ws(ch) || ch == ',' || ch == '}' || ch == ']') {
      break;
    }
    pos++;
  }
  return pos;
}

static int parse_hints_json(const uint8_t* s, size_t len, size_t* pos_io, u32* out_hints) {
  size_t p = skip_ws(s, len, *pos_io);
  if (p >= len) {
    return 0;
  }
  if (s[p] == '"') {
    size_t end = skip_json_string(s, len, p);
    if (end > len) {
      return 0;
    }
    size_t slen = end - p;
    if (slen == 8u && memcmp(s + p, "\"opaque\"", 8) == 0) {
      *out_hints = 0u;
      *pos_io = end;
      return 1;
    }
    if (slen == 8u && memcmp(s + p, "\"abbrev\"", 8) == 0) {
      *out_hints = 0xFFFFFFFFu;
      *pos_io = end;
      return 1;
    }
    return 0;
  }
  if (s[p] == '{') {
    p = skip_ws(s, len, p + 1);
    u32 h = 1u;
    if (p < len && s[p] != '}') {
      for (;;) {
        p = skip_ws(s, len, p);
        if (p >= len || s[p] != '"') {
          return 0;
        }
        size_t ks = p;
        size_t ke = skip_json_string(s, len, p);
        if (ke > len) {
          return 0;
        }
        p = skip_ws(s, len, ke);
        if (p >= len || s[p] != ':') {
          return 0;
        }
        p = skip_ws(s, len, p + 1);
        if ((ke - ks) == 9u && memcmp(s + ks, "\"regular\"", 9) == 0) {
          if (!parse_u32(s, len, &p, &h)) {
            return 0;
          }
          if (h == 0u) {
            h = 1u;
          } else if (h == 0xFFFFFFFFu) {
            h = 0xFFFFFFFEu;
          }
        } else {
          p = skip_json_value(s, len, p);
          if (p > len) {
            return 0;
          }
        }
        p = skip_ws(s, len, p);
        if (p >= len) {
          return 0;
        }
        if (s[p] == ',') {
          p++;
          continue;
        }
        if (s[p] == '}') {
          break;
        }
        return 0;
      }
    }
    if (p >= len || s[p] != '}') {
      return 0;
    }
    *out_hints = h;
    *pos_io = p + 1;
    return 1;
  }
  if (s[p] >= '0' && s[p] <= '9') {
    return parse_u32(s, len, pos_io, out_hints);
  }
  return 0;
}

typedef struct {
  u32 kind; /* 2=Def, 3=Thm, 4=Opaque */
  u32 name_in;
  u32 type_ie;
  u32 val_ie;
  u32 hints;
  u32 lp_len;
  u32 lparams[MAX_LPARAMS];
} ParsedSimpleDecl;

/*
 * Fast-path parser for top-level single-object lines of shape:
 *   {"def": {...}} | {"thm": {...}} | {"opaque": {...}}
 * Returns 1 on clean match, 0 to fall back to ndj_process_line untouched.
 */
static int try_extract_simple_decl(
    const uint8_t* line,
    size_t len,
    ParsedSimpleDecl* out) {
  size_t p = skip_ws(line, len, 0);
  if (p >= len || line[p] != '{') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p >= len || line[p] != '"') {
    return 0;
  }
  u32 kind = 0u;
  if (p + 5u <= len && memcmp(line + p, "\"def\"", 5) == 0) {
    kind = 2u;
    p += 5u;
  } else if (p + 5u <= len && memcmp(line + p, "\"thm\"", 5) == 0) {
    kind = 3u;
    p += 5u;
  } else if (p + 8u <= len && memcmp(line + p, "\"opaque\"", 8) == 0) {
    kind = 4u;
    p += 8u;
  } else {
    return 0;
  }

  p = skip_ws(line, len, p);
  if (p >= len || line[p] != ':') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p >= len || line[p] != '{') {
    return 0; /* e.g. v3.0 array form -> fall back */
  }
  p = skip_ws(line, len, p + 1);

  int has_name = 0, has_type = 0, has_val = 0;
  out->kind = kind;
  out->name_in = 0u;
  out->type_ie = 0u;
  out->val_ie = 0u;
  out->hints = 0u;
  out->lp_len = 0u;

  if (p < len && line[p] != '}') {
    for (;;) {
      p = skip_ws(line, len, p);
      if (p >= len || line[p] != '"') {
        return 0;
      }
      size_t ks = p;
      size_t ke = skip_json_string(line, len, p);
      if (ke > len) {
        return 0;
      }
      size_t klen = ke - ks;
      p = skip_ws(line, len, ke);
      if (p >= len || line[p] != ':') {
        return 0;
      }
      p = skip_ws(line, len, p + 1);

      if (klen == 6u && memcmp(line + ks, "\"name\"", 6) == 0) {
        if (has_name || !parse_u32(line, len, &p, &out->name_in)) {
          return 0;
        }
        has_name = 1;
      } else if (klen == 6u && memcmp(line + ks, "\"type\"", 6) == 0) {
        if (has_type || !parse_u32(line, len, &p, &out->type_ie)) {
          return 0;
        }
        has_type = 1;
      } else if (klen == 7u && memcmp(line + ks, "\"value\"", 7) == 0) {
        if (has_val || !parse_u32(line, len, &p, &out->val_ie)) {
          return 0;
        }
        has_val = 1;
      } else if (klen == 13u && memcmp(line + ks, "\"levelParams\"", 13) == 0) {
        if (p >= len || line[p] != '[') {
          return 0;
        }
        p = skip_ws(line, len, p + 1);
        out->lp_len = 0u;
        if (p < len && line[p] != ']') {
          for (;;) {
            if (out->lp_len >= MAX_LPARAMS) {
              return 0;
            }
            if (!parse_u32(line, len, &p, &out->lparams[out->lp_len])) {
              return 0;
            }
            out->lp_len++;
            p = skip_ws(line, len, p);
            if (p >= len) {
              return 0;
            }
            if (line[p] == ',') {
              p++;
              continue;
            }
            if (line[p] == ']') {
              break;
            }
            return 0;
          }
        }
        if (p >= len || line[p] != ']') {
          return 0;
        }
        p++;
      } else if (klen == 7u && memcmp(line + ks, "\"hints\"", 7) == 0) {
        if (!parse_hints_json(line, len, &p, &out->hints)) {
          return 0;
        }
      } else {
        p = skip_json_value(line, len, p);
        if (p > len) {
          return 0;
        }
      }

      p = skip_ws(line, len, p);
      if (p >= len) {
        return 0;
      }
      if (line[p] == ',') {
        p++;
        continue;
      }
      if (line[p] == '}') {
        break;
      }
      return 0;
    }
  }

  if (p >= len || line[p] != '}' || !has_name || !has_type || !has_val) {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p >= len || line[p] != '}') {
    return 0;
  }
  p = skip_ws(line, len, p + 1);
  if (p != len) {
    return 0;
  }
  return 1;
}

static uint64_t monotonic_ns(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
    return 0;
  }
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct {
  w2c_lean__kernel__wasi* inst;
  wasm_rt_memory_t* mem;
  DeclVec deferred;
  u32 batch_len;
  u32 err_code;
  int prof;
  uint64_t ns_reg;
  uint64_t ns_batch;
  size_t cnt_def;
  size_t cnt_thm;
  size_t cnt_opaque;
} ParPass1;

static int par_flush_batch(ParPass1* st) {
  if (st->batch_len == 0u) {
    return 1;
  }
  uint64_t t0 = st->prof ? monotonic_ns() : 0u;
  u32 ok = w2c_lean__kernel__wasi_ndj_process_line(st->inst, LINE_BUF_BASE, st->batch_len);
  if (st->prof) {
    st->ns_batch += monotonic_ns() - t0;
  }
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
  /* Fast reject for non-decl lines: >95% of lines are {"in":...}, {"il":...}, {"ie":...} */
  int maybe_decl = 0;
  if (len >= 12u) {
    if (line[0] == '{' && line[1] == '"') {
      uint8_t c2 = line[2];
      if ((c2 == 't' && line[3] == 'h' && line[4] == 'm') ||
          (c2 == 'd' && line[3] == 'e' && line[4] == 'f') ||
          (c2 == 'o' && line[3] == 'p' && line[4] == 'a')) {
        maybe_decl = 1;
      }
    } else if (is_json_ws(line[0]) || (line[0] == '{' && is_json_ws(line[1]))) {
      maybe_decl = 1;
    }
  }

  ParsedSimpleDecl parsed;
  if (maybe_decl && try_extract_simple_decl(line, len, &parsed)) {
    if (!par_flush_batch(st)) {
      return 0;
    }
    if (parsed.lp_len > 0u) {
      uint8_t* dst = st->mem->data + LINE_BUF_BASE;
      for (u32 i = 0u; i < parsed.lp_len; ++i) {
        write_u32_le(dst + (size_t)i * 4u, parsed.lparams[i]);
      }
    }
    uint64_t t0 = st->prof ? monotonic_ns() : 0u;
    u32 decl_id = w2c_lean__kernel__wasi_par_register_decl(
        st->inst,
        parsed.kind,
        parsed.name_in,
        parsed.type_ie,
        parsed.val_ie,
        parsed.hints,
        LINE_BUF_BASE,
        parsed.lp_len);
    if (st->prof) {
      st->ns_reg += monotonic_ns() - t0;
      if (parsed.kind == 2u) st->cnt_def++;
      else if (parsed.kind == 3u) st->cnt_thm++;
      else st->cnt_opaque++;
    }
    if (!decl_id) {
      st->err_code = w2c_lean__kernel__wasi_check_canaries(st->inst)
                         ? w2c_lean__kernel__wasi_get_error(st->inst)
                         : 99u;
      if (st->err_code == 0u) {
        st->err_code = 1u;
      }
      return 0;
    }
    if (!decl_vec_push(&st->deferred, decl_id)) {
      st->err_code = 1u;
      return 0;
    }
    return 1;
  }

  /* Non-deferred line (in/il/ie/inductive/quot/axiom or fallback): batch into LINE_BUF_BASE */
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

static inline size_t claim_guided_chunk(
    ParShared* shared,
    size_t n_items,
    int n_workers,
    size_t* out_end) {
  for (;;) {
    size_t cur = __atomic_load_n(&shared->next_idx, __ATOMIC_RELAXED);
    if (cur >= n_items) {
      *out_end = cur;
      return cur;
    }
    size_t rem = n_items - cur;
    size_t chunk = rem / ((size_t)n_workers * 16u);
    if (chunk < 4u) {
      chunk = 4u;
    } else if (chunk > 64u) {
      chunk = 64u;
    }
    size_t end = cur + chunk;
    if (end > n_items) {
      end = n_items;
    }
    if (__atomic_compare_exchange_n(
            &shared->next_idx, &cur, end, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
      *out_end = end;
      return cur;
    }
  }
}

static u32 run_worker(
    w2c_lean__kernel__wasi* inst,
    const u32* decls,
    size_t n_decls,
    ParShared* shared,
    int rank,
    int n_workers,
    int prof) {
  uint64_t w_t0 = prof ? monotonic_ns() : 0u;
  struct timespec c0;
  struct rusage ru0;
  if (prof) {
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &c0);
    getrusage(RUSAGE_SELF, &ru0);
  }
  size_t done = 0;
  uint64_t max_decl_ns = 0;
  u32 max_decl_id = 0;

  if (shared) {
    for (;;) {
      if (__atomic_load_n(&shared->err_code, __ATOMIC_ACQUIRE) != 0u) {
        return 0u;
      }
      size_t end = 0;
      size_t base = claim_guided_chunk(shared, n_decls, n_workers, &end);
      if (base >= n_decls) {
        break;
      }
      for (size_t i = base; i < end; ++i) {
        uint64_t dt0 = prof ? monotonic_ns() : 0u;
        u32 ok = w2c_lean__kernel__wasi_par_verify_decl(inst, decls[i]);
        if (prof) {
          uint64_t dt = monotonic_ns() - dt0;
          if (dt > max_decl_ns) {
            max_decl_ns = dt;
            max_decl_id = decls[i];
          }
          done++;
        }
        if (!ok) {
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
    const size_t chunk = 32u;
    const size_t stride = (size_t)n_workers * chunk;
    for (size_t base = (size_t)rank * chunk; base < n_decls; base += stride) {
      size_t end = base + chunk;
      if (end > n_decls) {
        end = n_decls;
      }
      for (size_t i = base; i < end; ++i) {
        if (!w2c_lean__kernel__wasi_par_verify_decl(inst, decls[i])) {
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
  if (prof) {
    uint64_t w_wall = (monotonic_ns() - w_t0) / 1000000ULL;
    struct timespec c1;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &c1);
    uint64_t w_cpu = ((uint64_t)(c1.tv_sec - c0.tv_sec) * 1000000000ULL +
                      (uint64_t)(c1.tv_nsec - c0.tv_nsec)) / 1000000ULL;
    struct rusage ru1;
    getrusage(RUSAGE_SELF, &ru1);
    fprintf(stderr,
            "  worker[%d]: wall=%llums cpu=%llums decls=%zu max_decl=%llums(id=%u) minflt=%ld\n",
            rank, (unsigned long long)w_wall, (unsigned long long)w_cpu, done,
            (unsigned long long)(max_decl_ns / 1000000ULL), max_decl_id,
            ru1.ru_minflt - ru0.ru_minflt);
  }
  return 0u;
}

static int run_parallel(w2c_lean__kernel__wasi* inst, wasm_rt_memory_t* mem, int jobs) {
  uint64_t start_ns = monotonic_ns();
  const char* prof_env = getenv("LEAN_PAR_PROF");
  int prof = (prof_env != NULL && prof_env[0] != '\0' && prof_env[0] != '0');

  w2c_lean__kernel__wasi_kernel_init(inst);
  w2c_lean__kernel__wasi_ndj_stream_init(inst);

  ParPass1 st;
  memset(&st, 0, sizeof(st));
  st.inst = inst;
  st.mem = mem;
  st.prof = prof;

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
    free(st.deferred.items);
    return 1;
  }

  uint64_t p1_end_ns = monotonic_ns();

  /* Record Expr arena high-water mark so Phase 2 workers reclaim cleanly without thrashing caches */
  w2c_lean__kernel__wasi_par_set_phase2_base(inst);

  /* Pass 2: verify all deferred Def/Thm/Opaque declarations in parallel across fork() COW workers */
  u32 err_code = 0u;
  size_t n_decls = st.deferred.len;
  if (n_decls > 0u) {
    int n_workers = jobs;
    if ((size_t)n_workers > n_decls) {
      n_workers = (int)n_decls;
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
        u32 rc = run_worker(inst, st.deferred.items, n_decls, shared, r, n_workers, prof);
        _exit((int)(rc & 0xFFu));
      }
      pids[spawned++] = pid;
    }

    /* Parent executes rank 0 (and any unspawned ranks if fork() failed) */
    u32 parent_rc = run_worker(inst, st.deferred.items, n_decls, shared, 0, n_workers, prof);
    if (parent_rc != 0u) {
      err_code = parent_rc;
    }
    if (!shared) {
      for (int r = first_unspawned; r < n_workers && err_code == 0u; ++r) {
        u32 rc = run_worker(inst, st.deferred.items, n_decls, NULL, r, n_workers, prof);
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

  free(st.deferred.items);

  if (err_code != 0u) {
    fprintf(stderr, "ERR %u\n", err_code);
    return 1;
  }

  uint64_t end_ns = monotonic_ns();
  u32 elapsed_ms = (end_ns >= start_ns) ? (u32)((end_ns - start_ns) / 1000000ULL) : 0u;
  if (prof) {
    uint64_t p1_ms = (p1_end_ns - start_ns) / 1000000ULL;
    uint64_t p2_ms = (end_ns - p1_end_ns) / 1000000ULL;
    fprintf(stderr,
            "PROF total=%ums p1=%llums (batch=%llums reg=%llums [def=%zu thm=%zu opaque=%zu]) p2=%llums\n",
            elapsed_ms, (unsigned long long)p1_ms,
            (unsigned long long)(st.ns_batch / 1000000ULL),
            (unsigned long long)(st.ns_reg / 1000000ULL),
            st.cnt_def, st.cnt_thm, st.cnt_opaque,
            (unsigned long long)p2_ms);
  }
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
