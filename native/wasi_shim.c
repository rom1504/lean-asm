#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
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
#if defined(__SSE2__)
#include <emmintrin.h>
#endif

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

#define LINE_BUF_BASE   0x42000000u
#define LINE_BUF_CAP    0x01FFFFF0u
#define READ_BUF_CAP    0x01FE0000u
#define BATCH_CMD_BASE  0x43FE0000u
#define BATCH_CMD_CAP   1024u
#define LP_SCRATCH_BASE 0x43FF0000u
#define C_STATE_HDR_BASE 0x43FFF800u
#define READ_CHUNK_SIZE (2u * 1024u * 1024u)
#define BATCH_LIMIT     (256u * 1024u)
#define MAX_JOBS      16
#define MAX_LPARAMS   256u
#define EXPR_SEG0_MAX   0x015FFFF0u
#define EXPR_SEG1_BASE  0x02E00000u
#define EXPR_SEG1_MAX   0x03CBFFF0u
#define EXPR_SEG_GAP    (EXPR_SEG1_BASE - EXPR_SEG0_MAX)
#define LP_BITS_BASE    0x62000000u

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
  uint64_t ns_ht_build;
  size_t cnt_def;
  size_t cnt_thm;
  size_t cnt_opaque;
} ParPass1;

static int par_flush_inplace(ParPass1* st, u32 offset, u32 len) {
  if (len == 0u) {
    return 1;
  }
  uint64_t t0 = st->prof ? monotonic_ns() : 0u;
  u32 ok = w2c_lean__kernel__wasi_ndj_process_line(st->inst, LINE_BUF_BASE + offset, len);
  if (st->prof) {
    st->ns_batch += monotonic_ns() - t0;
  }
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

static int par_register_parsed(ParPass1* st, const ParsedSimpleDecl* parsed) {
  if (parsed->lp_len > 0u) {
    uint8_t* dst = st->mem->data + LP_SCRATCH_BASE;
    for (u32 i = 0u; i < parsed->lp_len; ++i) {
      write_u32_le(dst + (size_t)i * 4u, parsed->lparams[i]);
    }
  }
  uint64_t t0 = st->prof ? monotonic_ns() : 0u;
  u32 decl_id = w2c_lean__kernel__wasi_par_register_decl(
      st->inst,
      parsed->kind,
      parsed->name_in,
      parsed->type_ie,
      parsed->val_ie,
      parsed->hints,
      LP_SCRATCH_BASE,
      parsed->lp_len);
  if (st->prof) {
    st->ns_reg += monotonic_ns() - t0;
    if (parsed->kind == 2u) st->cnt_def++;
    else if (parsed->kind == 3u) st->cnt_thm++;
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

static inline int is_maybe_decl_line(const uint8_t* line, size_t line_len) {
  if (line_len < 12u) {
    return 0;
  }
  if (line[0] == '{' && line[1] == '"') {
    uint8_t c2 = line[2];
    return (c2 == 't' && line[3] == 'h' && line[4] == 'm') ||
           (c2 == 'd' && line[3] == 'e' && line[4] == 'f') ||
           (c2 == 'o' && line[3] == 'p' && line[4] == 'a');
  }
  return is_json_ws(line[0]) || (line[0] == '{' && is_json_ws(line[1]));
}

static inline void par_set_err_from_wasm(ParPass1* st) {
  st->err_code = w2c_lean__kernel__wasi_check_canaries(st->inst)
                     ? w2c_lean__kernel__wasi_get_error(st->inst)
                     : 99u;
  if (st->err_code == 0u) {
    st->err_code = 1u;
  }
}

/* Ultra-fast 4-digit SWAR parser for NDJSON IDs (< 10^9) */
static inline int fast_parse_id(const uint8_t** pp, const uint8_t* end, u32* out) {
  const uint8_t* p = *pp;
  if (p >= end) return 0;
  uint32_t d = (uint32_t)(p[0] - '0');
  if (d > 9u) return 0;
  uint32_t acc;
  if (p + 4 <= end) {
    uint32_t w;
    memcpy(&w, p, 4);
    if ((((w - 0x30303030u) | (0x39393939u - w)) & 0x80808080u) == 0u) {
      uint32_t v = w - 0x30303030u;
      uint32_t v2 = ((v * 10u) + (v >> 8)) & 0x00FF00FFu;
      acc = ((v2 * 100u) + (v2 >> 16)) & 0x0000FFFFu;
      p += 4;
      /* Most Mathlib IDs are 5..8 digits: unrolled tail */
      uint32_t c;
      if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
        acc = acc * 10u + c; p++;
        if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
          acc = acc * 10u + c; p++;
          if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
            acc = acc * 10u + c; p++;
            if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
              acc = acc * 10u + c; p++;
              if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
                if (acc > 429496728u) return 0;
                acc = acc * 10u + c; p++;
                if (p < end && (uint32_t)(*p - '0') <= 9u) return 0;
              }
            }
          }
        }
      }
      *pp = p;
      *out = acc;
      return 1;
    }
  }
  acc = d;
  p++;
  uint32_t c;
  if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
    acc = acc * 10u + c; p++;
    if (p < end && (c = (uint32_t)(*p - '0')) <= 9u) {
      acc = acc * 10u + c; p++;
    }
  }
  *pp = p;
  *out = acc;
  return 1;
}

static inline int fast_parse_u32(const uint8_t** pp, const uint8_t* end, u32* out) {
  const uint8_t* p = *pp;
  if (p >= end) return 0;
  uint32_t d = (uint32_t)(p[0] - '0');
  if (d > 9u) return 0;
  uint64_t acc = d;
  p++;
  while (p < end) {
    uint32_t c = (uint32_t)(*p - '0');
    if (c > 9u) break;
    acc = acc * 10u + c;
    if (acc > 0xFFFFFFFFULL) return 0;
    p++;
  }
  *pp = p;
  *out = (u32)acc;
  return 1;
}

/* 16-byte SSE2 unescaped JSON string scanner (H4C): returns ptr to closing '"', or NULL if escaped/control/EOF */
static inline const uint8_t* fast_scan_plain_str(const uint8_t* p, const uint8_t* end) {
#if defined(__SSE2__)
  const __m128i v_quote = _mm_set1_epi8('"');
  const __m128i v_bs    = _mm_set1_epi8('\\');
  const __m128i v_x80   = _mm_set1_epi8((char)0x80);
  const __m128i v_ctrl  = _mm_set1_epi8((char)(0x20 - 0x80));
  while (p + 16 <= end) {
    __m128i chunk = _mm_loadu_si128((const __m128i*)p);
    __m128i m_q  = _mm_cmpeq_epi8(chunk, v_quote);
    __m128i m_b  = _mm_cmpeq_epi8(chunk, v_bs);
    __m128i m_c  = _mm_cmplt_epi8(_mm_xor_si128(chunk, v_x80), v_ctrl);
    int mask = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(m_q, m_b), m_c));
    if (mask != 0) {
      p += (unsigned)__builtin_ctz((unsigned)mask);
      return (*p == '"') ? p : NULL;
    }
    p += 16;
  }
#endif
  while (p < end) {
    uint8_t c = *p;
    if (c == '"') return p;
    if (c == '\\' || c < 0x20u) return NULL;
    p++;
  }
  return NULL;
}

static inline int fast_parse_binfo(const uint8_t** pp, const uint8_t* end, u32* out_bi) {
  const uint8_t* p = *pp;
  if (p + 8 <= end && memcmp(p, "default\"", 8) == 0) {
    *out_bi = 0u;
    *pp = p + 8;
    return 1;
  }
  if (p + 9 <= end && memcmp(p, "implicit\"", 9) == 0) {
    *out_bi = 1u;
    *pp = p + 9;
    return 1;
  }
  if (p + 15 <= end && memcmp(p, "strictImplicit\"", 15) == 0) {
    *out_bi = 2u;
    *pp = p + 15;
    return 1;
  }
  if (p + 13 <= end && memcmp(p, "instImplicit\"", 13) == 0) {
    *out_bi = 3u;
    *pp = p + 13;
    return 1;
  }
  return 0;
}

static inline u32 hash_mix_c(u32 h, u32 v) {
  u32 x = h ^ (v * 0x9E3779B1u);
  x = (x ^ (x >> 16)) * 0x85EBCA6Bu;
  return x ^ (x >> 13);
}

static inline u32 app_hash_c(u32 fn, u32 arg) {
  u32 h = ((fn * 0x9E3779B1u) ^ (arg * 0x85EBCA6Bu)) ^ 0x10400104u;
  h = (h ^ (h >> 16)) * 0xC2B2AE35u;
  return h ^ (h >> 13);
}

typedef struct {
  uint8_t* mem;
  u32* expr_map;
  u32* name_map;
  u32* lvl_map;
  u32* expr_ht;
  u32* name_ht;
  uint8_t* name_arena;
  uint8_t* expr_arena;
  uint8_t* lp_bits;
  const uint8_t* lvl_has_lp;
  uint8_t* meta;
  u32* hashes;
  u32 meta_synced_cnt;
  u32* stats_hits;
  u32* stats_misses;
  u32* cmds;
  u32 cmd_cnt;
  u32 str_cursor;
  u32 expr_cnt;
  u32 ht_mask;
  u32 ht_rehash_lim;
  u32 max_ie;
  u32 str_ptr;
  u32 name_cnt;
  u32 name_ht_mask;
  u32 aux_ptr;
  int dirty;
} CExprState;

static inline u32 c_expr_live_count(u32 cnt) {
  return (cnt >= EXPR_SEG1_BASE) ? (cnt - EXPR_SEG_GAP) : cnt;
}

static inline u32 c_alloc_expr_id(ParPass1* st, CExprState* cs) {
  u32 id = cs->expr_cnt;
  if (__builtin_expect(id == EXPR_SEG0_MAX, 0)) {
    id = EXPR_SEG1_BASE;
  } else if (__builtin_expect(id >= EXPR_SEG1_MAX, 0)) {
    st->err_code = 1u;
    return 0u;
  }
  cs->expr_cnt = id + 1u;
  cs->meta_synced_cnt = cs->expr_cnt;
  return id;
}

static inline void c_sync_meta(CExprState* cs) {
  u32 cnt = cs->expr_cnt;
  u32 i = cs->meta_synced_cnt;
  uint8_t* meta = cs->meta;
  u32* hashes = cs->hashes;
  const uint8_t* arena = cs->expr_arena;
  const uint8_t* lp = cs->lp_bits;
  while (i < cnt) {
    if (__builtin_expect(i == EXPR_SEG0_MAX, 0)) {
      i = EXPR_SEG1_BASE;
      if (i >= cnt) break;
    }
    const u32* node = (const u32*)(arena + (size_t)i * 32u);
    u32 lbr = node[6];
    uint8_t m = (lbr < 63u) ? (uint8_t)lbr : 63u;
    if ((lp[i >> 3] >> (i & 7)) & 1u) m |= 0x40u;
    if (node[7] & 1u) m |= 0x80u;
    meta[i] = m;
    if (hashes) hashes[i] = node[5];
    i++;
  }
  cs->meta_synced_cnt = cnt;
}

static inline void c_reload_state(ParPass1* st, CExprState* cs) {
  w2c_lean__kernel__wasi_par_get_c_state(st->inst, C_STATE_HDR_BASE);
  const u32* hdr = (const u32*)(cs->mem + C_STATE_HDR_BASE);
  cs->expr_cnt = hdr[0];
  cs->ht_mask = hdr[1];
  cs->max_ie = hdr[2];
  cs->str_ptr = hdr[3];
  cs->name_cnt = hdr[4];
  cs->name_ht_mask = hdr[5];
  cs->aux_ptr = hdr[6];
  cs->ht_rehash_lim = (cs->ht_mask < 0x3FFFFFFu) ? (cs->ht_mask - (cs->ht_mask >> 2)) : 0xFFFFFFFFu;
  cs->dirty = 0;
  if (cs->meta_synced_cnt < cs->expr_cnt) {
    c_sync_meta(cs);
  }
}

static inline void c_sync_state(ParPass1* st, CExprState* cs) {
  if (!cs->dirty) return;
  u32* hdr = (u32*)(cs->mem + C_STATE_HDR_BASE);
  hdr[0] = cs->expr_cnt;
  hdr[1] = cs->ht_mask;
  hdr[2] = cs->max_ie;
  hdr[3] = cs->str_ptr;
  hdr[4] = cs->name_cnt;
  hdr[5] = cs->name_ht_mask;
  hdr[6] = cs->aux_ptr;
  w2c_lean__kernel__wasi_par_set_c_state(st->inst, C_STATE_HDR_BASE);
  cs->dirty = 0;
}

static inline int c_flush_cmds(ParPass1* st, CExprState* cs) {
  u32 n = cs->cmd_cnt;
  if (n == 0u) return 1;
  cs->cmd_cnt = 0u;
  cs->str_cursor = 0u;
  c_sync_state(st, cs);
  uint64_t t0 = st->prof ? monotonic_ns() : 0u;
  u32 ok = w2c_lean__kernel__wasi_par_ndj_exec_batch(st->inst, BATCH_CMD_BASE, n);
  if (st->prof) {
    st->ns_batch += monotonic_ns() - t0;
  }
  if (!ok) {
    par_set_err_from_wasm(st);
    return 0;
  }
  c_reload_state(st, cs);
  return 1;
}

static inline int c_push_cmd(ParPass1* st, CExprState* cs, u32 w0, u32 w1, u32 w2, u32 w3) {
  u32 idx = cs->cmd_cnt;
  u32* dst = cs->cmds + (size_t)idx * 4u;
  dst[0] = w0;
  dst[1] = w1;
  dst[2] = w2;
  dst[3] = w3;
  idx++;
  cs->cmd_cnt = idx;
  if (idx == BATCH_CMD_CAP) {
    return c_flush_cmds(st, cs);
  }
  return 1;
}

static inline int c_intern_app(ParPass1* st, CExprState* cs, u32 ie, u32 fn_ie, u32 arg_ie) {
  if (__builtin_expect(fn_ie >= 33554431u || arg_ie >= 33554431u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 fn = cs->expr_map[fn_ie];
  u32 arg = cs->expr_map[arg_ie];
  if (__builtin_expect(fn == 0u || arg == 0u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 h = app_hash_c(fn, arg);
  u32 mask = cs->ht_mask;
  u32 htag = h & 0xFC000000u;
  u32 slot = h & mask;
  if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;

  u32* ht = cs->expr_ht;
  uint8_t* arena = cs->expr_arena;
  u32 res;
  for (;;) {
    u32 raw = ht[slot];
    if (raw == 0u) {
      res = c_alloc_expr_id(st, cs);
      if (__builtin_expect(res == 0u, 0)) {
        return 0;
      }
      (*cs->stats_misses)++;
      uint8_t m1 = cs->meta[fn];
      uint8_t m2 = cs->meta[arg];
      u32 l1 = m1 & 63u;
      u32 l2 = m2 & 63u;
      u32 lbr;
      if (__builtin_expect((l1 == 63u) | (l2 == 63u), 0)) {
        l1 = ((const u32*)(arena + (size_t)fn * 32u))[6];
        l2 = ((const u32*)(arena + (size_t)arg * 32u))[6];
      }
      lbr = (l1 >= l2) ? l1 : l2;
      uint8_t mor = (uint8_t)((m1 | m2) & 0xC0u);
      cs->meta[res] = (uint8_t)((lbr < 63u ? lbr : 63u) | mor);
      u32 flags = (u32)(mor >> 7);
      u32* dst = (u32*)(arena + (size_t)res * 32u);
      dst[0] = 4u;
      dst[1] = fn;
      dst[2] = arg;
      dst[3] = 0u;
      dst[4] = 0u;
      dst[5] = h;
      dst[6] = lbr;
      dst[7] = flags;
      if (mor & 0x40u) {
        cs->lp_bits[res >> 3] |= (uint8_t)(1u << (res & 7));
      }
      if (__builtin_expect(c_expr_live_count(cs->expr_cnt) >= cs->ht_rehash_lim, 0)) {
        cs->dirty = 1;
        c_sync_state(st, cs);
        w2c_lean__kernel__wasi_par_rehash_expr_ht(st->inst);
        c_reload_state(st, cs);
      } else {
        ht[slot] = htag | res;
      }
      break;
    }
    if ((raw & 0xFC000000u) == htag) {
      u32 cur = raw & 0x03FFFFFFu;
      const u32* node = (const u32*)(arena + (size_t)cur * 32u);
      if (node[0] == 4u && node[1] == fn && node[2] == arg) {
        (*cs->stats_hits)++;
        res = cur;
        break;
      }
    }
    slot = (slot + 1u) & mask;
    if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline int c_intern_binder(
    ParPass1* st, CExprState* cs, u32 tag, u32 ie, u32 name_in, u32 dom_ie, u32 body_ie, u32 binfo) {
  if (__builtin_expect(name_in >= 2097152u || dom_ie >= 33554431u || body_ie >= 33554431u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  if (cs->cmd_cnt > 0u && name_in != 0u && cs->name_map[name_in] == 0u) {
    if (!c_flush_cmds(st, cs)) return 0;
  }
  u32 name = cs->name_map[name_in];
  u32 dom = cs->expr_map[dom_ie];
  u32 body = cs->expr_map[body_ie];
  if (__builtin_expect(dom == 0u || body == 0u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 h = hash_mix_c(0x100u + tag, name);
  h = hash_mix_c(h, dom);
  h = hash_mix_c(h, body);
  h = hash_mix_c(h, binfo);
  u32 mask = cs->ht_mask;
  u32 htag = h & 0xFC000000u;
  u32 slot = h & mask;
  if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;

  u32* ht = cs->expr_ht;
  uint8_t* arena = cs->expr_arena;
  u32 res;
  for (;;) {
    u32 raw = ht[slot];
    if (raw == 0u) {
      res = c_alloc_expr_id(st, cs);
      if (__builtin_expect(res == 0u, 0)) {
        return 0;
      }
      (*cs->stats_misses)++;
      uint8_t m1 = cs->meta[dom];
      uint8_t m2 = cs->meta[body];
      u32 l1 = m1 & 63u;
      u32 l2 = m2 & 63u;
      if (__builtin_expect((l1 == 63u) | (l2 == 63u), 0)) {
        l1 = ((const u32*)(arena + (size_t)dom * 32u))[6];
        l2 = ((const u32*)(arena + (size_t)body * 32u))[6];
      }
      if (l2) l2--;
      u32 lbr = (l1 >= l2) ? l1 : l2;
      uint8_t mor = (uint8_t)((m1 | m2) & 0xC0u);
      cs->meta[res] = (uint8_t)((lbr < 63u ? lbr : 63u) | mor);
      u32 flags = (u32)(mor >> 7);
      u32* dst = (u32*)(arena + (size_t)res * 32u);
      dst[0] = tag;
      dst[1] = name;
      dst[2] = dom;
      dst[3] = body;
      dst[4] = binfo;
      dst[5] = h;
      dst[6] = lbr;
      dst[7] = flags;
      if (mor & 0x40u) {
        cs->lp_bits[res >> 3] |= (uint8_t)(1u << (res & 7));
      }
      if (__builtin_expect(c_expr_live_count(cs->expr_cnt) >= cs->ht_rehash_lim, 0)) {
        cs->dirty = 1;
        c_sync_state(st, cs);
        w2c_lean__kernel__wasi_par_rehash_expr_ht(st->inst);
        c_reload_state(st, cs);
      } else {
        ht[slot] = htag | res;
      }
      break;
    }
    if ((raw & 0xFC000000u) == htag) {
      u32 cur = raw & 0x03FFFFFFu;
      const u32* node = (const u32*)(arena + (size_t)cur * 32u);
      if (node[5] == h && node[0] == tag && node[1] == name && node[2] == dom && node[3] == body && node[4] == binfo) {
        (*cs->stats_hits)++;
        res = cur;
        break;
      }
    }
    slot = (slot + 1u) & mask;
    if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline int c_intern_const0(ParPass1* st, CExprState* cs, u32 ie, u32 name_in) {
  if (__builtin_expect(name_in >= 2097152u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  if (cs->cmd_cnt > 0u && name_in != 0u && cs->name_map[name_in] == 0u) {
    if (!c_flush_cmds(st, cs)) return 0;
  }
  u32 name = cs->name_map[name_in];
  u32 h = hash_mix_c(0x103u, name);
  h = hash_mix_c(h, 0u);
  u32 mask = cs->ht_mask;
  u32 htag = h & 0xFC000000u;
  u32 slot = h & mask;
  if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;

  u32* ht = cs->expr_ht;
  uint8_t* arena = cs->expr_arena;
  u32 res;
  for (;;) {
    u32 raw = ht[slot];
    if (raw == 0u) {
      res = c_alloc_expr_id(st, cs);
      if (__builtin_expect(res == 0u, 0)) {
        return 0;
      }
      (*cs->stats_misses)++;
      cs->meta[res] = 0u;
      u32* dst = (u32*)(arena + (size_t)res * 32u);
      dst[0] = 3u;
      dst[1] = name;
      dst[2] = 0u;
      dst[3] = 0u;
      dst[4] = 0u;
      dst[5] = h;
      dst[6] = 0u;
      dst[7] = 0u;
      if (__builtin_expect(c_expr_live_count(cs->expr_cnt) >= cs->ht_rehash_lim, 0)) {
        cs->dirty = 1;
        c_sync_state(st, cs);
        w2c_lean__kernel__wasi_par_rehash_expr_ht(st->inst);
        c_reload_state(st, cs);
      } else {
        ht[slot] = htag | res;
      }
      break;
    }
    if ((raw & 0xFC000000u) == htag) {
      u32 cur = raw & 0x03FFFFFFu;
      const u32* node = (const u32*)(arena + (size_t)cur * 32u);
      if (node[5] == h && node[0] == 3u && node[1] == name && node[3] == 0u) {
        (*cs->stats_hits)++;
        res = cur;
        break;
      }
    }
    slot = (slot + 1u) & mask;
    if (__builtin_expect(slot == 0x3FFFFFFu, 0)) slot = 0u;
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

typedef struct {
  u32 ie;
  u32 fn_ie;
  u32 arg_ie;
} ParsedAppItem;

/*
 * Process a contiguous NDJSON buffer [buf, buf+len) directly in C.
 * When is_mmap == 1, buf is an mmap'd file (strings/fallback lines are copied to LINE_BUF_BASE).
 * Returns number of bytes consumed (in *out_consumed), or 0 on error (returns 1 on success).
 */
static int par_pass1_chunk(
    ParPass1* st,
    CExprState* cs,
    const uint8_t* buf,
    size_t len,
    int is_mmap,
    size_t* out_consumed) {
  uint8_t* wbuf = cs->mem + LINE_BUF_BASE;
  const uint8_t* endp = buf + len;
  size_t pos = 0;

  while (pos < len) {
    const uint8_t* p = buf + pos;
    size_t rem = len - pos;

    /* Fast Path 1 (~77.1%): batched runs of {"app":{"arg":<A>,"fn":<F>},"ie":<I>}\n with 8-ahead speculative prefetch! */
    if (rem >= 32u && p[0] == '{' && p[1] == '"' && p[2] == 'a' && memcmp(p, "{\"app\":{\"arg\":", 14) == 0) {
      ParsedAppItem batch[32];
      int n = 0;
      while (n < 32 && pos + 32u <= len) {
        const uint8_t* q = buf + pos;
        if (q[0] != '{' || q[2] != 'a' || memcmp(q, "{\"app\":{\"arg\":", 14) != 0) break;
        q += 14;
        u32 arg_ie, fn_ie, ie;
        if (!fast_parse_id(&q, endp, &arg_ie)) break;
        if (q + 6 > endp || memcmp(q, ",\"fn\":", 6) != 0) break;
        q += 6;
        if (!fast_parse_id(&q, endp, &fn_ie)) break;
        if (q + 7 > endp || memcmp(q, "},\"ie\":", 7) != 0) break;
        q += 7;
        if (!fast_parse_id(&q, endp, &ie)) break;
        if (q + 2 > endp || q[0] != '}' || q[1] != '\n') break;
        batch[n].ie = ie;
        batch[n].fn_ie = fn_ie;
        batch[n].arg_ie = arg_ie;
        if (fn_ie < 33554431u) __builtin_prefetch(cs->expr_map + fn_ie, 0, 1);
        if (arg_ie < 33554431u) __builtin_prefetch(cs->expr_map + arg_ie, 0, 1);
        n++;
        pos = (size_t)(q + 2 - buf);
      }
      if (n > 0) {
        u32* emap = cs->expr_map;
        u32* ht = cs->expr_ht;
        uint8_t* meta = cs->meta;
        u32 mask = cs->ht_mask;
        /* Warm-up prefetch for items 0..min(3, n-1) so even short runs overlap DRAM misses */
        int pre_lim = (n < 4) ? n : 4;
        for (int p_i = 0; p_i < pre_lim; ++p_i) {
          u32 pf_fn_ie = batch[p_i].fn_ie;
          u32 pf_arg_ie = batch[p_i].arg_ie;
          if (pf_fn_ie < 33554431u && pf_arg_ie < 33554431u) {
            u32 pf_fn = emap[pf_fn_ie];
            u32 pf_arg = emap[pf_arg_ie];
            if (pf_arg) {
              __builtin_prefetch(meta + pf_arg, 0, 1);
            } else if (pf_arg_ie >= batch[0].ie && pf_arg_ie < batch[p_i].ie) {
              pf_arg = cs->expr_cnt + (pf_arg_ie - batch[0].ie);
            }
            if (pf_fn) {
              __builtin_prefetch(meta + pf_fn, 0, 1);
            } else if (pf_fn_ie >= batch[0].ie && pf_fn_ie < batch[p_i].ie) {
              pf_fn = cs->expr_cnt + (pf_fn_ie - batch[0].ie);
            }
            if (pf_fn && pf_arg) {
              __builtin_prefetch(ht + (app_hash_c(pf_fn, pf_arg) & mask), 1, 1);
            }
          }
        }
        for (int i = 0; i < n; ++i) {
          if (i + 4 < n) {
            u32 pf_fn_ie = batch[i + 4].fn_ie;
            u32 pf_arg_ie = batch[i + 4].arg_ie;
            if (pf_fn_ie < 33554431u && pf_arg_ie < 33554431u) {
              u32 pf_fn = emap[pf_fn_ie];
              u32 pf_arg = emap[pf_arg_ie];
              if (pf_arg) {
                __builtin_prefetch(meta + pf_arg, 0, 1);
              } else if (pf_arg_ie >= batch[i].ie && pf_arg_ie < batch[i + 4].ie) {
                pf_arg = cs->expr_cnt + (pf_arg_ie - batch[i].ie);
              }
              if (pf_fn) {
                __builtin_prefetch(meta + pf_fn, 0, 1);
              } else if (pf_fn_ie >= batch[i].ie && pf_fn_ie < batch[i + 4].ie) {
                pf_fn = cs->expr_cnt + (pf_fn_ie - batch[i].ie);
              }
              if (pf_fn && pf_arg) {
                __builtin_prefetch(ht + (app_hash_c(pf_fn, pf_arg) & cs->ht_mask), 1, 1);
              }
            }
          }
          if (!c_intern_app(st, cs, batch[i].ie, batch[i].fn_ie, batch[i].arg_ie)) {
            return 0;
          }
        }
        continue;
      }
    }

    /* Switch on p[2] for remaining fast paths */
    if (rem >= 28u && p[0] == '{' && p[1] == '"') {
      uint8_t c2 = p[2];
      if (c2 == 'i') {
        if (p[3] == 'e' && rem >= 64u && p[4] == '"' && p[5] == ':') {
          /* Fast Path 2 (~9.6%): {"ie":<I>,"lam":{"binderInfo":"<bi>","body":<B>,"name":<N>,"type":<T>}}\n */
          const uint8_t* q = p + 6;
          u32 ie;
          if (fast_parse_id(&q, endp, &ie) &&
              q + 22 <= endp && memcmp(q, ",\"lam\":{\"binderInfo\":\"", 22) == 0) {
            q += 22;
            u32 binfo, body_ie, name_in, type_ie;
            if (fast_parse_binfo(&q, endp, &binfo) &&
                q + 8 <= endp && memcmp(q, ",\"body\":", 8) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &body_ie) &&
                  q + 8 <= endp && memcmp(q, ",\"name\":", 8) == 0) {
                q += 8;
                if (fast_parse_id(&q, endp, &name_in) &&
                    q + 8 <= endp && memcmp(q, ",\"type\":", 8) == 0) {
                  q += 8;
                  if (fast_parse_id(&q, endp, &type_ie) &&
                      q + 3 <= endp && q[0] == '}' && q[1] == '}' && q[2] == '\n') {
                    if (!c_intern_binder(st, cs, 5u, ie, name_in, type_ie, body_ie, binfo)) {
                      return 0;
                    }
                    pos = (size_t)(q + 3 - buf);
                    continue;
                  }
                }
              }
            }
          }
        } else if (p[3] == 'n' && p[4] == '"' && p[5] == ':') {
          /* Fast Path 4 (~5.9%): {"in":<I>,"str":...} or {"in":<I>,"num":...} */
          const uint8_t* q = p + 6;
          u32 in_id;
          if (fast_parse_id(&q, endp, &in_id) && in_id < 0x20000000u) {
            if (q + 14 <= endp && memcmp(q, ",\"str\":{\"pre\":", 14) == 0) {
              q += 14;
              u32 pre_in;
              if (fast_parse_id(&q, endp, &pre_in) &&
                  q + 8 <= endp && memcmp(q, ",\"str\":\"", 8) == 0) {
                q += 8;
                const uint8_t* sstart = q;
                const uint8_t* send = fast_scan_plain_str(sstart, endp);
                if (send && send + 4 <= endp && send[1] == '}' && send[2] == '}' && send[3] == '\n') {
                  u32 str_len = (u32)(send - sstart);
                  u32 str_ptr;
                  if (is_mmap) {
                    if (cs->str_cursor + str_len > READ_BUF_CAP) {
                      if (!c_flush_cmds(st, cs)) return 0;
                    }
                    if (str_len <= READ_BUF_CAP) {
                      memcpy(wbuf + cs->str_cursor, sstart, str_len);
                      str_ptr = LINE_BUF_BASE + cs->str_cursor;
                      cs->str_cursor += (str_len + 3u) & ~3u;
                      if (!c_push_cmd(st, cs, (3u << 29) | in_id, pre_in, str_ptr, str_len)) {
                        return 0;
                      }
                      pos = (size_t)(send + 4 - buf);
                      continue;
                    }
                  } else {
                    str_ptr = LINE_BUF_BASE + (u32)(sstart - wbuf);
                    if (!c_push_cmd(st, cs, (3u << 29) | in_id, pre_in, str_ptr, str_len)) {
                      return 0;
                    }
                    pos = (size_t)(send + 4 - buf);
                    continue;
                  }
                }
              }
            } else if (q + 12 <= endp && memcmp(q, ",\"num\":{\"i\":", 12) == 0) {
              q += 12;
              u32 num, pre_in;
              if (fast_parse_u32(&q, endp, &num) &&
                  q + 7 <= endp && memcmp(q, ",\"pre\":", 7) == 0) {
                q += 7;
                if (fast_parse_id(&q, endp, &pre_in) &&
                    q + 3 <= endp && q[0] == '}' && q[1] == '}' && q[2] == '\n') {
                  if (!c_push_cmd(st, cs, (4u << 29) | in_id, pre_in, num, 0u)) {
                    return 0;
                  }
                  pos = (size_t)(q + 3 - buf);
                  continue;
                }
              }
            }
          }
        }
      } else if (c2 == 'f' && rem >= 64u && memcmp(p, "{\"forallE\":{\"binderInfo\":\"", 26) == 0) {
        /* Fast Path 3 (~5.4%): {"forallE":{"binderInfo":"<bi>","body":<B>,"name":<N>,"type":<T>},"ie":<I>}\n */
        const uint8_t* q = p + 26;
        u32 binfo, body_ie, name_in, type_ie, ie;
        if (fast_parse_binfo(&q, endp, &binfo) &&
            q + 8 <= endp && memcmp(q, ",\"body\":", 8) == 0) {
          q += 8;
          if (fast_parse_id(&q, endp, &body_ie) &&
              q + 8 <= endp && memcmp(q, ",\"name\":", 8) == 0) {
            q += 8;
            if (fast_parse_id(&q, endp, &name_in) &&
                q + 8 <= endp && memcmp(q, ",\"type\":", 8) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &type_ie) &&
                  q + 7 <= endp && memcmp(q, "},\"ie\":", 7) == 0) {
                q += 7;
                if (fast_parse_id(&q, endp, &ie) &&
                    q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
                  if (!c_intern_binder(st, cs, 6u, ie, name_in, type_ie, body_ie, binfo)) {
                    return 0;
                  }
                  pos = (size_t)(q + 2 - buf);
                  continue;
                }
              }
            }
          }
        }
      } else if (c2 == 'c' && rem >= 32u && memcmp(p, "{\"const\":{\"name\":", 17) == 0) {
        /* Fast Path 5 (~1.0%): {"const":{"name":<N>,"us":[...]},"ie":<I>}\n */
        const uint8_t* q = p + 17;
        u32 name_in, ie;
        if (fast_parse_id(&q, endp, &name_in) &&
            q + 7 <= endp && memcmp(q, ",\"us\":[", 7) == 0) {
          q += 7;
          if (q + 8 <= endp && q[0] == ']' && memcmp(q + 1, "},\"ie\":", 7) == 0) {
            q += 8;
            if (fast_parse_id(&q, endp, &ie) &&
                q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
              if (!c_intern_const0(st, cs, ie, name_in)) {
                return 0;
              }
              pos = (size_t)(q + 2 - buf);
              continue;
            }
          } else {
            u32 us_len = 0u;
            int ok_us = 1;
            uint8_t* dst = cs->mem + LP_SCRATCH_BASE;
            for (;;) {
              u32 lv;
              if (us_len >= MAX_LPARAMS || !fast_parse_id(&q, endp, &lv)) {
                ok_us = 0;
                break;
              }
              write_u32_le(dst + (size_t)us_len * 4u, lv);
              us_len++;
              if (q >= endp) {
                ok_us = 0;
                break;
              }
              if (*q == ',') {
                q++;
                continue;
              }
              if (*q == ']') {
                break;
              }
              ok_us = 0;
              break;
            }
            if (ok_us && q + 8 <= endp && q[0] == ']' && memcmp(q + 1, "},\"ie\":", 7) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &ie) &&
                  q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
                if (!c_flush_cmds(st, cs)) return 0;
                c_sync_state(st, cs);
                if (!w2c_lean__kernel__wasi_par_ndj_const(st->inst, ie, name_in, LP_SCRATCH_BASE, us_len)) {
                  par_set_err_from_wasm(st);
                  return 0;
                }
                c_reload_state(st, cs);
                pos = (size_t)(q + 2 - buf);
                continue;
              }
            }
          }
        }
      }
    }

    /* Remaining lines (~1%): find '\n', flush pending cmds/state, handle decl or ndj_process_line */
    const uint8_t* nl = (const uint8_t*)memchr(p, '\n', rem);
    if (!nl) {
      break;
    }
    if (!c_flush_cmds(st, cs)) return 0;
    c_sync_state(st, cs);

    size_t nl_pos = (size_t)(nl - buf);
    size_t line_len = nl_pos - pos;
    size_t next_pos = nl_pos + 1u;

    ParsedSimpleDecl parsed;
    if (is_maybe_decl_line(p, line_len) &&
        try_extract_simple_decl(p, line_len, &parsed)) {
      if (!par_register_parsed(st, &parsed)) {
        return 0;
      }
      c_reload_state(st, cs);
    } else {
      if (is_mmap) {
        size_t full_len = next_pos - pos;
        if (full_len > READ_BUF_CAP) {
          st->err_code = 1u;
          return 0;
        }
        memcpy(wbuf, p, full_len);
        if (!par_flush_inplace(st, 0u, (u32)full_len)) {
          return 0;
        }
      } else {
        if (!par_flush_inplace(st, (u32)pos, (u32)(next_pos - pos))) {
          return 0;
        }
      }
      c_reload_state(st, cs);
    }
    pos = next_pos;
  }

  *out_consumed = pos;
  return 1;
}

/*
 * Zero-copy Direct-C Pass 1 reader: uses mmap(STDIN_FILENO) for regular files
 * (zero 1 GiB read() copy!) with streaming read() fallback for pipes.
 */
static int par_pass1_direct(ParPass1* st) {
  CExprState cs;
  memset(&cs, 0, sizeof(cs));
  cs.mem = st->mem->data;
  cs.expr_map = (u32*)(cs.mem + 0x54000000u);
  cs.name_map = (u32*)(cs.mem + 0x3C000000u);
  cs.lvl_map = (u32*)(cs.mem + 0x3C800000u);
  cs.expr_ht = (u32*)(cs.mem + 0x44000000u);
  cs.name_ht = (u32*)(cs.mem + 0x04000000u);
  cs.name_arena = cs.mem + 0x02000000u;
  cs.expr_arena = cs.mem + 0x06800000u;
  cs.lp_bits = cs.mem + LP_BITS_BASE;
  cs.lvl_has_lp = cs.mem + 0x37400000u;
  cs.meta = (uint8_t*)malloc((size_t)EXPR_SEG1_MAX);
  if (!cs.meta) {
    st->err_code = 1u;
    return 0;
  }
  cs.meta[0] = 0u;
  cs.meta_synced_cnt = 1u;
  cs.stats_hits = (u32*)(cs.mem + 0x10u);
  cs.stats_misses = (u32*)(cs.mem + 0x14u);
  cs.cmds = (u32*)(cs.mem + BATCH_CMD_BASE);
  c_reload_state(st, &cs);

  uint8_t* wbuf = cs.mem + LINE_BUF_BASE;

#if defined(POSIX_FADV_SEQUENTIAL)
  (void)posix_fadvise(STDIN_FILENO, 0, 0, POSIX_FADV_SEQUENTIAL);
#endif

  /* Zero-copy streaming read(2 MiB) into Wasm LINE_BUF_BASE (optimal kernel readahead, no mmap RSS bloat) */
  size_t valid = 0;
  for (;;) {
    size_t avail = (size_t)(READ_BUF_CAP - 64u) - valid;
    if (avail == 0u) {
      st->err_code = 1u;
      free(cs.meta);
      return 0;
    }
    size_t want = avail < READ_CHUNK_SIZE ? avail : READ_CHUNK_SIZE;
    ssize_t r;
    do {
      r = read(STDIN_FILENO, wbuf + valid, want);
    } while (r < 0 && errno == EINTR);
    if (r < 0) {
      st->err_code = 98u;
      free(cs.meta);
      return 0;
    }
    if (r == 0) {
      break;
    }
    size_t end = valid + (size_t)r;
    size_t consumed = 0;
    if (!par_pass1_chunk(st, &cs, wbuf, end, 0, &consumed)) {
      free(cs.meta);
      return 0;
    }
    if (!c_flush_cmds(st, &cs)) {
      free(cs.meta);
      return 0;
    }
    size_t tail = end - consumed;
    if (tail > 0u && consumed > 0u) {
      memmove(wbuf, wbuf + consumed, tail);
    }
    valid = tail;
  }

  c_sync_state(st, &cs);
  if (valid > 0u) {
    ParsedSimpleDecl parsed;
    if (is_maybe_decl_line(wbuf, valid) &&
        try_extract_simple_decl(wbuf, valid, &parsed)) {
      if (!par_register_parsed(st, &parsed)) {
        free(cs.meta);
        return 0;
      }
    } else {
      wbuf[valid] = '\n';
      if (!par_flush_inplace(st, 0u, (u32)(valid + 1u))) {
        free(cs.meta);
        return 0;
      }
    }
  }
  free(cs.meta);
  return 1;
}

/* ========================================================================= */
/* Multi-Threaded SSE2 Phase 1 NDJSON Pre-Parser + Direct Arena Populate     */
/* + Parallel 4t Lock-Free Sharded Expr HT Build (Wave 16 Experiment A)      */
/* ========================================================================= */

#define MT_CHUNK_BYTES (4u * 1024u * 1024u)
#define MT_RING_SIZE   16u

enum {
  REC_APP      = 0u,
  REC_LAM      = 1u,
  REC_FORALL   = 2u,
  REC_CONST0   = 3u,
  REC_IN_STR   = 4u,
  REC_IN_NUM   = 5u,
  REC_CONST_US = 6u,
  REC_DECL     = 7u,
  REC_FALLBACK = 8u
};

typedef struct {
  u32 w0;
  u32 w1;
  u32 w2;
  u32 w3;
} MtChunkRec;

typedef struct {
  size_t start;
  size_t end;
} MtByteSlice;

typedef struct {
  MtChunkRec* recs;
  size_t len;
  size_t cap;
  u32* extra;
  size_t extra_len;
  size_t extra_cap;
  ParsedSimpleDecl* decls;
  size_t decls_len;
  size_t decls_cap;
  const uint8_t* chunk_base;
  size_t chunk_id;
  int ready;
  int oom;
} MtChunkSlot;

typedef struct {
  const uint8_t* file_base;
  const MtByteSlice* slices;
  size_t num_chunks;
  MtChunkSlot ring[MT_RING_SIZE];
  pthread_mutex_t mu;
  pthread_cond_t cv_free;
  pthread_cond_t cv_ready;
  size_t next_chunk;
  size_t consumed_chunk;
  int abort_flag;
} MtPipeline;

static inline int mt_slot_push_rec(MtChunkSlot* sl, u32 w0, u32 w1, u32 w2, u32 w3) {
  if (__builtin_expect(sl->len == sl->cap, 0)) {
    size_t ncap = sl->cap ? (sl->cap * 2u) : 131072u;
    MtChunkRec* nbuf = (MtChunkRec*)realloc(sl->recs, ncap * sizeof(MtChunkRec));
    if (!nbuf) {
      sl->oom = 1;
      return 0;
    }
    sl->recs = nbuf;
    sl->cap = ncap;
  }
  MtChunkRec* r = &sl->recs[sl->len++];
  r->w0 = w0;
  r->w1 = w1;
  r->w2 = w2;
  r->w3 = w3;
  return 1;
}

static inline int mt_slot_reserve_extra(MtChunkSlot* sl, size_t need) {
  if (__builtin_expect(sl->extra_len + need > sl->extra_cap, 0)) {
    size_t ncap = sl->extra_cap ? (sl->extra_cap * 2u) : 4096u;
    while (ncap < sl->extra_len + need) ncap *= 2u;
    u32* nbuf = (u32*)realloc(sl->extra, ncap * sizeof(u32));
    if (!nbuf) {
      sl->oom = 1;
      return 0;
    }
    sl->extra = nbuf;
    sl->extra_cap = ncap;
  }
  return 1;
}

static inline int mt_slot_push_decl(MtChunkSlot* sl, const ParsedSimpleDecl* d, u32* out_idx) {
  if (__builtin_expect(sl->decls_len == sl->decls_cap, 0)) {
    size_t ncap = sl->decls_cap ? (sl->decls_cap * 2u) : 2048u;
    ParsedSimpleDecl* nbuf = (ParsedSimpleDecl*)realloc(sl->decls, ncap * sizeof(ParsedSimpleDecl));
    if (!nbuf) {
      sl->oom = 1;
      return 0;
    }
    sl->decls = nbuf;
    sl->decls_cap = ncap;
  }
  u32 idx = (u32)sl->decls_len++;
  sl->decls[idx] = *d;
  *out_idx = idx;
  return 1;
}

/* Lock-free per-worker SSE2/SWAR NDJSON chunk pre-parser */
static void mt_parse_chunk(MtChunkSlot* sl, const uint8_t* buf, size_t len) {
  sl->len = 0;
  sl->extra_len = 0;
  sl->decls_len = 0;
  sl->chunk_base = buf;
  sl->oom = 0;

  const uint8_t* endp = buf + len;
  size_t pos = 0;

  while (pos < len) {
    const uint8_t* p = buf + pos;
    size_t rem = len - pos;

    /* Fast Path 1 (~78%): {"app":{"arg":<A>,"fn":<F>},"ie":<I>}\n */
    if (rem >= 32u && p[0] == '{' && p[1] == '"' && p[2] == 'a' && memcmp(p, "{\"app\":{\"arg\":", 14) == 0) {
      const uint8_t* q = p + 14;
      u32 arg_ie, fn_ie, ie;
      if (fast_parse_id(&q, endp, &arg_ie) &&
          q + 6 <= endp && memcmp(q, ",\"fn\":", 6) == 0) {
        q += 6;
        if (fast_parse_id(&q, endp, &fn_ie) &&
            q + 7 <= endp && memcmp(q, "},\"ie\":", 7) == 0) {
          q += 7;
          if (fast_parse_id(&q, endp, &ie) && ie < 0x10000000u &&
              q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
            if (!mt_slot_push_rec(sl, (REC_APP << 28) | ie, fn_ie, arg_ie, 0u)) return;
            pos = (size_t)(q + 2 - buf);
            continue;
          }
        }
      }
    } else if (rem >= 28u && p[0] == '{' && p[1] == '"') {
      uint8_t c2 = p[2];
      if (c2 == 'i') {
        if (p[3] == 'e' && rem >= 64u && p[4] == '"' && p[5] == ':') {
          /* Fast Path 2 (~9.6%): {"ie":<I>,"lam":{"binderInfo":"<bi>","body":<B>,"name":<N>,"type":<T>}}\n */
          const uint8_t* q = p + 6;
          u32 ie;
          if (fast_parse_id(&q, endp, &ie) && ie < 0x10000000u &&
              q + 22 <= endp && memcmp(q, ",\"lam\":{\"binderInfo\":\"", 22) == 0) {
            q += 22;
            u32 binfo, body_ie, name_in, type_ie;
            if (fast_parse_binfo(&q, endp, &binfo) &&
                q + 8 <= endp && memcmp(q, ",\"body\":", 8) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &body_ie) &&
                  q + 8 <= endp && memcmp(q, ",\"name\":", 8) == 0) {
                q += 8;
                if (fast_parse_id(&q, endp, &name_in) && name_in < 0x20000000u &&
                    q + 8 <= endp && memcmp(q, ",\"type\":", 8) == 0) {
                  q += 8;
                  if (fast_parse_id(&q, endp, &type_ie) &&
                      q + 3 <= endp && q[0] == '}' && q[1] == '}' && q[2] == '\n') {
                    if (!mt_slot_push_rec(sl, (REC_LAM << 28) | ie, (binfo << 29) | name_in, type_ie, body_ie)) return;
                    pos = (size_t)(q + 3 - buf);
                    continue;
                  }
                }
              }
            }
          }
        } else if (p[3] == 'n' && p[4] == '"' && p[5] == ':') {
          /* Fast Path 4 (~5.9%): {"in":<I>,"str":...} or {"in":<I>,"num":...} */
          const uint8_t* q = p + 6;
          u32 in_id;
          if (fast_parse_id(&q, endp, &in_id) && in_id < 0x10000000u) {
            if (q + 14 <= endp && memcmp(q, ",\"str\":{\"pre\":", 14) == 0) {
              q += 14;
              u32 pre_in;
              if (fast_parse_id(&q, endp, &pre_in) &&
                  q + 8 <= endp && memcmp(q, ",\"str\":\"", 8) == 0) {
                q += 8;
                const uint8_t* sstart = q;
                const uint8_t* send = fast_scan_plain_str(sstart, endp);
                if (send && send + 4 <= endp && send[1] == '}' && send[2] == '}' && send[3] == '\n') {
                  size_t slen = (size_t)(send - sstart);
                  if (slen <= 65536u) {
                    if (!mt_slot_push_rec(sl, (REC_IN_STR << 28) | in_id, pre_in, (u32)(sstart - buf), (u32)slen)) return;
                    pos = (size_t)(send + 4 - buf);
                    continue;
                  }
                }
              }
            } else if (q + 12 <= endp && memcmp(q, ",\"num\":{\"i\":", 12) == 0) {
              q += 12;
              u32 num, pre_in;
              if (fast_parse_u32(&q, endp, &num) &&
                  q + 7 <= endp && memcmp(q, ",\"pre\":", 7) == 0) {
                q += 7;
                if (fast_parse_id(&q, endp, &pre_in) &&
                    q + 3 <= endp && q[0] == '}' && q[1] == '}' && q[2] == '\n') {
                  if (!mt_slot_push_rec(sl, (REC_IN_NUM << 28) | in_id, pre_in, num, 0u)) return;
                  pos = (size_t)(q + 3 - buf);
                  continue;
                }
              }
            }
          }
        }
      } else if (c2 == 'f' && rem >= 64u && memcmp(p, "{\"forallE\":{\"binderInfo\":\"", 26) == 0) {
        /* Fast Path 3 (~5.4%): {"forallE":{"binderInfo":"<bi>","body":<B>,"name":<N>,"type":<T>},"ie":<I>}\n */
        const uint8_t* q = p + 26;
        u32 binfo, body_ie, name_in, type_ie, ie;
        if (fast_parse_binfo(&q, endp, &binfo) &&
            q + 8 <= endp && memcmp(q, ",\"body\":", 8) == 0) {
          q += 8;
          if (fast_parse_id(&q, endp, &body_ie) &&
              q + 8 <= endp && memcmp(q, ",\"name\":", 8) == 0) {
            q += 8;
            if (fast_parse_id(&q, endp, &name_in) && name_in < 0x20000000u &&
                q + 8 <= endp && memcmp(q, ",\"type\":", 8) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &type_ie) &&
                  q + 7 <= endp && memcmp(q, "},\"ie\":", 7) == 0) {
                q += 7;
                if (fast_parse_id(&q, endp, &ie) && ie < 0x10000000u &&
                    q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
                  if (!mt_slot_push_rec(sl, (REC_FORALL << 28) | ie, (binfo << 29) | name_in, type_ie, body_ie)) return;
                  pos = (size_t)(q + 2 - buf);
                  continue;
                }
              }
            }
          }
        }
      } else if (c2 == 'c' && rem >= 32u && memcmp(p, "{\"const\":{\"name\":", 17) == 0) {
        /* Fast Path 5 (~1.0%): {"const":{"name":<N>,"us":[...]},"ie":<I>}\n */
        const uint8_t* q = p + 17;
        u32 name_in, ie;
        if (fast_parse_id(&q, endp, &name_in) &&
            q + 7 <= endp && memcmp(q, ",\"us\":[", 7) == 0) {
          q += 7;
          if (q + 8 <= endp && q[0] == ']' && memcmp(q + 1, "},\"ie\":", 7) == 0) {
            q += 8;
            if (fast_parse_id(&q, endp, &ie) && ie < 0x10000000u &&
                q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
              if (!mt_slot_push_rec(sl, (REC_CONST0 << 28) | ie, name_in, 0u, 0u)) return;
              pos = (size_t)(q + 2 - buf);
              continue;
            }
          } else {
            u32 tmp_us[MAX_LPARAMS];
            u32 us_len = 0u;
            int ok_us = 1;
            for (;;) {
              u32 lv;
              if (us_len >= MAX_LPARAMS || !fast_parse_id(&q, endp, &lv)) {
                ok_us = 0;
                break;
              }
              tmp_us[us_len++] = lv;
              if (q >= endp) {
                ok_us = 0;
                break;
              }
              if (*q == ',') {
                q++;
                continue;
              }
              if (*q == ']') break;
              ok_us = 0;
              break;
            }
            if (ok_us && q + 8 <= endp && q[0] == ']' && memcmp(q + 1, "},\"ie\":", 7) == 0) {
              q += 8;
              if (fast_parse_id(&q, endp, &ie) && ie < 0x10000000u &&
                  q + 2 <= endp && q[0] == '}' && q[1] == '\n') {
                if (!mt_slot_reserve_extra(sl, us_len)) return;
                u32 aux_off = (u32)sl->extra_len;
                memcpy(sl->extra + aux_off, tmp_us, (size_t)us_len * sizeof(u32));
                sl->extra_len += us_len;
                if (!mt_slot_push_rec(sl, (REC_CONST_US << 28) | ie, name_in, aux_off, us_len)) return;
                pos = (size_t)(q + 2 - buf);
                continue;
              }
            }
          }
        }
      }
    }

    /* Remaining lines (~1.5%): find '\n', parse def/thm/opaque in parallel or record fallback slice */
    const uint8_t* nl = (const uint8_t*)memchr(p, '\n', rem);
    size_t line_len = nl ? (size_t)(nl - p) : rem;
    size_t raw_len = nl ? (line_len + 1u) : rem;
    ParsedSimpleDecl decl;
    if (is_maybe_decl_line(p, line_len) && try_extract_simple_decl(p, line_len, &decl)) {
      u32 idx = 0u;
      if (!mt_slot_push_decl(sl, &decl, &idx)) return;
      if (!mt_slot_push_rec(sl, (REC_DECL << 28) | (idx & 0x0FFFFFFFu), 0u, 0u, 0u)) return;
    } else {
      if (!mt_slot_push_rec(sl, (REC_FALLBACK << 28), (u32)pos, (u32)raw_len, 0u)) return;
    }
    pos += raw_len;
  }
}

static void* mt_parse_worker(void* arg) {
  MtPipeline* pl = (MtPipeline*)arg;
  for (;;) {
    pthread_mutex_lock(&pl->mu);
    while (!pl->abort_flag &&
           pl->next_chunk < pl->num_chunks &&
           (pl->next_chunk - pl->consumed_chunk) >= MT_RING_SIZE) {
      pthread_cond_wait(&pl->cv_free, &pl->mu);
    }
    if (pl->abort_flag || pl->next_chunk >= pl->num_chunks) {
      pthread_mutex_unlock(&pl->mu);
      return NULL;
    }
    size_t c = pl->next_chunk++;
    MtChunkSlot* sl = &pl->ring[c % MT_RING_SIZE];
    pthread_mutex_unlock(&pl->mu);

    const MtByteSlice s = pl->slices[c];
    mt_parse_chunk(sl, pl->file_base + s.start, s.end - s.start);

    pthread_mutex_lock(&pl->mu);
    sl->chunk_id = c;
    sl->ready = 1;
    if (c == pl->consumed_chunk) {
      pthread_cond_signal(&pl->cv_ready);
    }
    pthread_mutex_unlock(&pl->mu);
  }
}

/* Direct Arena Populate helpers (Stage 2a: ZERO Expr HT probes/misses!) */
static inline int c_alloc_app_noht(ParPass1* st, CExprState* cs, u32 ie, u32 fn_ie, u32 arg_ie) {
  if (__builtin_expect(fn_ie >= 33554431u || arg_ie >= 33554431u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 fn = cs->expr_map[fn_ie];
  u32 arg = cs->expr_map[arg_ie];
  if (__builtin_expect(fn == 0u || arg == 0u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 res = c_alloc_expr_id(st, cs);
  if (__builtin_expect(res == 0u, 0)) {
    return 0;
  }
  u32 h = app_hash_c(fn, arg);
  uint8_t m1 = cs->meta[fn];
  uint8_t m2 = cs->meta[arg];
  u32 l1 = m1 & 63u;
  u32 l2 = m2 & 63u;
  uint8_t* arena = cs->expr_arena;
  if (__builtin_expect((l1 == 63u) | (l2 == 63u), 0)) {
    l1 = ((const u32*)(arena + (size_t)fn * 32u))[6];
    l2 = ((const u32*)(arena + (size_t)arg * 32u))[6];
  }
  u32 lbr = (l1 >= l2) ? l1 : l2;
  uint8_t mor = (uint8_t)((m1 | m2) & 0xC0u);
  cs->meta[res] = (uint8_t)((lbr < 63u ? lbr : 63u) | mor);
  cs->hashes[res] = h;
  u32 flags = (u32)(mor >> 7);
  u32* dst = (u32*)(arena + (size_t)res * 32u);
  dst[0] = 4u;
  dst[1] = fn;
  dst[2] = arg;
  dst[3] = 0u;
  dst[4] = 0u;
  dst[5] = h;
  dst[6] = lbr;
  dst[7] = flags;
  if (mor & 0x40u) {
    cs->lp_bits[res >> 3] |= (uint8_t)(1u << (res & 7));
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline int c_alloc_binder_noht(
    ParPass1* st, CExprState* cs, u32 tag, u32 ie, u32 name_in, u32 dom_ie, u32 body_ie, u32 binfo) {
  if (__builtin_expect(name_in >= 2097152u || dom_ie >= 33554431u || body_ie >= 33554431u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  if (cs->cmd_cnt > 0u && name_in != 0u && cs->name_map[name_in] == 0u) {
    if (!c_flush_cmds(st, cs)) return 0;
  }
  u32 name = cs->name_map[name_in];
  u32 dom = cs->expr_map[dom_ie];
  u32 body = cs->expr_map[body_ie];
  if (__builtin_expect(dom == 0u || body == 0u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 res = c_alloc_expr_id(st, cs);
  if (__builtin_expect(res == 0u, 0)) {
    return 0;
  }
  u32 h = hash_mix_c(0x100u + tag, name);
  h = hash_mix_c(h, dom);
  h = hash_mix_c(h, body);
  h = hash_mix_c(h, binfo);
  uint8_t m1 = cs->meta[dom];
  uint8_t m2 = cs->meta[body];
  u32 l1 = m1 & 63u;
  u32 l2 = m2 & 63u;
  uint8_t* arena = cs->expr_arena;
  if (__builtin_expect((l1 == 63u) | (l2 == 63u), 0)) {
    l1 = ((const u32*)(arena + (size_t)dom * 32u))[6];
    l2 = ((const u32*)(arena + (size_t)body * 32u))[6];
  }
  if (l2) l2--;
  u32 lbr = (l1 >= l2) ? l1 : l2;
  uint8_t mor = (uint8_t)((m1 | m2) & 0xC0u);
  cs->meta[res] = (uint8_t)((lbr < 63u ? lbr : 63u) | mor);
  cs->hashes[res] = h;
  u32 flags = (u32)(mor >> 7);
  u32* dst = (u32*)(arena + (size_t)res * 32u);
  dst[0] = tag;
  dst[1] = name;
  dst[2] = dom;
  dst[3] = body;
  dst[4] = binfo;
  dst[5] = h;
  dst[6] = lbr;
  dst[7] = flags;
  if (mor & 0x40u) {
    cs->lp_bits[res >> 3] |= (uint8_t)(1u << (res & 7));
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline int c_alloc_const0_noht(ParPass1* st, CExprState* cs, u32 ie, u32 name_in) {
  if (__builtin_expect(name_in >= 2097152u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  if (cs->cmd_cnt > 0u && name_in != 0u && cs->name_map[name_in] == 0u) {
    if (!c_flush_cmds(st, cs)) return 0;
  }
  u32 res = c_alloc_expr_id(st, cs);
  if (__builtin_expect(res == 0u, 0)) {
    return 0;
  }
  u32 name = cs->name_map[name_in];
  u32 h = hash_mix_c(0x103u, name);
  h = hash_mix_c(h, 0u);
  cs->meta[res] = 0u;
  cs->hashes[res] = h;
  u32* dst = (u32*)(cs->expr_arena + (size_t)res * 32u);
  dst[0] = 3u;
  dst[1] = name;
  dst[2] = 0u;
  dst[3] = 0u;
  dst[4] = 0u;
  dst[5] = h;
  dst[6] = 0u;
  dst[7] = 0u;
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline int c_alloc_const_us_noht(
    ParPass1* st, CExprState* cs, u32 ie, u32 name_in, const u32* us, u32 us_len) {
  if (__builtin_expect(name_in >= 2097152u || ie >= 33554431u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  if (cs->cmd_cnt > 0u && name_in != 0u && cs->name_map[name_in] == 0u) {
    if (!c_flush_cmds(st, cs)) return 0;
  }
  u32 name = cs->name_map[name_in];
  u32 us_off = cs->aux_ptr;
  u32 next_aux = us_off + (us_len << 2);
  if (__builtin_expect(next_aux > 0x61FFFFF0u || next_aux < us_off, 0)) {
    st->err_code = 1u;
    return 0;
  }
  u32* aux_dst = (u32*)(cs->mem + us_off);
  const u32* lmap = cs->lvl_map;
  const uint8_t* lhp = cs->lvl_has_lp;
  u32 h = hash_mix_c(0x103u, name);
  h = hash_mix_c(h, us_len);
  u32 has_p = 0u;
  for (u32 k = 0; k < us_len; ++k) {
    u32 raw_lv = us[k];
    if (__builtin_expect(raw_lv >= 1048576u, 0)) {
      st->err_code = 12u;
      return 0;
    }
    u32 lv = lmap[raw_lv];
    aux_dst[k] = lv;
    has_p |= lhp[lv];
    h = hash_mix_c(h, lv);
  }
  u32 res = c_alloc_expr_id(st, cs);
  if (__builtin_expect(res == 0u, 0)) {
    return 0;
  }
  cs->aux_ptr = next_aux;
  cs->meta[res] = has_p ? 0x40u : 0u;
  cs->hashes[res] = h;
  u32* dst = (u32*)(cs->expr_arena + (size_t)res * 32u);
  dst[0] = 3u;
  dst[1] = name;
  dst[2] = us_off;
  dst[3] = us_len;
  dst[4] = 0u;
  dst[5] = h;
  dst[6] = 0u;
  dst[7] = 0u;
  if (has_p) {
    cs->lp_bits[res >> 3] |= (uint8_t)(1u << (res & 7));
  }
  cs->expr_map[ie] = res;
  if (ie > cs->max_ie) cs->max_ie = ie;
  cs->dirty = 1;
  return 1;
}

static inline u32 c_str_hash_bytes(const uint8_t* s, u32 len) {
  u32 h = (0x811C9DC5u ^ len) * 0x01000193u;
  for (u32 i = 0; i < len; ++i) {
    h = (h ^ (u32)s[i]) * 0x01000193u;
  }
  return h;
}

static inline int c_intern_name_str(
    ParPass1* st, CExprState* cs, u32 in_id, u32 pre_in, const uint8_t* s, u32 slen) {
  if (__builtin_expect(in_id >= 2097152u || pre_in >= 2097152u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 parent = cs->name_map[pre_in];
  u32 sh = c_str_hash_bytes(s, slen);
  u32 h = hash_mix_c(hash_mix_c(1u, parent), sh);
  u32 mask = cs->name_ht_mask;
  u32 slot = h & mask;
  if (__builtin_expect(slot == 0x3FFFFFu, 0)) slot = 0u;

  u32* ht = cs->name_ht;
  uint8_t* narena = cs->name_arena;
  uint8_t* mem = cs->mem;
  u32 res;
  for (;;) {
    u32 cur = ht[slot];
    if (cur == 0u) {
      if (__builtin_expect(cs->name_cnt >= 2097150u, 0)) {
        st->err_code = 1u;
        return 0;
      }
      u32 ptr = cs->str_ptr;
      u32 aligned = (slen + 3u) & ~3u;
      u32 next = ptr + 4u + aligned;
      if (__builtin_expect(next > 0x01FFFFF0u, 0)) {
        st->err_code = 1u;
        return 0;
      }
      write_u32_le(mem + ptr, slen);
      memcpy(mem + ptr + 4u, s, slen);
      cs->str_ptr = next;

      res = cs->name_cnt++;
      u32* ndst = (u32*)(narena + (size_t)res * 16u);
      ndst[0] = 1u;
      ndst[1] = parent;
      ndst[2] = ptr;
      ndst[3] = h;
      if (__builtin_expect((cs->name_cnt << 1) >= mask && mask < 0x3FFFFFu, 0)) {
        cs->dirty = 1;
        c_sync_state(st, cs);
        w2c_lean__kernel__wasi_par_rehash_name_ht(st->inst);
        c_reload_state(st, cs);
      } else {
        ht[slot] = res;
      }
      break;
    }
    const u32* node = (const u32*)(narena + (size_t)cur * 16u);
    if (node[0] == 1u && node[1] == parent) {
      u32 soff = node[2];
      if (read_u32_le(mem + soff) == slen && memcmp(mem + soff + 4u, s, slen) == 0) {
        res = cur;
        break;
      }
    }
    slot = (slot + 1u) & mask;
    if (__builtin_expect(slot == 0x3FFFFFu, 0)) slot = 0u;
  }
  cs->name_map[in_id] = res;
  cs->dirty = 1;
  return 1;
}

static inline int c_intern_name_num(
    ParPass1* st, CExprState* cs, u32 in_id, u32 pre_in, u32 num) {
  if (__builtin_expect(in_id >= 2097152u || pre_in >= 2097152u, 0)) {
    st->err_code = 12u;
    return 0;
  }
  u32 parent = cs->name_map[pre_in];
  u32 h = hash_mix_c(hash_mix_c(2u, parent), num);
  u32 mask = cs->name_ht_mask;
  u32 slot = h & mask;
  if (__builtin_expect(slot == 0x3FFFFFu, 0)) slot = 0u;

  u32* ht = cs->name_ht;
  uint8_t* narena = cs->name_arena;
  u32 res;
  for (;;) {
    u32 cur = ht[slot];
    if (cur == 0u) {
      if (__builtin_expect(cs->name_cnt >= 2097150u, 0)) {
        st->err_code = 1u;
        return 0;
      }
      res = cs->name_cnt++;
      u32* ndst = (u32*)(narena + (size_t)res * 16u);
      ndst[0] = 2u;
      ndst[1] = parent;
      ndst[2] = num;
      ndst[3] = h;
      if (__builtin_expect((cs->name_cnt << 1) >= mask && mask < 0x3FFFFFu, 0)) {
        cs->dirty = 1;
        c_sync_state(st, cs);
        w2c_lean__kernel__wasi_par_rehash_name_ht(st->inst);
        c_reload_state(st, cs);
      } else {
        ht[slot] = res;
      }
      break;
    }
    const u32* node = (const u32*)(narena + (size_t)cur * 16u);
    if (node[0] == 2u && node[1] == parent && node[2] == num) {
      res = cur;
      break;
    }
    slot = (slot + 1u) & mask;
    if (__builtin_expect(slot == 0x3FFFFFu, 0)) slot = 0u;
  }
  cs->name_map[in_id] = res;
  cs->dirty = 1;
  return 1;
}

static int mt_merge_chunk(ParPass1* st, CExprState* cs, const MtChunkSlot* sl) {
  if (sl->oom) {
    st->err_code = 1u;
    return 0;
  }
  const MtChunkRec* recs = sl->recs;
  const size_t n = sl->len;
  const uint8_t* chunk_base = sl->chunk_base;
  uint8_t* wbuf = cs->mem + LINE_BUF_BASE;
  u32* emap = cs->expr_map;

  for (size_t i = 0; i < n; ++i) {
    if (i + 8u < n) {
      const MtChunkRec* pf = &recs[i + 8u];
      if ((pf->w0 >> 28) == REC_APP) {
        if (pf->w1 < 33554431u) __builtin_prefetch(emap + pf->w1, 0, 1);
        if (pf->w2 < 33554431u) __builtin_prefetch(emap + pf->w2, 0, 1);
      }
    }
    const MtChunkRec r = recs[i];
    u32 tag = r.w0 >> 28;
    u32 id = r.w0 & 0x0FFFFFFFu;

    if (__builtin_expect(tag == REC_APP, 1)) {
      if (!c_alloc_app_noht(st, cs, id, r.w1, r.w2)) return 0;
    } else if (tag == REC_LAM) {
      if (!c_alloc_binder_noht(st, cs, 5u, id, r.w1 & 0x1FFFFFFFu, r.w2, r.w3, r.w1 >> 29)) return 0;
    } else if (tag == REC_FORALL) {
      if (!c_alloc_binder_noht(st, cs, 6u, id, r.w1 & 0x1FFFFFFFu, r.w2, r.w3, r.w1 >> 29)) return 0;
    } else if (tag == REC_CONST0) {
      if (!c_alloc_const0_noht(st, cs, id, r.w1)) return 0;
    } else if (tag == REC_IN_STR) {
      if (!c_intern_name_str(st, cs, id, r.w1, chunk_base + r.w2, r.w3)) return 0;
    } else if (tag == REC_IN_NUM) {
      if (!c_intern_name_num(st, cs, id, r.w1, r.w2)) return 0;
    } else if (tag == REC_CONST_US) {
      if (!c_alloc_const_us_noht(st, cs, id, r.w1, sl->extra + r.w2, r.w3)) return 0;
    } else if (tag == REC_DECL) {
      c_sync_state(st, cs);
      if (!par_register_parsed(st, &sl->decls[id])) return 0;
      c_reload_state(st, cs);
    } else {
      /* REC_FALLBACK */
      c_sync_state(st, cs);
      const uint8_t* raw = chunk_base + r.w1;
      u32 raw_len = r.w2;
      if (raw_len == 0u) continue;
      if (raw_len + 1u > READ_BUF_CAP) {
        st->err_code = 1u;
        return 0;
      }
      memcpy(wbuf, raw, raw_len);
      if (wbuf[raw_len - 1u] != '\n') {
        wbuf[raw_len++] = '\n';
      }
      if (!par_flush_inplace(st, 0u, raw_len)) return 0;
      c_reload_state(st, cs);
    }
  }
  return 1;
}

/* Stage 2b: Parallel 4t Lock-Free Sharded Expr HT Build */
typedef struct {
  u32 h;
  u32 id;
} HtOverflow;

typedef struct {
  u32* ht;
  const u32* hashes;
  u32 expr_cnt;
  u32 ht_mask;
  u32 shard_id;
  u32 shard_shift;
  u32 shard_start;
  u32 shard_end;
  HtOverflow* ovf;
  size_t ovf_len;
  size_t ovf_cap;
  int oom;
} HtShardArg;

static inline void ht_shard_push_ovf(HtShardArg* a, u32 h, u32 id) {
  if (__builtin_expect(a->ovf_len == a->ovf_cap, 0)) {
    size_t ncap = a->ovf_cap ? (a->ovf_cap * 2u) : 256u;
    HtOverflow* nbuf = (HtOverflow*)realloc(a->ovf, ncap * sizeof(HtOverflow));
    if (!nbuf) {
      a->oom = 1;
      return;
    }
    a->ovf = nbuf;
    a->ovf_cap = ncap;
  }
  a->ovf[a->ovf_len].h = h;
  a->ovf[a->ovf_len].id = id;
  a->ovf_len++;
}

static void* mt_ht_shard_worker(void* arg) {
  HtShardArg* a = (HtShardArg*)arg;
  u32* ht = a->ht;
  const u32* hashes = a->hashes;
  const u32 cnt = a->expr_cnt;
  const u32 mask = a->ht_mask;
  const u32 sid = a->shard_id;
  const u32 sshift = a->shard_shift;
  const u32 send = a->shard_end;

  /* Parallel clear of this shard's HT range (preserves canary at 0x3FFFFFF) */
  memset(ht + a->shard_start, 0, (size_t)(send - a->shard_start) * sizeof(u32));

  /* 16-deep prefetch ring for shard-matching entries */
  u32 pf_h[16];
  u32 pf_id[16];
  u32 pf_cnt = 0u;

  for (u32 id = 1u; id < cnt; ++id) {
    if (__builtin_expect(id == EXPR_SEG0_MAX, 0)) {
      id = EXPR_SEG1_BASE;
      if (id >= cnt) break;
    }
    u32 h = hashes[id];
    u32 slot = h & mask;
    if ((slot >> sshift) != sid) continue;

    __builtin_prefetch(ht + slot, 1, 1);
    u32 idx = pf_cnt & 15u;
    if (pf_cnt >= 16u) {
      u32 oh = pf_h[idx];
      u32 oid = pf_id[idx];
      u32 oslot = oh & mask;
      if (__builtin_expect(oslot == 0x3FFFFFFu, 0)) {
        ht_shard_push_ovf(a, oh, oid);
      } else {
        u32 htag = oh & 0xFC000000u;
        while (oslot < send && ht[oslot] != 0u) oslot++;
        if (__builtin_expect(oslot < send, 1)) {
          ht[oslot] = htag | oid;
        } else {
          ht_shard_push_ovf(a, oh, oid);
        }
      }
    }
    pf_h[idx] = h;
    pf_id[idx] = id;
    pf_cnt++;
  }

  /* Drain remaining entries in prefetch ring */
  u32 start = (pf_cnt >= 16u) ? (pf_cnt - 16u) : 0u;
  for (u32 k = start; k < pf_cnt; ++k) {
    u32 idx = k & 15u;
    u32 oh = pf_h[idx];
    u32 oid = pf_id[idx];
    u32 oslot = oh & mask;
    if (__builtin_expect(oslot == 0x3FFFFFFu, 0)) {
      ht_shard_push_ovf(a, oh, oid);
    } else {
      u32 htag = oh & 0xFC000000u;
      while (oslot < send && ht[oslot] != 0u) oslot++;
      if (__builtin_expect(oslot < send, 1)) {
        ht[oslot] = htag | oid;
      } else {
        ht_shard_push_ovf(a, oh, oid);
      }
    }
  }
  return NULL;
}

static int mt_build_expr_ht_sharded(ParPass1* st, CExprState* cs, int jobs) {
  u32 cnt = cs->expr_cnt;
  if (cnt <= 1u) return 1;

  u32 live_cnt = c_expr_live_count(cnt);
  u32 mask = 0x3FFFFu;
  while (mask < 0x3FFFFFFu && (mask - (mask >> 2)) <= live_cnt) {
    mask = (mask << 1) | 1u;
  }
  w2c_lean__kernel__wasi_par_set_expr_ht_mask(st->inst, mask);
  cs->ht_mask = mask;

  int n_shards = (jobs >= 8) ? 8 : ((jobs >= 4) ? 4 : 2);
  u32 total_slots = mask + 1u;
  u32 shard_slots = total_slots / (u32)n_shards;
  u32 shard_shift = (u32)__builtin_ctz(shard_slots);

  HtShardArg args[8];
  pthread_t tids[8];
  memset(args, 0, sizeof(args));

  for (int s = 0; s < n_shards; ++s) {
    args[s].ht = cs->expr_ht;
    args[s].hashes = cs->hashes;
    args[s].expr_cnt = cnt;
    args[s].ht_mask = mask;
    args[s].shard_id = (u32)s;
    args[s].shard_shift = shard_shift;
    args[s].shard_start = (u32)s * shard_slots;
    args[s].shard_end = (s == n_shards - 1 && mask == 0x3FFFFFFu)
                            ? 0x3FFFFFFu
                            : ((u32)(s + 1) * shard_slots);
  }

  for (int s = 1; s < n_shards; ++s) {
    pthread_create(&tids[s], NULL, mt_ht_shard_worker, &args[s]);
  }
  mt_ht_shard_worker(&args[0]);
  for (int s = 1; s < n_shards; ++s) {
    pthread_join(tids[s], NULL);
  }

  /* Insert tiny shard-boundary overflow lists with standard global wrap */
  u32* ht = cs->expr_ht;
  int ok = 1;
  for (int s = 0; s < n_shards; ++s) {
    if (args[s].oom) ok = 0;
    for (size_t k = 0; k < args[s].ovf_len; ++k) {
      u32 h = args[s].ovf[k].h;
      u32 id = args[s].ovf[k].id;
      u32 slot = h & mask;
      if (slot == 0x3FFFFFFu) slot = 0u;
      u32 htag = h & 0xFC000000u;
      while (ht[slot] != 0u) {
        slot = (slot + 1u) & mask;
        if (slot == 0x3FFFFFFu) slot = 0u;
      }
      ht[slot] = htag | id;
    }
    free(args[s].ovf);
  }
  if (!ok) {
    st->err_code = 1u;
    return 0;
  }
  return 1;
}

typedef struct {
  uint8_t* mem;
  u32 expr_cnt;
  u32 name_cnt;
  u32 decl_cnt;
  u32* deferred_items;
  size_t n_decls;
} PrecheckArg;

static void* c_precheck_thread(void* arg);

static int par_pass1_mt(ParPass1* st, const uint8_t* data, size_t file_size, int jobs) {
  if (file_size == 0u) return 1;

  CExprState cs;
  memset(&cs, 0, sizeof(cs));
  cs.mem = st->mem->data;
  cs.expr_map = (u32*)(cs.mem + 0x54000000u);
  cs.name_map = (u32*)(cs.mem + 0x3C000000u);
  cs.lvl_map = (u32*)(cs.mem + 0x3C800000u);
  cs.expr_ht = (u32*)(cs.mem + 0x44000000u);
  cs.name_ht = (u32*)(cs.mem + 0x04000000u);
  cs.name_arena = cs.mem + 0x02000000u;
  cs.expr_arena = cs.mem + 0x06800000u;
  cs.lp_bits = cs.mem + LP_BITS_BASE;
  cs.lvl_has_lp = cs.mem + 0x37400000u;
  cs.meta = (uint8_t*)malloc((size_t)EXPR_SEG1_MAX);
  cs.hashes = (u32*)malloc((size_t)EXPR_SEG1_MAX * sizeof(u32));
  if (!cs.meta || !cs.hashes) {
    free(cs.meta);
    free(cs.hashes);
    st->err_code = 1u;
    return 0;
  }
  cs.meta[0] = 0u;
  cs.hashes[0] = 0u;
  cs.meta_synced_cnt = 1u;
  cs.stats_hits = (u32*)(cs.mem + 0x10u);
  cs.stats_misses = (u32*)(cs.mem + 0x14u);
  cs.cmds = (u32*)(cs.mem + BATCH_CMD_BASE);
  c_reload_state(st, &cs);

  /* Split mmap'd file into ~4 MiB newline-aligned slices */
  size_t max_slices = (file_size / MT_CHUNK_BYTES) + 4u;
  MtByteSlice* slices = (MtByteSlice*)malloc(max_slices * sizeof(MtByteSlice));
  if (!slices) {
    free(cs.meta);
    free(cs.hashes);
    st->err_code = 1u;
    return 0;
  }
  size_t num_chunks = 0;
  size_t off = 0;
  while (off < file_size) {
    size_t target = off + MT_CHUNK_BYTES;
    size_t end;
    if (target >= file_size) {
      end = file_size;
    } else {
      const uint8_t* nl = (const uint8_t*)memchr(data + target, '\n', file_size - target);
      end = nl ? (size_t)(nl - data) + 1u : file_size;
    }
    if (num_chunks == max_slices) {
      max_slices *= 2u;
      MtByteSlice* ns = (MtByteSlice*)realloc(slices, max_slices * sizeof(MtByteSlice));
      if (!ns) {
        free(slices);
        free(cs.meta);
        free(cs.hashes);
        st->err_code = 1u;
        return 0;
      }
      slices = ns;
    }
    slices[num_chunks].start = off;
    slices[num_chunks].end = end;
    num_chunks++;
    off = end;
  }

  MtPipeline pl;
  memset(&pl, 0, sizeof(pl));
  pl.file_base = data;
  pl.slices = slices;
  pl.num_chunks = num_chunks;
  pthread_mutex_init(&pl.mu, NULL);
  pthread_cond_init(&pl.cv_free, NULL);
  pthread_cond_init(&pl.cv_ready, NULL);

  int n_parse = (jobs > 1) ? (jobs - 1) : 1;
  if (n_parse > 4) n_parse = 4;
  if ((size_t)n_parse > num_chunks) n_parse = (int)num_chunks;

  pthread_t tids[MAX_JOBS];
  for (int i = 0; i < n_parse; ++i) {
    pthread_create(&tids[i], NULL, mt_parse_worker, &pl);
  }

  int ok = 1;
  for (size_t c = 0; c < num_chunks; ++c) {
    MtChunkSlot* sl = &pl.ring[c % MT_RING_SIZE];
    pthread_mutex_lock(&pl.mu);
    while (!sl->ready) {
      pthread_cond_wait(&pl.cv_ready, &pl.mu);
    }
    pthread_mutex_unlock(&pl.mu);

    if (!mt_merge_chunk(st, &cs, sl)) {
      ok = 0;
      pthread_mutex_lock(&pl.mu);
      pl.abort_flag = 1;
      pthread_cond_broadcast(&pl.cv_free);
      pthread_mutex_unlock(&pl.mu);
      break;
    }

    pthread_mutex_lock(&pl.mu);
    sl->ready = 0;
    pl.consumed_chunk = c + 1u;
    pthread_cond_broadcast(&pl.cv_free);
    pthread_mutex_unlock(&pl.mu);
  }

  for (int i = 0; i < n_parse; ++i) {
    pthread_join(tids[i], NULL);
  }
  for (size_t i = 0; i < MT_RING_SIZE; ++i) {
    free(pl.ring[i].recs);
    free(pl.ring[i].extra);
    free(pl.ring[i].decls);
  }
  pthread_cond_destroy(&pl.cv_ready);
  pthread_cond_destroy(&pl.cv_free);
  pthread_mutex_destroy(&pl.mu);
  free(slices);

  if (ok) {
    if (!c_flush_cmds(st, &cs)) {
      ok = 0;
    } else {
      c_sync_state(st, &cs);
      c_reload_state(st, &cs);
      uint64_t ht_t0 = st->prof ? monotonic_ns() : 0u;
      /* Overlap O(1) decl-acyclicity precheck with parallel Expr HT build (100% disjoint memory!) */
      PrecheckArg pa;
      pthread_t pre_tid;
      int pre_started = 0;
      if (st->deferred.len >= 256u && cs.expr_cnt > 1u) {
        pa.mem = cs.mem;
        pa.expr_cnt = cs.expr_cnt;
        pa.name_cnt = cs.name_cnt;
        pa.decl_cnt = w2c_lean__kernel__wasi_par_get_decl_cnt(st->inst);
        pa.deferred_items = st->deferred.items;
        pa.n_decls = st->deferred.len;
        if (pthread_create(&pre_tid, NULL, c_precheck_thread, &pa) == 0) {
          pre_started = 1;
        }
      }
      if (!mt_build_expr_ht_sharded(st, &cs, jobs)) {
        ok = 0;
      }
      if (pre_started) {
        pthread_join(pre_tid, NULL);
      }
      if (st->prof) {
        st->ns_ht_build = monotonic_ns() - ht_t0;
      }
    }
  }

  free(cs.meta);
  free(cs.hashes);
  return ok;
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

static void c_precheck_decls_lt_raw(
    uint8_t* mem,
    u32 expr_cnt,
    u32 name_cnt,
    u32 decl_cnt,
    u32* deferred_items,
    size_t n_decls) {
  if (n_decls < 256u || expr_cnt <= 1u || name_cnt <= 1u || decl_cnt <= 1u) return;

  u32* name_to_decl = (u32*)calloc((size_t)name_cnt, sizeof(u32));
  /* Single packed u32 array: bits 0..19 = max_dep (0xFFFFF sentinel), bits 20..31 = 11-bit lp_mask + bit31 ovf */
  u32* dep_lp = (u32*)malloc((size_t)EXPR_SEG1_MAX * sizeof(u32));
  if (!name_to_decl || !dep_lp) {
    free(name_to_decl);
    free(dep_lp);
    return;
  }

  /* Build 11-bit Level.Param bitmask table (shifted to bits 20..31) across all levels in 0x05000000 */
  const u32* lvl_arena = (const u32*)(mem + 0x05000000u);
  u32 level_cnt = 1u;
  while (level_cnt < 1048574u && lvl_arena[(size_t)level_cnt * 4u + 3u] != 0u) {
    level_cnt++;
  }
  u32 lp_names[11];
  u32 n_lp = 0u;
  u32* lvl_lm = (u32*)calloc((size_t)level_cnt, sizeof(u32));
  if (lvl_lm) {
    for (u32 l = 1u; l < level_cnt; ++l) {
      const u32* ln = lvl_arena + (size_t)l * 4u;
      u32 tag = ln[0];
      if (tag == 1u) {
        u32 a = ln[1];
        lvl_lm[l] = (a < l) ? lvl_lm[a] : 0x80000000u;
      } else if (tag == 2u || tag == 3u) {
        u32 a = ln[1], b = ln[2];
        lvl_lm[l] = (a < l && b < l) ? (lvl_lm[a] | lvl_lm[b]) : 0x80000000u;
      } else if (tag == 4u) {
        u32 nm = ln[1];
        u32 bit = 0x80000000u;
        for (u32 k = 0u; k < n_lp; ++k) {
          if (lp_names[k] == nm) { bit = 1u << (20u + k); break; }
        }
        if (bit == 0x80000000u && n_lp < 11u) {
          lp_names[n_lp] = nm;
          bit = 1u << (20u + n_lp);
          n_lp++;
        }
        lvl_lm[l] = bit;
      }
    }
  }

  const uint8_t* decl_arena = mem + 0x32800000u;
  const uint8_t* name_arena = mem + 0x02000000u;
  u32 nat_d = 0u;
  u32 str_d = 0u;
  for (u32 d = 1u; d < decl_cnt; ++d) {
    const u32* dn = (const u32*)(decl_arena + (size_t)d * 64u);
    u32 nm = dn[1];
    if (nm < name_cnt) {
      name_to_decl[nm] = d;
      if (nat_d == 0u || str_d == 0u) {
        const u32* nn = (const u32*)(name_arena + (size_t)nm * 16u);
        if (nn[0] == 1u && nn[1] == 0u) {
          u32 soff = nn[2];
          u32 slen = read_u32_le(mem + soff);
          if (slen == 3u && memcmp(mem + soff + 4u, "Nat", 3) == 0) nat_d = d;
          else if (slen == 6u && memcmp(mem + soff + 4u, "String", 6) == 0) str_d = d;
        }
      }
    }
  }

  dep_lp[0] = 0u;
  const uint8_t* expr_arena = mem + 0x06800000u;
  const uint8_t* lp_bits = mem + LP_BITS_BASE;
  for (u32 id = 1u; id < expr_cnt; ++id) {
    if (__builtin_expect(id == EXPR_SEG0_MAX, 0)) {
      id = EXPR_SEG1_BASE;
      if (id >= expr_cnt) break;
    }
    const u32* e = (const u32*)(expr_arena + (size_t)id * 32u);
    u32 tag = e[0];
    u32 m;
    u32 lm = 0u;
    if (__builtin_expect(tag == 4u, 1)) {
      u32 a = e[1], b = e[2];
      if (__builtin_expect(a < id && b < id, 1)) {
        u32 va = dep_lp[a], vb = dep_lp[b];
        u32 ma = va & 0xFFFFFu, mb = vb & 0xFFFFFu;
        m = (ma >= mb) ? ma : mb;
        lm = (va | vb) & 0xFFF00000u;
      } else {
        m = 0xFFFFFu;
        lm = 0x80000000u;
      }
    } else if (tag == 5u || tag == 6u) {
      u32 b = e[2], c = e[3];
      if (__builtin_expect(b < id && c < id, 1)) {
        u32 vb = dep_lp[b], vc = dep_lp[c];
        u32 mb = vb & 0xFFFFFu, mc = vc & 0xFFFFFu;
        m = (mb >= mc) ? mb : mc;
        lm = (vb | vc) & 0xFFF00000u;
      } else {
        m = 0xFFFFFu;
        lm = 0x80000000u;
      }
    } else if (tag == 3u) {
      u32 nm = e[1];
      u32 d = (nm < name_cnt) ? name_to_decl[nm] : 0u;
      m = (d && d < 0xFFFFFu) ? d : 0xFFFFFu;
      if (((lp_bits[id >> 3] >> (id & 7u)) & 1) != 0) {
        if (lvl_lm) {
          u32 loff = e[2], llen = e[3];
          const u32* ls = (const u32*)(mem + loff);
          for (u32 k = 0u; k < llen; ++k) {
            u32 lv = ls[k];
            lm |= (lv < level_cnt) ? lvl_lm[lv] : 0x80000000u;
          }
        } else {
          lm = 0x80000000u;
        }
      }
    } else if (tag <= 2u) {
      m = 0u;
      if (tag == 2u && (((lp_bits[id >> 3] >> (id & 7u)) & 1) != 0)) {
        u32 lv = e[1];
        lm = (lvl_lm && lv < level_cnt) ? lvl_lm[lv] : 0x80000000u;
      }
    } else if (tag == 7u) {
      u32 b = e[2], c = e[3], d = e[4];
      if (b < id && c < id && d < id) {
        u32 vb = dep_lp[b], vc = dep_lp[c], vd = dep_lp[d];
        u32 mb = vb & 0xFFFFFu, mc = vc & 0xFFFFFu, md = vd & 0xFFFFFu;
        m = (mb >= mc) ? mb : mc;
        if (md > m) m = md;
        lm = (vb | vc | vd) & 0xFFF00000u;
      } else {
        m = 0xFFFFFu;
        lm = 0x80000000u;
      }
    } else if (tag == 8u) {
      m = (nat_d && nat_d < 0xFFFFFu) ? nat_d : 0xFFFFFu;
    } else if (tag == 9u) {
      m = (str_d && str_d < 0xFFFFFu) ? str_d : 0xFFFFFu;
    } else if (tag == 10u) {
      u32 nm = e[1], c = e[3];
      u32 d = (nm < name_cnt) ? name_to_decl[nm] : 0u;
      if (d && d < 0xFFFFFu && c < id) {
        u32 vc = dep_lp[c];
        u32 mc = vc & 0xFFFFFu;
        m = (d >= mc) ? d : mc;
        lm = vc & 0xFFF00000u;
      } else {
        m = 0xFFFFFu;
        lm = 0x80000000u;
      }
    } else if (tag == 11u) {
      u32 a = e[1];
      if (a < id) {
        u32 va = dep_lp[a];
        m = va & 0xFFFFFu;
        lm = va & 0xFFF00000u;
      } else {
        m = 0xFFFFFu;
        lm = 0x80000000u;
      }
    } else {
      m = 0xFFFFFu;
      lm = 0x80000000u;
    }
    dep_lp[id] = m | lm;
  }

  for (size_t i = 0; i < n_decls; ++i) {
    u32 did = deferred_items[i];
    const u32* dn = (const u32*)(decl_arena + (size_t)did * 64u);
    u32 kind = dn[0];
    u32 ty = dn[4], val = dn[5];
    u32 flags = 0u;
    if (ty < expr_cnt && val < expr_cnt) {
      u32 vty = dep_lp[ty], vval = dep_lp[val];
      if (kind != 2u && (vty & 0xFFFFFu) < did && (vval & 0xFFFFFu) < did) {
        flags |= 0x80000000u; /* skip_decls_lt */
      }
      if (lvl_lm) {
        u32 need = (vty | vval) & 0xFFF00000u;
        if ((need & 0x80000000u) == 0u) {
          if (need == 0u) {
            flags |= 0x40000000u; /* skip_lparams_ok */
          } else {
            u32 lp_off = dn[2], lp_len = dn[3];
            u32 allow = 0u;
            const u32* lps = (const u32*)(mem + lp_off);
            for (u32 j = 0u; j < lp_len; ++j) {
              u32 pnm = lps[j];
              for (u32 k = 0u; k < n_lp; ++k) {
                if (lp_names[k] == pnm) { allow |= (1u << (20u + k)); break; }
              }
            }
            if ((need & ~allow) == 0u) {
              flags |= 0x40000000u; /* skip_lparams_ok */
            }
          }
        }
      }
    }
    deferred_items[i] = did | flags;
  }

  free(lvl_lm);
  free(name_to_decl);
  free(dep_lp);
}

static void* c_precheck_thread(void* arg) {
  PrecheckArg* a = (PrecheckArg*)arg;
  c_precheck_decls_lt_raw(a->mem, a->expr_cnt, a->name_cnt, a->decl_cnt, a->deferred_items, a->n_decls);
  return NULL;
}

static void c_precheck_decls_lt(
    w2c_lean__kernel__wasi* inst,
    uint8_t* mem,
    u32 expr_cnt,
    u32* deferred_items,
    size_t n_decls) {
  if (n_decls < 256u || expr_cnt <= 1u) return;
  w2c_lean__kernel__wasi_par_get_c_state(inst, C_STATE_HDR_BASE);
  u32 name_cnt = read_u32_le(mem + C_STATE_HDR_BASE + 16u);
  u32 decl_cnt = w2c_lean__kernel__wasi_par_get_decl_cnt(inst);
  c_precheck_decls_lt_raw(mem, expr_cnt, name_cnt, decl_cnt, deferred_items, n_decls);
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
      /* Schedule chunks from the end (heaviest Mathlib/target decls first)
       * while iterating forward within each chunk for cache locality. */
      size_t rbase = n_decls - end;
      size_t rend = n_decls - base;
      for (size_t i = rbase; i < rend; ++i) {
        uint64_t dt0 = prof ? monotonic_ns() : 0u;
        u32 raw_id = decls[i];
        u32 did = raw_id & 0x3FFFFFFFu;
        u32 ok = w2c_lean__kernel__wasi_par_verify_decl_ex(inst, did, raw_id >> 30);
        if (prof) {
          uint64_t dt = monotonic_ns() - dt0;
          if (dt > max_decl_ns) {
            max_decl_ns = dt;
            max_decl_id = did;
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
        u32 raw_id = decls[i];
        if (!w2c_lean__kernel__wasi_par_verify_decl_ex(inst, raw_id & 0x3FFFFFFFu, raw_id >> 30)) {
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
            "  worker[%d]: wall=%llums cpu=%llums decls=%zu max_decl=%llums(id=%u) minflt=%ld exprs=%u\n",
            rank, (unsigned long long)w_wall, (unsigned long long)w_cpu, done,
            (unsigned long long)(max_decl_ns / 1000000ULL), max_decl_id,
            ru1.ru_minflt - ru0.ru_minflt,
            w2c_lean__kernel__wasi_expr_mark(inst));
  }
  return 0u;
}

static int run_parallel(w2c_lean__kernel__wasi* inst, wasm_rt_memory_t* mem, int jobs) {
  uint64_t start_ns = monotonic_ns();
  const char* prof_env = getenv("LEAN_PAR_PROF");
  int prof = (prof_env != NULL && prof_env[0] != '\0' && prof_env[0] != '0');

  w2c_lean__kernel__wasi_kernel_init(inst);
  w2c_lean__kernel__wasi_ndj_stream_init(inst);

  /* Pre-size Expr/Name HTs from stdin file size & detect mmap-eligible regular files */
  void* mapped_file = NULL;
  size_t mapped_len = 0;
  size_t mapped_off = 0;
  {
    const char* force_mt = getenv("LEAN_PAR_MT_P1");
    int force_mt_on = (force_mt != NULL && force_mt[0] != '\0' && force_mt[0] != '0');
    struct stat sb;
    if (fstat(STDIN_FILENO, &sb) == 0 && S_ISREG(sb.st_mode) && sb.st_size > 0) {
      if (sb.st_size > 16 * 1024 * 1024) {
        uint64_t est_exprs = (uint64_t)sb.st_size / 50ULL;
        u32 expr_mask = 0x3FFFFu;
        while (expr_mask < 0x3FFFFFFu && (uint64_t)(expr_mask - (expr_mask >> 2)) <= est_exprs) {
          expr_mask = (expr_mask << 1) | 1u;
        }
        uint64_t est_names = (uint64_t)sb.st_size / 500ULL;
        u32 name_mask = 0xFFFFu;
        while (name_mask < 0x3FFFFFu && (uint64_t)(name_mask >> 1) <= est_names) {
          name_mask = (name_mask << 1) | 1u;
        }
        w2c_lean__kernel__wasi_par_presize_hts(inst, expr_mask, name_mask);
      }
      if (sb.st_size > 16 * 1024 * 1024 || force_mt_on) {
        off_t cur = lseek(STDIN_FILENO, 0, SEEK_CUR);
        if (cur >= 0 && cur <= sb.st_size) {
          void* m = mmap(NULL, (size_t)sb.st_size, PROT_READ, MAP_PRIVATE, STDIN_FILENO, 0);
          if (m != MAP_FAILED) {
#if defined(MADV_SEQUENTIAL)
            (void)madvise(m, (size_t)sb.st_size, MADV_SEQUENTIAL);
#endif
            mapped_file = m;
            mapped_len = (size_t)sb.st_size;
            mapped_off = (size_t)cur;
          }
        }
      }
    }
  }

  ParPass1 st;
  memset(&st, 0, sizeof(st));
  st.inst = inst;
  st.mem = mem;
  st.prof = prof;

  /* Pass 1: pipelined multi-threaded SSE2 mmap ingestion (>16 MiB) or streaming direct-C read() */
  int ok;
  if (mapped_file) {
    ok = par_pass1_mt(&st, (const uint8_t*)mapped_file + mapped_off, mapped_len - mapped_off, jobs);
    munmap(mapped_file, mapped_len);
  } else {
    ok = par_pass1_direct(&st);
  }

  if (!ok) {
    fprintf(stderr, "ERR %u\n", st.err_code ? st.err_code : 1u);
    free(st.deferred.items);
    return 1;
  }

  uint64_t p1_end_ns = monotonic_ns();

  /* Record Expr arena high-water mark so Phase 2 workers reclaim cleanly without thrashing caches */
  u32 p1_exprs = w2c_lean__kernel__wasi_expr_mark(inst);
  u32 p1_aux = w2c_lean__kernel__wasi_aux_mark(inst);
  if (!mapped_file) {
    c_precheck_decls_lt(inst, mem->data, p1_exprs, st.deferred.items, st.deferred.len);
  }
  w2c_lean__kernel__wasi_par_set_phase2_base(inst);
#if defined(MADV_NOHUGEPAGE)
  /* Avoid 2 MiB COW page-fault storms when fork() workers write to private caches (0x35000000..0x3BFFFFFF) */
  (void)madvise(mem->data + 0x35000000u, 0x07000000u, MADV_NOHUGEPAGE);
#endif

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
        if (prof && WIFSIGNALED(status)) {
          fprintf(stderr, "  worker_pid=%d killed by signal %d\n", (int)pids[i], WTERMSIG(status));
        }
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
            "PROF total=%ums p1=%llums (batch=%llums reg=%llums ht=%llums [def=%zu thm=%zu opaque=%zu] p1_exprs=%u p1_aux=0x%x) p2=%llums\n",
            elapsed_ms, (unsigned long long)p1_ms,
            (unsigned long long)(st.ns_batch / 1000000ULL),
            (unsigned long long)(st.ns_reg / 1000000ULL),
            (unsigned long long)(st.ns_ht_build / 1000000ULL),
            st.cnt_def, st.cnt_thm, st.cnt_opaque, p1_exprs, p1_aux,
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
