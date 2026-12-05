#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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

int main(void) {
  wasm_rt_init();

  struct w2c_wasi__snapshot__preview1 wasi;
  wasi.mem = NULL;

  w2c_lean__kernel__wasi inst;
  wasm2c_lean__kernel__wasi_instantiate(&inst, &wasi);
  wasi.mem = w2c_lean__kernel__wasi_memory(&inst);

  w2c_lean__kernel__wasi_0x5Fstart(&inst);

  wasm2c_lean__kernel__wasi_free(&inst);
  wasm_rt_free();
  return 0;
}
