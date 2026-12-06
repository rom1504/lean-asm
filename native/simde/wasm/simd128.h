#ifndef LEAN_ASM_SIMDE_WASM_SIMD128_H
#define LEAN_ASM_SIMDE_WASM_SIMD128_H

#include <stdint.h>
#include <string.h>

#ifdef __SSE2__
#include <emmintrin.h>

typedef __m128i simde_v128_t;

static inline simde_v128_t simde_wasm_i64x2_make(int64_t a, int64_t b) { return _mm_set_epi64x(b, a); }
static inline simde_v128_t simde_wasm_i8x16_const(
    int8_t c0, int8_t c1, int8_t c2, int8_t c3, int8_t c4, int8_t c5, int8_t c6, int8_t c7,
    int8_t c8, int8_t c9, int8_t c10, int8_t c11, int8_t c12, int8_t c13, int8_t c14, int8_t c15) {
  return _mm_setr_epi8(c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15);
}
static inline simde_v128_t simde_wasm_v128_load(const void* m) { return _mm_loadu_si128((const __m128i*)m); }
static inline void simde_wasm_v128_store(void* m, simde_v128_t a) { _mm_storeu_si128((__m128i*)m, a); }
static inline simde_v128_t simde_wasm_v128_load8_splat(const void* m) { return _mm_set1_epi8(*(const int8_t*)m); }
static inline simde_v128_t simde_wasm_v128_load16_splat(const void* m) { int16_t v; memcpy(&v, m, 2); return _mm_set1_epi16(v); }
static inline simde_v128_t simde_wasm_v128_load32_splat(const void* m) { int32_t v; memcpy(&v, m, 4); return _mm_set1_epi32(v); }
static inline simde_v128_t simde_wasm_v128_load64_splat(const void* m) { int64_t v; memcpy(&v, m, 8); return _mm_set1_epi64x(v); }
static inline simde_v128_t simde_wasm_v128_load32_zero(const void* m) { int32_t v; memcpy(&v, m, 4); return _mm_cvtsi32_si128(v); }
static inline simde_v128_t simde_wasm_v128_load64_zero(const void* m) { return _mm_loadl_epi64((const __m128i*)m); }
static inline simde_v128_t simde_wasm_i16x8_load8x8(const void* m) { (void)m; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u16x8_load8x8(const void* m) { (void)m; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_i32x4_load16x4(const void* m) { (void)m; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u32x4_load16x4(const void* m) { (void)m; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_i64x2_load32x2(const void* m) { (void)m; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u64x2_load32x2(const void* m) { (void)m; return _mm_setzero_si128(); }
#define simde_wasm_v128_load8_lane(m, v, l)   ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load16_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load32_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load64_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_store8_lane(m, v, l)  ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store16_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store32_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store64_lane(m, v, l) ((void)(m), (void)(v), (void)(l))

static inline simde_v128_t simde_wasm_v128_or(simde_v128_t a, simde_v128_t b) { return _mm_or_si128(a, b); }
static inline simde_v128_t simde_wasm_v128_and(simde_v128_t a, simde_v128_t b) { return _mm_and_si128(a, b); }
static inline simde_v128_t simde_wasm_v128_andnot(simde_v128_t a, simde_v128_t b) { return _mm_andnot_si128(b, a); }
static inline simde_v128_t simde_wasm_v128_xor(simde_v128_t a, simde_v128_t b) { return _mm_xor_si128(a, b); }
static inline simde_v128_t simde_wasm_v128_not(simde_v128_t a) { return _mm_xor_si128(a, _mm_set1_epi32(-1)); }
static inline simde_v128_t simde_wasm_i8x16_splat(int8_t a) { return _mm_set1_epi8(a); }
static inline simde_v128_t simde_wasm_i8x16_eq(simde_v128_t a, simde_v128_t b) { return _mm_cmpeq_epi8(a, b); }
static inline simde_v128_t simde_wasm_u8x16_le(simde_v128_t a, simde_v128_t b) { return _mm_cmpeq_epi8(_mm_min_epu8(a, b), a); }
static inline simde_v128_t simde_wasm_u8x16_lt(simde_v128_t a, simde_v128_t b) {
  __m128i s = _mm_set1_epi8((char)0x80);
  return _mm_cmplt_epi8(_mm_xor_si128(a, s), _mm_xor_si128(b, s));
}
static inline int32_t simde_wasm_i8x16_bitmask(simde_v128_t a) { return _mm_movemask_epi8(a); }
static inline simde_v128_t simde_wasm_i32x4_splat(int32_t a) { return _mm_set1_epi32(a); }
static inline simde_v128_t simde_wasm_i32x4_eq(simde_v128_t a, simde_v128_t b) { return _mm_cmpeq_epi32(a, b); }
static inline int32_t simde_wasm_i32x4_bitmask(simde_v128_t a) { return _mm_movemask_ps(_mm_castsi128_ps(a)); }

#else /* Portable scalar fallback (non-x86 / no SSE2) */

typedef union { uint8_t u8[16]; int8_t i8[16]; uint32_t u32[4]; int32_t i32[4]; int64_t i64[2]; } simde_v128_t;

static inline simde_v128_t simde_wasm_i64x2_make(int64_t a, int64_t b) { simde_v128_t r; r.i64[0] = a; r.i64[1] = b; return r; }
static inline simde_v128_t simde_wasm_i8x16_const(
    int8_t c0, int8_t c1, int8_t c2, int8_t c3, int8_t c4, int8_t c5, int8_t c6, int8_t c7,
    int8_t c8, int8_t c9, int8_t c10, int8_t c11, int8_t c12, int8_t c13, int8_t c14, int8_t c15) {
  simde_v128_t r = {.i8 = {c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15}};
  return r;
}
static inline simde_v128_t simde_wasm_v128_load(const void* m) { simde_v128_t r; memcpy(&r, m, 16); return r; }
static inline void simde_wasm_v128_store(void* m, simde_v128_t a) { memcpy(m, &a, 16); }
static inline simde_v128_t simde_wasm_v128_load8_splat(const void* m) { simde_v128_t r; memset(&r, *(const uint8_t*)m, 16); return r; }
static inline simde_v128_t simde_wasm_v128_load16_splat(const void* m) { simde_v128_t r; for (int i = 0; i < 8; i++) memcpy(r.u8 + 2*i, m, 2); return r; }
static inline simde_v128_t simde_wasm_v128_load32_splat(const void* m) { simde_v128_t r; for (int i = 0; i < 4; i++) memcpy(r.u8 + 4*i, m, 4); return r; }
static inline simde_v128_t simde_wasm_v128_load64_splat(const void* m) { simde_v128_t r; memcpy(r.u8, m, 8); memcpy(r.u8 + 8, m, 8); return r; }
static inline simde_v128_t simde_wasm_v128_load32_zero(const void* m) { simde_v128_t r = {{0}}; memcpy(r.u8, m, 4); return r; }
static inline simde_v128_t simde_wasm_v128_load64_zero(const void* m) { simde_v128_t r = {{0}}; memcpy(r.u8, m, 8); return r; }
static inline simde_v128_t simde_wasm_i16x8_load8x8(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
static inline simde_v128_t simde_wasm_u16x8_load8x8(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
static inline simde_v128_t simde_wasm_i32x4_load16x4(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
static inline simde_v128_t simde_wasm_u32x4_load16x4(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
static inline simde_v128_t simde_wasm_i64x2_load32x2(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
static inline simde_v128_t simde_wasm_u64x2_load32x2(const void* m) { (void)m; simde_v128_t r = {{0}}; return r; }
#define simde_wasm_v128_load8_lane(m, v, l)   ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load16_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load32_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load64_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_store8_lane(m, v, l)  ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store16_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store32_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store64_lane(m, v, l) ((void)(m), (void)(v), (void)(l))

static inline simde_v128_t simde_wasm_v128_or(simde_v128_t a, simde_v128_t b) { simde_v128_t r; r.i64[0] = a.i64[0] | b.i64[0]; r.i64[1] = a.i64[1] | b.i64[1]; return r; }
static inline simde_v128_t simde_wasm_v128_and(simde_v128_t a, simde_v128_t b) { simde_v128_t r; r.i64[0] = a.i64[0] & b.i64[0]; r.i64[1] = a.i64[1] & b.i64[1]; return r; }
static inline simde_v128_t simde_wasm_v128_andnot(simde_v128_t a, simde_v128_t b) { simde_v128_t r; r.i64[0] = a.i64[0] & ~b.i64[0]; r.i64[1] = a.i64[1] & ~b.i64[1]; return r; }
static inline simde_v128_t simde_wasm_v128_xor(simde_v128_t a, simde_v128_t b) { simde_v128_t r; r.i64[0] = a.i64[0] ^ b.i64[0]; r.i64[1] = a.i64[1] ^ b.i64[1]; return r; }
static inline simde_v128_t simde_wasm_v128_not(simde_v128_t a) { simde_v128_t r; r.i64[0] = ~a.i64[0]; r.i64[1] = ~a.i64[1]; return r; }
static inline simde_v128_t simde_wasm_i8x16_splat(int8_t a) { simde_v128_t r; memset(&r, (uint8_t)a, 16); return r; }
static inline simde_v128_t simde_wasm_i8x16_eq(simde_v128_t a, simde_v128_t b) { simde_v128_t r; for (int i = 0; i < 16; i++) r.u8[i] = (a.u8[i] == b.u8[i]) ? 0xFF : 0; return r; }
static inline simde_v128_t simde_wasm_u8x16_le(simde_v128_t a, simde_v128_t b) { simde_v128_t r; for (int i = 0; i < 16; i++) r.u8[i] = (a.u8[i] <= b.u8[i]) ? 0xFF : 0; return r; }
static inline simde_v128_t simde_wasm_u8x16_lt(simde_v128_t a, simde_v128_t b) { simde_v128_t r; for (int i = 0; i < 16; i++) r.u8[i] = (a.u8[i] < b.u8[i]) ? 0xFF : 0; return r; }
static inline int32_t simde_wasm_i8x16_bitmask(simde_v128_t a) { int32_t m = 0; for (int i = 0; i < 16; i++) if (a.i8[i] < 0) m |= (1 << i); return m; }
static inline simde_v128_t simde_wasm_i32x4_splat(int32_t a) { simde_v128_t r; for (int i = 0; i < 4; i++) r.i32[i] = a; return r; }
static inline simde_v128_t simde_wasm_i32x4_eq(simde_v128_t a, simde_v128_t b) { simde_v128_t r; for (int i = 0; i < 4; i++) r.u32[i] = (a.i32[i] == b.i32[i]) ? 0xFFFFFFFFu : 0u; return r; }
static inline int32_t simde_wasm_i32x4_bitmask(simde_v128_t a) { int32_t m = 0; for (int i = 0; i < 4; i++) if (a.i32[i] < 0) m |= (1 << i); return m; }

#endif
#endif
