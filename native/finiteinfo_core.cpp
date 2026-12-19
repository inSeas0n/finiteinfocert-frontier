#define FINITEINFO_EXPORTS
#include "finiteinfo_core.hpp"

#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdint>
#include <limits>

#if defined(_MSC_VER)
  #pragma fp_contract(off)
  #include <intrin.h>
#elif defined(__clang__)
  #pragma STDC FP_CONTRACT OFF
#endif

#if (defined(__x86_64__) || defined(_M_X64)) && !defined(_MSC_VER)
  #include <cpuid.h>
  #include <x86intrin.h>
#endif

#if defined(__AVX512F__)
  #include <immintrin.h>
#endif

namespace {

// Portable exact 128-bit signed integer for overflow-free rational comparisons.
struct Int128 {
  uint64_t lo;
  int64_t hi;
};

inline Int128 mul_i64_to_i128(int64_t a, int64_t b) {
#if defined(_MSC_VER) && defined(_M_X64)
  int64_t hi = 0;
  int64_t lo_s = _mul128(a, b, &hi);
  return Int128{static_cast<uint64_t>(lo_s), hi};
#elif defined(__SIZEOF_INT128__)
  __int128 prod = static_cast<__int128>(a) * static_cast<__int128>(b);
  return Int128{static_cast<uint64_t>(prod), static_cast<int64_t>(prod >> 64)};
#else
  bool neg = (a < 0) ^ (b < 0);
  uint64_t ua = a < 0 ? static_cast<uint64_t>(-(a + 1)) + 1ULL : static_cast<uint64_t>(a);
  uint64_t ub = b < 0 ? static_cast<uint64_t>(-(b + 1)) + 1ULL : static_cast<uint64_t>(b);
  uint64_t a_lo = ua & 0xFFFFFFFFULL, a_hi = ua >> 32;
  uint64_t b_lo = ub & 0xFFFFFFFFULL, b_hi = ub >> 32;
  uint64_t p0 = a_lo * b_lo;
  uint64_t p1 = a_lo * b_hi;
  uint64_t p2 = a_hi * b_lo;
  uint64_t p3 = a_hi * b_hi;
  uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
  uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
  uint64_t hi_u = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
  if (neg) {
    lo = ~lo + 1ULL;
    hi_u = ~hi_u + (lo == 0 ? 1ULL : 0ULL);
  }
  return Int128{lo, static_cast<int64_t>(hi_u)};
#endif
}

inline int cmp_i128(Int128 a, Int128 b) {
  if (a.hi < b.hi) return -1;
  if (a.hi > b.hi) return 1;
  if (a.lo < b.lo) return -1;
  if (a.lo > b.lo) return 1;
  return 0;
}

inline bool fits_i64(Int128 v) {
  if (v.hi == 0 && (v.lo & (1ULL << 63)) == 0) return true;
  if (v.hi == -1 && (v.lo & (1ULL << 63)) != 0) return true;
  return false;
}

inline bool add_i64_checked(int64_t a, int64_t b, int64_t& out) {
  if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
  out = a + b;
  return true;
}

inline bool sub_i64_checked(int64_t a, int64_t b, int64_t& out) {
  if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return false;
  out = a - b;
  return true;
}

inline bool mul_i64_checked(int64_t a, int64_t b, int64_t& out) {
  Int128 prod = mul_i64_to_i128(a, b);
  if (!fits_i64(prod)) return false;
  out = static_cast<int64_t>(prod.lo);
  return true;
}

inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
  while (b != 0) {
    uint64_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

struct Rat64 {
  int64_t num;
  int64_t den;  // always > 0
};

inline bool rat_make(int64_t n, int64_t d, Rat64& out) {
  if (d <= 0) return false;
  if (n == 0) {
    out = Rat64{0, 1};
    return true;
  }
  if (n == INT64_MIN) return false;
  uint64_t un = static_cast<uint64_t>(n < 0 ? -n : n);
  uint64_t ud = static_cast<uint64_t>(d);
  uint64_t g = gcd_u64(un, ud);
  out = Rat64{n / static_cast<int64_t>(g), d / static_cast<int64_t>(g)};
  return true;
}

inline int rat_cmp(Rat64 a, Rat64 b) {
  Int128 lhs = mul_i64_to_i128(a.num, b.den);
  Int128 rhs = mul_i64_to_i128(b.num, a.den);
  return cmp_i128(lhs, rhs);
}

inline bool rat_add(Rat64 a, Rat64 b, Rat64& out) {
  uint64_t g = gcd_u64(static_cast<uint64_t>(a.den), static_cast<uint64_t>(b.den));
  int64_t ad_g = a.den / static_cast<int64_t>(g);
  int64_t bd_g = b.den / static_cast<int64_t>(g);
  int64_t t1 = 0, t2 = 0, num = 0, den = 0;
  if (!mul_i64_checked(a.num, bd_g, t1)) return false;
  if (!mul_i64_checked(b.num, ad_g, t2)) return false;
  if (!add_i64_checked(t1, t2, num)) return false;
  if (!mul_i64_checked(ad_g, b.den, den)) return false;
  return rat_make(num, den, out);
}

inline bool rat_sub(Rat64 a, Rat64 b, Rat64& out) {
  if (b.num == INT64_MIN) return false;
  return rat_add(a, Rat64{-b.num, b.den}, out);
}

inline bool rat_mul(Rat64 a, Rat64 b, Rat64& out) {
  if (a.num == 0 || b.num == 0) {
    out = Rat64{0, 1};
    return true;
  }
  if (a.num == INT64_MIN || b.num == INT64_MIN) return false;
  uint64_t g1 = gcd_u64(static_cast<uint64_t>(a.num < 0 ? -a.num : a.num),
                        static_cast<uint64_t>(b.den));
  uint64_t g2 = gcd_u64(static_cast<uint64_t>(b.num < 0 ? -b.num : b.num),
                        static_cast<uint64_t>(a.den));
  int64_t an = a.num / static_cast<int64_t>(g1);
  int64_t bd = b.den / static_cast<int64_t>(g1);
  int64_t bn = b.num / static_cast<int64_t>(g2);
  int64_t ad = a.den / static_cast<int64_t>(g2);
  int64_t num = 0, den = 0;
  if (!mul_i64_checked(an, bn, num)) return false;
  if (!mul_i64_checked(ad, bd, den)) return false;
  return rat_make(num, den, out);
}

inline bool rat_div_pos(Rat64 a, Rat64 b, Rat64& out) {
  if (b.num <= 0) return false;
  return rat_mul(a, Rat64{b.den, b.num}, out);
}

// One-time cached CPUID + XGETBV check for AVX-512F OS & hardware support.
bool detect_avx512f_once() {
#if defined(_MSC_VER) && defined(_M_X64)
  int cpu_info[4] = {0, 0, 0, 0};
  __cpuid(cpu_info, 0);
  if (cpu_info[0] < 7) return false;
  __cpuid(cpu_info, 1);
  const bool osxsave = (cpu_info[2] & (1 << 27)) != 0;
  if (!osxsave) return false;
  const uint64_t xcr0 = _xgetbv(0);
  if ((xcr0 & 0xE6ULL) != 0xE6ULL) return false;
  __cpuidex(cpu_info, 7, 0);
  return (cpu_info[1] & (1 << 16)) != 0;
#elif (defined(__x86_64__) || defined(_M_X64)) && (defined(__GNUC__) || defined(__clang__))
  unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
  if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) return false;
  if ((ecx & (1U << 27)) == 0) return false;
  unsigned int xcr0_lo = 0, xcr0_hi = 0;
  __asm__ volatile("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
  if ((xcr0_lo & 0xE6U) != 0xE6U) return false;
  if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) return false;
  return (ebx & (1U << 16)) != 0;
#else
  return false;
#endif
}

bool cpu_has_avx512f_cached() {
  static const bool has_it = detect_avx512f_once();
  return has_it;
}

}  // namespace

extern "C" {

FIC_API int32_t fic_abi_version(void) {
  return 1;
}

FIC_API int32_t fic_cpu_has_avx512f(void) {
  return cpu_has_avx512f_cached() ? 1 : 0;
}

FIC_API int32_t fic_compiled_with_avx512f(void) {
#if defined(__AVX512F__)
  return 1;
#else
  return 0;
#endif
}

// ---------------------------------------------------------------------------
// Pillar 1: Exact Meta-Converse LP Weak Duality & BEC VLF Stopping
// ---------------------------------------------------------------------------
FIC_API int32_t fic_verify_meta_vlf(
    int32_t m_len,
    const int64_t* p_num, const int64_t* p_den,
    const int64_t* q_num, const int64_t* q_den,
    int64_t M, int64_t kM,
    int64_t eps_num, int64_t eps_den,
    int64_t delta_num, int64_t delta_den,
    int64_t gamma_num, int64_t gamma_den,
    int64_t c_num, int64_t c_den,
    int64_t c1_num, int64_t c1_den,
    int64_t* out_beta_num, int64_t* out_beta_den,
    int64_t* out_nstar_num, int64_t* out_nstar_den) {
  if (m_len <= 0 || !p_num || !p_den || !q_num || !q_den) return -1;
  Rat64 eps{}, delta{}, gamma{}, c_rat{}, c1_rat{};
  if (!rat_make(eps_num, eps_den, eps) || !rat_make(delta_num, delta_den, delta) ||
      !rat_make(gamma_num, gamma_den, gamma) || !rat_make(c_num, c_den, c_rat) ||
      !rat_make(c1_num, c1_den, c1_rat)) {
    return -1;
  }

  // Structural & domain gates (mirroring MetaVLF.verifyMetaVLF)
  if (gamma.num < 0) return 0;
  if (M < 2 || kM < 0 || kM >= 62) return 0;
  int64_t pow_lo = 1LL << kM;
  int64_t pow_hi = 1LL << (kM + 1);
  if (!(pow_lo <= M && M < pow_hi)) return 0;

  const Rat64 zero{0, 1};
  const Rat64 one{1, 1};
  if (rat_cmp(eps, zero) < 0 || rat_cmp(eps, one) > 0) return 0;
  if (rat_cmp(delta, zero) < 0 || rat_cmp(delta, one) >= 0) return 0;
  if (rat_cmp(c_rat, zero) <= 0 || rat_cmp(c1_rat, zero) <= 0 || rat_cmp(c_rat, c1_rat) > 0) {
    return 0;
  }

  Rat64 alpha{};
  if (!rat_sub(one, eps, alpha)) return -2;

  Rat64 slack_sum{0, 1};
  for (int32_t i = 0; i < m_len; ++i) {
    Rat64 pi{}, qi{}, gp{}, diff{};
    if (!rat_make(p_num[i], p_den[i], pi) || !rat_make(q_num[i], q_den[i], qi)) return -1;
    if (!rat_mul(gamma, pi, gp)) return -2;
    if (!rat_sub(gp, qi, diff)) return -2;
    if (diff.num > 0) {
      if (!rat_add(slack_sum, diff, slack_sum)) return -2;
    }
  }
  Rat64 g_alpha{}, beta_dual{};
  if (!rat_mul(gamma, alpha, g_alpha)) return -2;
  if (!rat_sub(g_alpha, slack_sum, beta_dual)) return -2;

  if (out_beta_num) *out_beta_num = beta_dual.num;
  if (out_beta_den) *out_beta_den = beta_dual.den;

  // Exact clamped BEC VLF optimal stopping time N*(M, eps; delta)
  Rat64 thresh{};
  if (!rat_make(M - 1, M, thresh)) return -2;
  Rat64 nstar{0, 1};
  if (rat_cmp(thresh, eps) > 0) {
    int64_t km_M = 0, two_diff = 0, lh_num = 0;
    if (!mul_i64_checked(kM, M, km_M)) return -2;
    if (!mul_i64_checked(2, M - pow_lo, two_diff)) return -2;
    if (!add_i64_checked(km_M, two_diff, lh_num)) return -2;
    Rat64 l_h{};
    if (!rat_make(lh_num, M, l_h)) return -2;
    Rat64 m_rat{M, 1}, m_alpha{}, num_fac{}, inv_m1{1, M - 1}, one_m_delta{}, ratio{}, t1{};
    if (!rat_mul(m_rat, alpha, m_alpha)) return -2;
    if (!rat_sub(m_alpha, one, num_fac)) return -2;
    if (!rat_sub(one, delta, one_m_delta)) return -2;
    if (!rat_div_pos(l_h, one_m_delta, ratio)) return -2;
    if (!rat_mul(num_fac, inv_m1, t1)) return -2;
    if (!rat_mul(t1, ratio, nstar)) return -2;
  }
  if (out_nstar_num) *out_nstar_num = nstar.num;
  if (out_nstar_den) *out_nstar_den = nstar.den;

  Rat64 m_beta{};
  if (!rat_mul(Rat64{M, 1}, beta_dual, m_beta)) return -2;
  return (rat_cmp(m_beta, one) <= 0) ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Pillar 2: ORBGRAND Exact U-Statistic & Expectation Barrier
// ---------------------------------------------------------------------------
FIC_API int32_t fic_verify_orbgrand(
    int32_t n_pairs,
    const int64_t* lambdas,
    const int64_t* errs,
    int64_t M,
    int64_t pcomp_num, int64_t pcomp_den,
    int32_t m_quant,
    const int64_t* u_num, const int64_t* u_den,
    const int64_t* p_num, const int64_t* p_den,
    int64_t* out_d_num, int64_t* out_d_den,
    int64_t* out_mu_num, int64_t* out_mu_den) {
  if (!lambdas || !errs || !u_num || !u_den || !p_num || !p_den) return -1;
  Rat64 pcomp{};
  if (!rat_make(pcomp_num, pcomp_den, pcomp)) return -1;
  if (n_pairs < 2 || M < 1 || m_quant <= 0) return 0;

  const Rat64 zero{0, 1};
  const Rat64 one{1, 1};
  const Rat64 half{1, 2};
  if (rat_cmp(pcomp, zero) < 0 || rat_cmp(pcomp, one) > 0) return 0;

  int64_t wsum = 0, diag = 0, pair_sum = 0;
  for (int32_t i = 0; i < n_pairs; ++i) {
    if (errs[i] < 0 || errs[i] > 1) return 0;
    diag += errs[i];
    int64_t rank = 1;
    for (int32_t j = 0; j < n_pairs; ++j) {
      if (lambdas[j] < lambdas[i]) rank++;
    }
    int64_t term = 0;
    if (!mul_i64_checked(rank, errs[i], term)) return -2;
    if (!add_i64_checked(wsum, term, wsum)) return -2;
    for (int32_t j = i + 1; j < n_pairs; ++j) {
      if (lambdas[j] < lambdas[i]) pair_sum += errs[i];
      if (lambdas[i] < lambdas[j]) pair_sum += errs[j];
    }
  }
  if (wsum != diag + pair_sum) return 0;

  int64_t n2 = 0;
  if (!mul_i64_checked(static_cast<int64_t>(n_pairs), static_cast<int64_t>(n_pairs), n2)) return -2;
  Rat64 d_rat{};
  if (!rat_make(wsum, n2, d_rat)) return -2;
  if (out_d_num) *out_d_num = d_rat.num;
  if (out_d_den) *out_d_den = d_rat.den;

  Rat64 u_sum{0, 1}, up_sum{0, 1};
  for (int32_t k = 0; k < m_quant; ++k) {
    Rat64 uk{}, pk{}, prod{};
    if (!rat_make(u_num[k], u_den[k], uk) || !rat_make(p_num[k], p_den[k], pk)) return -1;
    if (rat_cmp(uk, zero) <= 0) return 0;
    if (rat_cmp(pk, zero) <= 0 || rat_cmp(pk, half) >= 0) return 0;
    if (!rat_add(u_sum, uk, u_sum)) return -2;
    if (!rat_mul(uk, pk, prod)) return -2;
    if (!rat_add(up_sum, prod, up_sum)) return -2;
  }
  Rat64 target_u_sum{};
  if (!rat_make(static_cast<int64_t>(m_quant), 2, target_u_sum)) return -2;
  if (rat_cmp(u_sum, target_u_sum) != 0) return 0;

  Rat64 mu{};
  if (!rat_mul(Rat64{1, static_cast<int64_t>(m_quant)}, up_sum, mu)) return -2;
  if (out_mu_num) *out_mu_num = mu.num;
  if (out_mu_den) *out_mu_den = mu.den;

  const Rat64 quarter{1, 4};
  if (rat_cmp(mu, zero) <= 0 || rat_cmp(mu, quarter) >= 0) return 0;
  return 1;
}

// ---------------------------------------------------------------------------
// Pillar 3: q-Deformed Edgeworth Skewness Absorption & Nonnegative Cutoff
// ---------------------------------------------------------------------------
FIC_API int32_t fic_verify_edgeworth_q(
    int64_t n_block,
    int64_t v_num, int64_t v_den,
    int64_t t_num, int64_t t_den,
    int64_t alpha_num, int64_t alpha_den,
    int64_t z_num, int64_t z_den,
    int64_t c_num, int64_t c_den,
    int64_t phi_num, int64_t phi_den,
    int64_t u_num, int64_t u_den,
    int64_t* out_e3_num, int64_t* out_e3_den) {
  Rat64 V{}, T{}, alpha{}, z{}, c{}, phi{}, u{};
  if (!rat_make(v_num, v_den, V) || !rat_make(t_num, t_den, T) ||
      !rat_make(alpha_num, alpha_den, alpha) || !rat_make(z_num, z_den, z) ||
      !rat_make(c_num, c_den, c) || !rat_make(phi_num, phi_den, phi) ||
      !rat_make(u_num, u_den, u)) {
    return -1;
  }
  if (n_block < 1) return 0;
  const Rat64 zero{0, 1};
  const Rat64 one{1, 1};
  if (rat_cmp(V, zero) <= 0 || rat_cmp(phi, zero) < 0) return 0;

  // Compute E_3(z; c) = 1 + (c/6) * (z^3 - 3z)
  Rat64 z2{}, z3{}, three_z{}, poly{}, c_sixth{}, corr{}, e3{};
  if (!rat_mul(z, z, z2)) return -2;
  if (!rat_mul(z2, z, z3)) return -2;
  if (!rat_mul(Rat64{3, 1}, z, three_z)) return -2;
  if (!rat_sub(z3, three_z, poly)) return -2;
  if (!rat_mul(c, Rat64{1, 6}, c_sixth)) return -2;
  if (!rat_mul(c_sixth, poly, corr)) return -2;
  if (!rat_add(one, corr, e3)) return -2;
  if (out_e3_num) *out_e3_num = e3.num;
  if (out_e3_den) *out_e3_den = e3.den;

  // Check 3 * alpha * V^2 == T
  Rat64 v2{}, av2{}, lhs{};
  if (!rat_mul(V, V, v2)) return -2;
  if (!rat_mul(alpha, v2, av2)) return -2;
  if (!rat_mul(Rat64{3, 1}, av2, lhs)) return -2;
  if (rat_cmp(lhs, T) != 0) return 0;

  // Check E_3(z; c) >= 0
  if (rat_cmp(e3, zero) < 0) return 0;
  return 1;
}

// ---------------------------------------------------------------------------
// Pillar 4: VURC Concentric Multi-Shell Packing & MAC SIC SINR
// ---------------------------------------------------------------------------
FIC_API int32_t fic_verify_vurc_mac(
    int32_t dim,
    const int64_t* x_num, const int64_t* x_den,
    const int64_t* y_num, const int64_t* y_den,
    int64_t r1_num, int64_t r1_den,
    int64_t r2_num, int64_t r2_den,
    int64_t d_num, int64_t d_den,
    int64_t outer_count,
    int32_t n_inner,
    const int64_t* inner_counts,
    int64_t sig_num, int64_t sig_den,
    int64_t sigma2_num, int64_t sigma2_den,
    int64_t interf_num, int64_t interf_den,
    int64_t* out_distsq_num, int64_t* out_distsq_den) {
  if (dim <= 0 || !x_num || !x_den || !y_num || !y_den) return -1;
  if (n_inner < 0 || (n_inner > 0 && !inner_counts)) return -1;
  (void)outer_count;
  Rat64 r1{}, r2{}, d{}, sig{}, sigma2{}, interf{};
  if (!rat_make(r1_num, r1_den, r1) || !rat_make(r2_num, r2_den, r2) ||
      !rat_make(d_num, d_den, d) || !rat_make(sig_num, sig_den, sig) ||
      !rat_make(sigma2_num, sigma2_den, sigma2) || !rat_make(interf_num, interf_den, interf)) {
    return -1;
  }

  Rat64 norm_x{0, 1}, norm_y{0, 1}, dist_sq{0, 1};
  for (int32_t i = 0; i < dim; ++i) {
    Rat64 xi{}, yi{}, xi2{}, yi2{}, diff{}, diff2{};
    if (!rat_make(x_num[i], x_den[i], xi) || !rat_make(y_num[i], y_den[i], yi)) return -1;
    if (!rat_mul(xi, xi, xi2) || !rat_add(norm_x, xi2, norm_x)) return -2;
    if (!rat_mul(yi, yi, yi2) || !rat_add(norm_y, yi2, norm_y)) return -2;
    if (!rat_sub(xi, yi, diff) || !rat_mul(diff, diff, diff2) ||
        !rat_add(dist_sq, diff2, dist_sq)) {
      return -2;
    }
  }
  if (out_distsq_num) *out_distsq_num = dist_sq.num;
  if (out_distsq_den) *out_distsq_den = dist_sq.den;

  const Rat64 zero{0, 1};
  if (rat_cmp(r2, zero) < 0 || rat_cmp(d, zero) <= 0) return 0;
  Rat64 r2_plus_d{}, r1_sq{}, r2_sq{};
  if (!rat_add(r2, d, r2_plus_d) || !rat_mul(r1, r1, r1_sq) || !rat_mul(r2, r2, r2_sq)) {
    return -2;
  }
  if (rat_cmp(r2_plus_d, r1) > 0) return 0;
  if (rat_cmp(norm_x, r1_sq) != 0 || rat_cmp(norm_y, r2_sq) != 0) return 0;

  int64_t inner_sum = 0;
  for (int32_t i = 0; i < n_inner; ++i) {
    if (inner_counts[i] < 0) return 0;
    if (!add_i64_checked(inner_sum, inner_counts[i], inner_sum)) return -2;
  }
  if (inner_sum < 1) return 0;
  if (rat_cmp(sig, zero) <= 0 || rat_cmp(sigma2, zero) <= 0 || rat_cmp(interf, zero) <= 0) {
    return 0;
  }
  return 1;
}

// ---------------------------------------------------------------------------
// Pillar 5: Reed-Muller Plotkin/Blocked-RM & Tensor-RM Adversarial Radius
// ---------------------------------------------------------------------------
FIC_API int32_t fic_verify_tensor_rm(
    int64_t r, int64_t m, int64_t h,
    int64_t erasure_claim,
    int32_t t_len,
    const int64_t* tensor_dists,
    int64_t adv_errors_claim,
    int64_t* out_rm_dist,
    int64_t* out_tensor_dist,
    int64_t* out_tau_adv) {
  if (t_len <= 0 || !tensor_dists) return -1;
  if (r < 0 || m < 0 || h < 0 || erasure_claim < 0 || adv_errors_claim < 0) return 0;
  if (r > m || h > m) return 0;
  if (m - r >= 62) return -2;
  const int64_t rm_dist = 1LL << (m - r);
  if (out_rm_dist) *out_rm_dist = rm_dist;

  int64_t t_prod = 1;
  int64_t t_max = 0;
  for (int32_t i = 0; i < t_len; ++i) {
    if (tensor_dists[i] < 1) return 0;
    if (!mul_i64_checked(t_prod, tensor_dists[i], t_prod)) return -2;
    if (tensor_dists[i] > t_max) t_max = tensor_dists[i];
  }
  int64_t two_dmax = 0;
  if (!mul_i64_checked(2, t_max, two_dmax)) return -2;
  const int64_t tau_adv = (t_prod - 1) / two_dmax;
  if (out_tensor_dist) *out_tensor_dist = t_prod;
  if (out_tau_adv) *out_tau_adv = tau_adv;

  if (!(erasure_claim < rm_dist)) return 0;
  if (!(adv_errors_claim <= tau_adv)) return 0;
  return 1;
}

// ===========================================================================
// 8-WIDE AVX-512F + HONEST SCALAR (no_vector) BATCHED KERNELS (FI1..FI5)
// ===========================================================================

// --- FI1 Batched Binary Meta-Converse Dual LP ---
FIC_API int32_t fic_batch_meta_converse_binary_scalar(
    int32_t n, int32_t common_den,
    const int32_t* M_arr, const int32_t* alpha_num, const int32_t* gamma_num,
    const int32_t* p0_num, const int32_t* p1_num,
    const int32_t* q0_num, const int32_t* q1_num,
    uint8_t* out_ok, int64_t* out_beta_scaled) {
  if (n < 0 || common_den <= 0 || !M_arr || !alpha_num || !gamma_num ||
      !p0_num || !p1_num || !q0_num || !q1_num || !out_ok || !out_beta_scaled) {
    return -1;
  }
  const int64_t D = static_cast<int64_t>(common_den);
  const int64_t D2 = D * D;
#if defined(_MSC_VER)
  #pragma loop(no_vector)
#endif
  for (int32_t i = 0; i < n; ++i) {
    const int64_t g = static_cast<int64_t>(gamma_num[i]);
    const int64_t a = static_cast<int64_t>(alpha_num[i]);
    const int64_t d0 = g * static_cast<int64_t>(p0_num[i]) - D * static_cast<int64_t>(q0_num[i]);
    const int64_t d1 = g * static_cast<int64_t>(p1_num[i]) - D * static_cast<int64_t>(q1_num[i]);
    const int64_t s0 = d0 > 0 ? d0 : 0;
    const int64_t s1 = d1 > 0 ? d1 : 0;
    const int64_t beta = g * a - (s0 + s1);
    out_beta_scaled[i] = beta;
    const int64_t m_val = static_cast<int64_t>(M_arr[i]);
    Int128 lhs = mul_i64_to_i128(m_val, beta);
    Int128 rhs = mul_i64_to_i128(1, D2);
    out_ok[i] = (g >= 0 && m_val >= 2 && cmp_i128(lhs, rhs) <= 0) ? 1 : 0;
  }
  return 0;
}

FIC_API int32_t fic_batch_meta_converse_binary_avx512(
    int32_t n, int32_t common_den,
    const int32_t* M_arr, const int32_t* alpha_num, const int32_t* gamma_num,
    const int32_t* p0_num, const int32_t* p1_num,
    const int32_t* q0_num, const int32_t* q1_num,
    uint8_t* out_ok, int64_t* out_beta_scaled) {
  if (n < 0 || common_den <= 0 || !M_arr || !alpha_num || !gamma_num ||
      !p0_num || !p1_num || !q0_num || !q1_num || !out_ok || !out_beta_scaled) {
    return -1;
  }
#if defined(__AVX512F__)
  if (cpu_has_avx512f_cached() && common_den <= 30000) {
    const int64_t D = static_cast<int64_t>(common_den);
    const int64_t D2 = D * D;
    const __m512i vD = _mm512_set1_epi64(D);
    const __m512i vD2 = _mm512_set1_epi64(D2);
    const __m512i vZero = _mm512_setzero_si512();
    const __m512i vOne = _mm512_set1_epi64(1);
    const __m512i vLim = _mm512_set1_epi64(2147483647LL);
    const __m512i vNegLim = _mm512_set1_epi64(-2147483647LL);

    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i vG = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(gamma_num + i)));
      __m512i vA = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(alpha_num + i)));
      __m512i vP0 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(p0_num + i)));
      __m512i vP1 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(p1_num + i)));
      __m512i vQ0 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(q0_num + i)));
      __m512i vQ1 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(q1_num + i)));
      __m512i vM = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(M_arr + i)));

      __m512i vD0 = _mm512_sub_epi64(_mm512_mul_epi32(vG, vP0), _mm512_mul_epi32(vD, vQ0));
      __m512i vD1 = _mm512_sub_epi64(_mm512_mul_epi32(vG, vP1), _mm512_mul_epi32(vD, vQ1));
      __m512i vS0 = _mm512_max_epi64(vD0, vZero);
      __m512i vS1 = _mm512_max_epi64(vD1, vZero);
      __m512i vBeta = _mm512_sub_epi64(_mm512_mul_epi32(vG, vA), _mm512_add_epi64(vS0, vS1));
      _mm512_storeu_si512(reinterpret_cast<void*>(out_beta_scaled + i), vBeta);

      // Guard exact 32-bit range for vM * vBeta; fall back to scalar lane on huge beta
      __mmask8 safe_mask = static_cast<__mmask8>(
          _mm512_cmpgt_epi64_mask(vLim, vBeta) & _mm512_cmpgt_epi64_mask(vBeta, vNegLim));
      if (safe_mask == 0xFF) {
        __m512i vMB = _mm512_mul_epi32(vM, vBeta);
        __mmask8 m_g = static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vZero, vG));
        __mmask8 m_m = _mm512_cmpgt_epi64_mask(vM, vOne);
        __mmask8 m_le = static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vMB, vD2));
        uint8_t ok_bits = static_cast<uint8_t>(m_g & m_m & m_le);
        for (int32_t k = 0; k < 8; ++k) {
          out_ok[i + k] = (ok_bits >> k) & 1U;
        }
      } else {
        for (int32_t k = 0; k < 8; ++k) {
          const int64_t g = gamma_num[i + k];
          const int64_t m_val = M_arr[i + k];
          Int128 lhs = mul_i64_to_i128(m_val, out_beta_scaled[i + k]);
          Int128 rhs = mul_i64_to_i128(1, D2);
          out_ok[i + k] = (g >= 0 && m_val >= 2 && cmp_i128(lhs, rhs) <= 0) ? 1 : 0;
        }
      }
    }
    if (i < n) {
      return fic_batch_meta_converse_binary_scalar(
          n - i, common_den, M_arr + i, alpha_num + i, gamma_num + i,
          p0_num + i, p1_num + i, q0_num + i, q1_num + i,
          out_ok + i, out_beta_scaled + i);
    }
    return 0;
  }
#endif
  return fic_batch_meta_converse_binary_scalar(
      n, common_den, M_arr, alpha_num, gamma_num,
      p0_num, p1_num, q0_num, q1_num, out_ok, out_beta_scaled);
}

// --- FI2 Batched ORBGRAND n=4 Exact Rank-Order U-Statistic ---
FIC_API int32_t fic_batch_orbgrand_n4_scalar(
    int32_t n,
    const int32_t* l0, const int32_t* l1, const int32_t* l2, const int32_t* l3,
    const int32_t* e0, const int32_t* e1, const int32_t* e2, const int32_t* e3,
    uint8_t* out_ok, int64_t* out_wsum) {
  if (n < 0 || !l0 || !l1 || !l2 || !l3 || !e0 || !e1 || !e2 || !e3 || !out_ok || !out_wsum) {
    return -1;
  }
#if defined(_MSC_VER)
  #pragma loop(no_vector)
#endif
  for (int32_t i = 0; i < n; ++i) {
    const int32_t L[4] = {l0[i], l1[i], l2[i], l3[i]};
    const int32_t E[4] = {e0[i], e1[i], e2[i], e3[i]};
    const bool bin = (E[0] >= 0 && E[0] <= 1) && (E[1] >= 0 && E[1] <= 1) &&
                     (E[2] >= 0 && E[2] <= 1) && (E[3] >= 0 && E[3] <= 1);
    const int64_t r0 = 1 + (L[1] < L[0]) + (L[2] < L[0]) + (L[3] < L[0]);
    const int64_t r1 = 1 + (L[0] < L[1]) + (L[2] < L[1]) + (L[3] < L[1]);
    const int64_t r2 = 1 + (L[0] < L[2]) + (L[1] < L[2]) + (L[3] < L[2]);
    const int64_t r3 = 1 + (L[0] < L[3]) + (L[1] < L[3]) + (L[2] < L[3]);
    const int64_t wsum = r0 * E[0] + r1 * E[1] + r2 * E[2] + r3 * E[3];
    const int64_t diag = E[0] + E[1] + E[2] + E[3];
    const int64_t pair_s =
        ((L[1] < L[0]) ? E[0] : 0) + ((L[0] < L[1]) ? E[1] : 0) +
        ((L[2] < L[0]) ? E[0] : 0) + ((L[0] < L[2]) ? E[2] : 0) +
        ((L[3] < L[0]) ? E[0] : 0) + ((L[0] < L[3]) ? E[3] : 0) +
        ((L[2] < L[1]) ? E[1] : 0) + ((L[1] < L[2]) ? E[2] : 0) +
        ((L[3] < L[1]) ? E[1] : 0) + ((L[1] < L[3]) ? E[3] : 0) +
        ((L[3] < L[2]) ? E[2] : 0) + ((L[2] < L[3]) ? E[3] : 0);
    out_wsum[i] = wsum;
    out_ok[i] = (bin && wsum == diag + pair_s && wsum <= 10) ? 1 : 0;
  }
  return 0;
}

FIC_API int32_t fic_batch_orbgrand_n4_avx512(
    int32_t n,
    const int32_t* l0, const int32_t* l1, const int32_t* l2, const int32_t* l3,
    const int32_t* e0, const int32_t* e1, const int32_t* e2, const int32_t* e3,
    uint8_t* out_ok, int64_t* out_wsum) {
  if (n < 0 || !l0 || !l1 || !l2 || !l3 || !e0 || !e1 || !e2 || !e3 || !out_ok || !out_wsum) {
    return -1;
  }
#if defined(__AVX512F__)
  if (cpu_has_avx512f_cached()) {
    const __m512i vZero = _mm512_setzero_si512();
    const __m512i vOne = _mm512_set1_epi64(1);
    const __m512i vTen = _mm512_set1_epi64(10);

    auto lt_add = [&](__m512i acc, __m512i a, __m512i b) -> __m512i {
      __mmask8 m = _mm512_cmpgt_epi64_mask(b, a);
      return _mm512_mask_add_epi64(acc, m, acc, vOne);
    };
    auto lt_add_e = [&](__m512i acc, __m512i a, __m512i b, __m512i e) -> __m512i {
      __mmask8 m = _mm512_cmpgt_epi64_mask(b, a);
      return _mm512_mask_add_epi64(acc, m, acc, e);
    };

    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i vL0 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(l0 + i)));
      __m512i vL1 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(l1 + i)));
      __m512i vL2 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(l2 + i)));
      __m512i vL3 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(l3 + i)));
      __m512i vE0 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e0 + i)));
      __m512i vE1 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e1 + i)));
      __m512i vE2 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e2 + i)));
      __m512i vE3 = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e3 + i)));

      __m512i vR0 = lt_add(lt_add(lt_add(vOne, vL1, vL0), vL2, vL0), vL3, vL0);
      __m512i vR1 = lt_add(lt_add(lt_add(vOne, vL0, vL1), vL2, vL1), vL3, vL1);
      __m512i vR2 = lt_add(lt_add(lt_add(vOne, vL0, vL2), vL1, vL2), vL3, vL2);
      __m512i vR3 = lt_add(lt_add(lt_add(vOne, vL0, vL3), vL1, vL3), vL2, vL3);

      __m512i vW = _mm512_add_epi64(
          _mm512_add_epi64(_mm512_mul_epi32(vR0, vE0), _mm512_mul_epi32(vR1, vE1)),
          _mm512_add_epi64(_mm512_mul_epi32(vR2, vE2), _mm512_mul_epi32(vR3, vE3)));
      _mm512_storeu_si512(reinterpret_cast<void*>(out_wsum + i), vW);

      __m512i vDiag = _mm512_add_epi64(_mm512_add_epi64(vE0, vE1), _mm512_add_epi64(vE2, vE3));
      __m512i vPair = vZero;
      vPair = lt_add_e(vPair, vL1, vL0, vE0);
      vPair = lt_add_e(vPair, vL0, vL1, vE1);
      vPair = lt_add_e(vPair, vL2, vL0, vE0);
      vPair = lt_add_e(vPair, vL0, vL2, vE2);
      vPair = lt_add_e(vPair, vL3, vL0, vE0);
      vPair = lt_add_e(vPair, vL0, vL3, vE3);
      vPair = lt_add_e(vPair, vL2, vL1, vE1);
      vPair = lt_add_e(vPair, vL1, vL2, vE2);
      vPair = lt_add_e(vPair, vL3, vL1, vE1);
      vPair = lt_add_e(vPair, vL1, vL3, vE3);
      vPair = lt_add_e(vPair, vL3, vL2, vE2);
      vPair = lt_add_e(vPair, vL2, vL3, vE3);

      auto is_bin = [&](__m512i vE) -> __mmask8 {
        return static_cast<__mmask8>((~_mm512_cmpgt_epi64_mask(vZero, vE)) &
                                     (~_mm512_cmpgt_epi64_mask(vE, vOne)));
      };
      __mmask8 m_bin = is_bin(vE0) & is_bin(vE1) & is_bin(vE2) & is_bin(vE3);
      __mmask8 m_eq = _mm512_cmpeq_epi64_mask(vW, _mm512_add_epi64(vDiag, vPair));
      __mmask8 m_le = static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vW, vTen));
      uint8_t ok_bits = static_cast<uint8_t>(m_bin & m_eq & m_le);
      for (int32_t k = 0; k < 8; ++k) {
        out_ok[i + k] = (ok_bits >> k) & 1U;
      }
    }
    if (i < n) {
      return fic_batch_orbgrand_n4_scalar(
          n - i, l0 + i, l1 + i, l2 + i, l3 + i, e0 + i, e1 + i, e2 + i, e3 + i,
          out_ok + i, out_wsum + i);
    }
    return 0;
  }
#endif
  return fic_batch_orbgrand_n4_scalar(
      n, l0, l1, l2, l3, e0, e1, e2, e3, out_ok, out_wsum);
}

// --- FI3 Batched Cubic Edgeworth E_3(z; c) Nonnegativity ---
// E_3(z_num/D; c_num/D) = (6*D^4 + c_num * (z_num^3 - 3*D^2*z_num)) / (6*D^4)
FIC_API int32_t fic_batch_edgeworth_e3_scalar(
    int32_t n, int32_t common_den,
    const int32_t* z_num, const int32_t* c_num,
    uint8_t* out_ok, int64_t* out_e3_scaled) {
  if (n < 0 || common_den <= 0 || common_den > 1000 || !z_num || !c_num ||
      !out_ok || !out_e3_scaled) {
    return -1;
  }
  const int64_t D = static_cast<int64_t>(common_den);
  const int64_t three_D2 = 3LL * D * D;
  const int64_t six_D4 = 6LL * D * D * D * D;
#if defined(_MSC_VER)
  #pragma loop(no_vector)
#endif
  for (int32_t i = 0; i < n; ++i) {
    const int64_t z = static_cast<int64_t>(z_num[i]);
    const int64_t c = static_cast<int64_t>(c_num[i]);
    const int64_t poly = z * (z * z - three_D2);
    const int64_t num = six_D4 + c * poly;
    out_e3_scaled[i] = num;
    out_ok[i] = (num >= 0) ? 1 : 0;
  }
  return 0;
}

FIC_API int32_t fic_batch_edgeworth_e3_avx512(
    int32_t n, int32_t common_den,
    const int32_t* z_num, const int32_t* c_num,
    uint8_t* out_ok, int64_t* out_e3_scaled) {
  if (n < 0 || common_den <= 0 || common_den > 1000 || !z_num || !c_num ||
      !out_ok || !out_e3_scaled) {
    return -1;
  }
#if defined(__AVX512F__)
  if (cpu_has_avx512f_cached() && common_den <= 128) {
    const int64_t D = static_cast<int64_t>(common_den);
    const int64_t three_D2 = 3LL * D * D;
    const int64_t six_D4 = 6LL * D * D * D * D;
    const __m512i vThreeD2 = _mm512_set1_epi64(three_D2);
    const __m512i vSixD4 = _mm512_set1_epi64(six_D4);
    const __m512i vZero = _mm512_setzero_si512();
    const __m512i vZMax = _mm512_set1_epi64(1024);
    const __m512i vZMin = _mm512_set1_epi64(-1024);

    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i vZ = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(z_num + i)));
      __m512i vC = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(c_num + i)));
      __mmask8 safe_z = static_cast<__mmask8>(
          _mm512_cmpgt_epi64_mask(vZMax, vZ) & _mm512_cmpgt_epi64_mask(vZ, vZMin));
      if (safe_z == 0xFF) {
        // |z| < 1024 => |z^2 - 3*D^2| < 1.1e6 and |poly| < 1.1e9 < 2^31 (fits int32 lane!)
        __m512i vZ2 = _mm512_mul_epi32(vZ, vZ);
        __m512i vInner = _mm512_sub_epi64(vZ2, vThreeD2);
        __m512i vPoly = _mm512_mul_epi32(vZ, vInner);
        __m512i vTerm = _mm512_mul_epi32(vC, vPoly);
        __m512i vNum = _mm512_add_epi64(vSixD4, vTerm);
        _mm512_storeu_si512(reinterpret_cast<void*>(out_e3_scaled + i), vNum);
        __mmask8 m_ge = static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vZero, vNum));
        for (int32_t k = 0; k < 8; ++k) {
          out_ok[i + k] = (m_ge >> k) & 1U;
        }
      } else {
        for (int32_t k = 0; k < 8; ++k) {
          const int64_t z = z_num[i + k];
          const int64_t c = c_num[i + k];
          const int64_t num = six_D4 + c * (z * (z * z - three_D2));
          out_e3_scaled[i + k] = num;
          out_ok[i + k] = (num >= 0) ? 1 : 0;
        }
      }
    }
    if (i < n) {
      return fic_batch_edgeworth_e3_scalar(
          n - i, common_den, z_num + i, c_num + i, out_ok + i, out_e3_scaled + i);
    }
    return 0;
  }
#endif
  return fic_batch_edgeworth_e3_scalar(n, common_den, z_num, c_num, out_ok, out_e3_scaled);
}

// --- FI4 Batched 4D VURC Multi-Shell Squared Distance ---
FIC_API int32_t fic_batch_vurc_dist_sq_4d_scalar(
    int32_t n,
    const int32_t* x0, const int32_t* x1, const int32_t* x2, const int32_t* x3,
    const int32_t* y0, const int32_t* y1, const int32_t* y2, const int32_t* y3,
    const int64_t* d_sq_min,
    uint8_t* out_ok, int64_t* out_dist_sq) {
  if (n < 0 || !x0 || !x1 || !x2 || !x3 || !y0 || !y1 || !y2 || !y3 ||
      !d_sq_min || !out_ok || !out_dist_sq) {
    return -1;
  }
#if defined(_MSC_VER)
  #pragma loop(no_vector)
#endif
  for (int32_t i = 0; i < n; ++i) {
    const int64_t dx0 = static_cast<int64_t>(x0[i]) - static_cast<int64_t>(y0[i]);
    const int64_t dx1 = static_cast<int64_t>(x1[i]) - static_cast<int64_t>(y1[i]);
    const int64_t dx2 = static_cast<int64_t>(x2[i]) - static_cast<int64_t>(y2[i]);
    const int64_t dx3 = static_cast<int64_t>(x3[i]) - static_cast<int64_t>(y3[i]);
    const int64_t dsq = dx0 * dx0 + dx1 * dx1 + dx2 * dx2 + dx3 * dx3;
    out_dist_sq[i] = dsq;
    out_ok[i] = (dsq >= d_sq_min[i]) ? 1 : 0;
  }
  return 0;
}

FIC_API int32_t fic_batch_vurc_dist_sq_4d_avx512(
    int32_t n,
    const int32_t* x0, const int32_t* x1, const int32_t* x2, const int32_t* x3,
    const int32_t* y0, const int32_t* y1, const int32_t* y2, const int32_t* y3,
    const int64_t* d_sq_min,
    uint8_t* out_ok, int64_t* out_dist_sq) {
  if (n < 0 || !x0 || !x1 || !x2 || !x3 || !y0 || !y1 || !y2 || !y3 ||
      !d_sq_min || !out_ok || !out_dist_sq) {
    return -1;
  }
#if defined(__AVX512F__)
  if (cpu_has_avx512f_cached()) {
    const __m512i vLim = _mm512_set1_epi64(1000000000LL);
    const __m512i vNegLim = _mm512_set1_epi64(-1000000000LL);
    auto in_range = [&](__m512i v) -> __mmask8 {
      return static_cast<__mmask8>(_mm512_cmpgt_epi64_mask(vLim, v) &
                                   _mm512_cmpgt_epi64_mask(v, vNegLim));
    };
    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i vDX0 = _mm512_sub_epi64(
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(x0 + i))),
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(y0 + i))));
      __m512i vDX1 = _mm512_sub_epi64(
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(x1 + i))),
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(y1 + i))));
      __m512i vDX2 = _mm512_sub_epi64(
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(x2 + i))),
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(y2 + i))));
      __m512i vDX3 = _mm512_sub_epi64(
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(x3 + i))),
          _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(y3 + i))));

      if ((in_range(vDX0) & in_range(vDX1) & in_range(vDX2) & in_range(vDX3)) == 0xFF) {
        __m512i vSum01 = _mm512_add_epi64(_mm512_mul_epi32(vDX0, vDX0), _mm512_mul_epi32(vDX1, vDX1));
        __m512i vSum23 = _mm512_add_epi64(_mm512_mul_epi32(vDX2, vDX2), _mm512_mul_epi32(vDX3, vDX3));
        __m512i vDist = _mm512_add_epi64(vSum01, vSum23);
        _mm512_storeu_si512(reinterpret_cast<void*>(out_dist_sq + i), vDist);

        __m512i vMin = _mm512_loadu_si512(reinterpret_cast<const void*>(d_sq_min + i));
        __mmask8 m_ge = static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vMin, vDist));
        for (int32_t k = 0; k < 8; ++k) {
          out_ok[i + k] = (m_ge >> k) & 1U;
        }
      } else {
        fic_batch_vurc_dist_sq_4d_scalar(
            8, x0 + i, x1 + i, x2 + i, x3 + i, y0 + i, y1 + i, y2 + i, y3 + i,
            d_sq_min + i, out_ok + i, out_dist_sq + i);
      }
    }
    if (i < n) {
      return fic_batch_vurc_dist_sq_4d_scalar(
          n - i, x0 + i, x1 + i, x2 + i, x3 + i, y0 + i, y1 + i, y2 + i, y3 + i,
          d_sq_min + i, out_ok + i, out_dist_sq + i);
    }
    return 0;
  }
#endif
  return fic_batch_vurc_dist_sq_4d_scalar(
      n, x0, x1, x2, x3, y0, y1, y2, y3, d_sq_min, out_ok, out_dist_sq);
}

// --- FI5 Batched 3-Factor Tensor Code Theorem 5 Adversarial Radius ---
FIC_API int32_t fic_batch_tensor_radius_3d_scalar(
    int32_t n,
    const int32_t* d0, const int32_t* d1, const int32_t* d2,
    const int32_t* e_claim,
    uint8_t* out_ok, int64_t* out_tau_adv) {
  if (n < 0 || !d0 || !d1 || !d2 || !e_claim || !out_ok || !out_tau_adv) return -1;
#if defined(_MSC_VER)
  #pragma loop(no_vector)
#endif
  for (int32_t i = 0; i < n; ++i) {
    const int64_t a = d0[i], b = d1[i], c = d2[i], e = e_claim[i];
    if (a < 1 || b < 1 || c < 1 || e < 0) {
      out_tau_adv[i] = 0;
      out_ok[i] = 0;
      continue;
    }
    const int64_t D = a * b * c;
    const int64_t dmax = (a >= b ? (a >= c ? a : c) : (b >= c ? b : c));
    const int64_t tau = (D - 1) / (2 * dmax);
    out_tau_adv[i] = tau;
    out_ok[i] = (2 * dmax * e < D) ? 1 : 0;
  }
  return 0;
}

FIC_API int32_t fic_batch_tensor_radius_3d_avx512(
    int32_t n,
    const int32_t* d0, const int32_t* d1, const int32_t* d2,
    const int32_t* e_claim,
    uint8_t* out_ok, int64_t* out_tau_adv) {
  if (n < 0 || !d0 || !d1 || !d2 || !e_claim || !out_ok || !out_tau_adv) return -1;
#if defined(__AVX512F__)
  if (cpu_has_avx512f_cached()) {
    const __m512i vZero = _mm512_setzero_si512();
    const __m512i vTwo = _mm512_set1_epi64(2);
    const __m512i vCap = _mm512_set1_epi64(1024);

    int32_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i vA = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(d0 + i)));
      __m512i vB = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(d1 + i)));
      __m512i vC = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(d2 + i)));
      __m512i vE = _mm512_cvtepi32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e_claim + i)));

      __mmask8 m_pos = _mm512_cmpgt_epi64_mask(vA, vZero) &
                       _mm512_cmpgt_epi64_mask(vB, vZero) &
                       _mm512_cmpgt_epi64_mask(vC, vZero) &
                       static_cast<__mmask8>(~_mm512_cmpgt_epi64_mask(vZero, vE));
      __mmask8 m_cap = _mm512_cmpgt_epi64_mask(vCap, vA) &
                       _mm512_cmpgt_epi64_mask(vCap, vB) &
                       _mm512_cmpgt_epi64_mask(vCap, vC);
      if (m_pos == 0xFF && m_cap == 0xFF) {
        __m512i vAB = _mm512_mul_epi32(vA, vB);
        __m512i vD = _mm512_mul_epi32(vAB, vC);
        __m512i vMax = _mm512_max_epi64(_mm512_max_epi64(vA, vB), vC);
        __m512i vTwoMax = _mm512_mul_epi32(vTwo, vMax);
        __m512i vLhs = _mm512_mul_epi32(vTwoMax, vE);
        __mmask8 m_ok = _mm512_cmpgt_epi64_mask(vD, vLhs);

        alignas(64) int64_t D_buf[8];
        alignas(64) int64_t M_buf[8];
        _mm512_store_si512(reinterpret_cast<void*>(D_buf), vD);
        _mm512_store_si512(reinterpret_cast<void*>(M_buf), vTwoMax);
        for (int32_t k = 0; k < 8; ++k) {
          out_tau_adv[i + k] = (D_buf[k] - 1) / M_buf[k];
          out_ok[i + k] = (m_ok >> k) & 1U;
        }
      } else {
        fic_batch_tensor_radius_3d_scalar(
            8, d0 + i, d1 + i, d2 + i, e_claim + i, out_ok + i, out_tau_adv + i);
      }
    }
    if (i < n) {
      return fic_batch_tensor_radius_3d_scalar(
          n - i, d0 + i, d1 + i, d2 + i, e_claim + i, out_ok + i, out_tau_adv + i);
    }
    return 0;
  }
#endif
  return fic_batch_tensor_radius_3d_scalar(n, d0, d1, d2, e_claim, out_ok, out_tau_adv);
}

}  // extern "C"
