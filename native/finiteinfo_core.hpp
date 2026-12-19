#pragma once

#include <cstddef>
#include <cstdint>

#if defined(_WIN32)
  #if defined(FINITEINFO_EXPORTS)
    #define FIC_API __declspec(dllexport)
  #else
    #define FIC_API __declspec(dllimport)
  #endif
#else
  #define FIC_API __attribute__((visibility("default")))
#endif

// Return status codes for single-certificate exact verifiers:
//   1  : CERTIFIED (all exact rational / combinatorial invariants hold)
//   0  : REJECTED  (fail-closed violation of one or more invariants)
//  -1  : INVALID_ARG (null pointer, non-positive denominator, or empty input)
//  -2  : OVERFLOW  (exact int64/int128 range exceeded; caller escalates to Fraction)

extern "C" {

FIC_API int32_t fic_abi_version(void);
FIC_API int32_t fic_cpu_has_avx512f(void);
FIC_API int32_t fic_compiled_with_avx512f(void);

// Pillar 1: Meta-Converse LP Weak Duality & Exact BEC VLF Stopping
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
    int64_t* out_nstar_num, int64_t* out_nstar_den);

// Pillar 2: ORBGRAND Exact U-Statistic Decomposition & Expectation Barrier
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
    int64_t* out_mu_num, int64_t* out_mu_den);

// Pillar 3: q-Deformed Edgeworth Skewness Absorption & Nonnegative Cutoff
FIC_API int32_t fic_verify_edgeworth_q(
    int64_t n_block,
    int64_t v_num, int64_t v_den,
    int64_t t_num, int64_t t_den,
    int64_t alpha_num, int64_t alpha_den,
    int64_t z_num, int64_t z_den,
    int64_t c_num, int64_t c_den,
    int64_t phi_num, int64_t phi_den,
    int64_t u_num, int64_t u_den,
    int64_t* out_e3_num, int64_t* out_e3_den);

// Pillar 4: VURC Concentric Multi-Shell Packing & K-User MAC SIC SINR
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
    int64_t* out_distsq_num, int64_t* out_distsq_den);

// Pillar 5: Reed-Muller Plotkin/Blocked-RM Capacity & Tensor-RM Adversarial Radius
FIC_API int32_t fic_verify_tensor_rm(
    int64_t r, int64_t m, int64_t h,
    int64_t erasure_claim,
    int32_t t_len,
    const int64_t* tensor_dists,
    int64_t adv_errors_claim,
    int64_t* out_rm_dist,
    int64_t* out_tensor_dist,
    int64_t* out_tau_adv);

// 8-Wide AVX-512F + Honest Scalar (no_vector) Batched Kernels (FI1..FI5)

FIC_API int32_t fic_batch_meta_converse_binary_scalar(
    int32_t n, int32_t common_den,
    const int32_t* M_arr, const int32_t* alpha_num, const int32_t* gamma_num,
    const int32_t* p0_num, const int32_t* p1_num,
    const int32_t* q0_num, const int32_t* q1_num,
    uint8_t* out_ok, int64_t* out_beta_scaled);

FIC_API int32_t fic_batch_meta_converse_binary_avx512(
    int32_t n, int32_t common_den,
    const int32_t* M_arr, const int32_t* alpha_num, const int32_t* gamma_num,
    const int32_t* p0_num, const int32_t* p1_num,
    const int32_t* q0_num, const int32_t* q1_num,
    uint8_t* out_ok, int64_t* out_beta_scaled);

FIC_API int32_t fic_batch_orbgrand_n4_scalar(
    int32_t n,
    const int32_t* l0, const int32_t* l1, const int32_t* l2, const int32_t* l3,
    const int32_t* e0, const int32_t* e1, const int32_t* e2, const int32_t* e3,
    uint8_t* out_ok, int64_t* out_wsum);

FIC_API int32_t fic_batch_orbgrand_n4_avx512(
    int32_t n,
    const int32_t* l0, const int32_t* l1, const int32_t* l2, const int32_t* l3,
    const int32_t* e0, const int32_t* e1, const int32_t* e2, const int32_t* e3,
    uint8_t* out_ok, int64_t* out_wsum);

FIC_API int32_t fic_batch_edgeworth_e3_scalar(
    int32_t n, int32_t common_den,
    const int32_t* z_num, const int32_t* c_num,
    uint8_t* out_ok, int64_t* out_e3_scaled);

FIC_API int32_t fic_batch_edgeworth_e3_avx512(
    int32_t n, int32_t common_den,
    const int32_t* z_num, const int32_t* c_num,
    uint8_t* out_ok, int64_t* out_e3_scaled);

FIC_API int32_t fic_batch_vurc_dist_sq_4d_scalar(
    int32_t n,
    const int32_t* x0, const int32_t* x1, const int32_t* x2, const int32_t* x3,
    const int32_t* y0, const int32_t* y1, const int32_t* y2, const int32_t* y3,
    const int64_t* d_sq_min,
    uint8_t* out_ok, int64_t* out_dist_sq);

FIC_API int32_t fic_batch_vurc_dist_sq_4d_avx512(
    int32_t n,
    const int32_t* x0, const int32_t* x1, const int32_t* x2, const int32_t* x3,
    const int32_t* y0, const int32_t* y1, const int32_t* y2, const int32_t* y3,
    const int64_t* d_sq_min,
    uint8_t* out_ok, int64_t* out_dist_sq);

FIC_API int32_t fic_batch_tensor_radius_3d_scalar(
    int32_t n,
    const int32_t* d0, const int32_t* d1, const int32_t* d2,
    const int32_t* e_claim,
    uint8_t* out_ok, int64_t* out_tau_adv);

FIC_API int32_t fic_batch_tensor_radius_3d_avx512(
    int32_t n,
    const int32_t* d0, const int32_t* d1, const int32_t* d2,
    const int32_t* e_claim,
    uint8_t* out_ok, int64_t* out_tau_adv);

}  // extern "C"
