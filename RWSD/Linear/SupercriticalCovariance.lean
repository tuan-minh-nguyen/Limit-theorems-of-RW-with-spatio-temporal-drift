module

public import RWSD.Linear.CovarianceIntegral
public import Mathlib.Analysis.PSeries

/-! # The covariance matrix in the supercritical case

Let `A` be a real matrix whose eigenvalues have real parts greater than `1/2`. We show that
`(1/n) ∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges to `Ξ = ∫_1^∞ t^(-A) K t^(-Aᵀ) dt`, and
that `Ξ` is the unique solution of the Lyapunov equation `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K`. The
integrands are bounded by `C t^(-2b)` with `1/2 < b < min Re z`. -/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ℝ}

private theorem integrableOn_Ioi_rpow (hb : 1 / 2 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * b))) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) one_pos

/-- If the eigenvalues of `A` have real parts greater than `b`, then `‖t^(-A)‖ ≤ C t^(-b)` for all
`t ≥ 1`. -/
theorem exists_norm_exp_neg_log_le_of_one_le (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-b) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_smul_le hb
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  have h1 := hC (Real.log t) (Real.log_nonneg ht)
  rwa [mul_comm (-b), ← Real.rpow_def_of_pos (by linarith)] at h1

/-- `‖Φ(n) Φ(⌈nt⌉)⁻¹‖ ≤ C t^(-b)` for all `n ≥ 1` and `t > 1`, if the eigenvalues of `A` have real
parts greater than `b ≥ 0`. -/
theorem exists_norm_Phi_ceil_le_of_one_lt (hb0 : 0 ≤ b) (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Ioi (1 : ℝ),
      ‖Phi A n * (Phi A ⌈(n : ℝ) * t⌉₊)⁻¹‖ ≤ C * t ^ (-b) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge (fun z hz ↦ hb0.trans_lt (hb z hz)) hb
  refine ⟨C, hC0, fun n hn t ht ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht1 : 1 < t := ht
  have h1 : (n : ℝ) * t ≤ ⌈(n : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 : n ≤ ⌈(n : ℝ) * t⌉₊ := by
    have h3 : (n : ℝ) ≤ ⌈(n : ℝ) * t⌉₊ := (le_mul_of_one_le_right hn0.le ht1.le).trans h1
    exact_mod_cast h3
  refine (hC n _ hn h2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)
  rw [le_div_iff₀ hn0]
  linarith

/-- If `1/2 < b < min Re z`, then `Ξ = ∫_1^∞ t^(-A) K t^(-Aᵀ) dt` solves the equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K`. -/
theorem lyapunov_integral_Ioi (hb : 1 / 2 < b) (hA : ∀ z ∈ eigenvalues A, b < z.re)
    (K : Matrix ι ι ℝ) :
    lyapunov A (∫ t in Ioi (1 : ℝ), expConj A K (-Real.log t)) = -K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_log_le_of_one_le hA
  have hS0 : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hF := integrableOn_expConj K measurableSet_Ioi hS0 (integrableOn_Ioi_rpow hb)
    fun t ht ↦ hC t (le_of_lt ht)
  have hF' : IntegrableOn (fun t ↦ lyapunov A (expConj A K (-Real.log t))) (Ioi 1) := by
    simp only [lyapunov]
    exact (hF.const_mul _).add (hF.mul_const _)
  have hlim : Tendsto (fun t : ℝ ↦ t • expConj A K (-Real.log t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ C ^ 2 * ‖K‖ * t ^ (-(2 * b - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < 2 * b - 1 by linarith)).const_mul
        (C ^ 2 * ‖K‖)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖expConj A K (-Real.log t)‖ ≤ t * ((C * t ^ (-b)) ^ 2 * ‖K‖) := by
          gcongr
          refine (norm_expConj_le _ _ _).trans ?_
          gcongr
          exact hC t ht
      _ = C ^ 2 * ‖K‖ * t ^ (-(2 * b - 1)) := by
          rw [show -(2 * b - 1) = 1 + -(2 * b) by ring, Real.rpow_add ht0, Real.rpow_one,
            rpow_neg_two_mul ht0]
          ring
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : 1 ≤ t) ↦ hasDerivAt_smul_expConj_neg_log A K (by linarith)) hF' hlim
  rw [lyapunov_integral A hF, h4]
  simp

/-- The equation `(I/2 - A) Δ + Δ (I/2 - Aᵀ) = 0` has only the solution `Δ = 0` if the eigenvalues
of `A` have real parts greater than `1/2`. -/
theorem eq_zero_of_lyapunov_eq_zero_of_lt_re (hA : ∀ z ∈ eigenvalues A, 1 / 2 < z.re)
    {Δ : Matrix ι ι ℝ} (h : lyapunov A Δ = 0) : Δ = 0 := by
  obtain ⟨b, hb, hAb⟩ := exists_gt_of_lt_re hA
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_smul_le hAb
  refine eq_zero_of_lyapunov_eq_zero h (l := atTop) (u := fun s ↦ -s) ?_
  have h1 : Tendsto (fun s : ℝ ↦ C ^ 2 * Real.exp (-((2 * b - 1) * s))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ (2 * b - 1) * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun s ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with s hs
  calc Real.exp (- -s) * ‖NormedSpace.exp ((-s) • A)‖ ^ 2
      ≤ Real.exp (- -s) * (C * Real.exp (-b * s)) ^ 2 := by
        gcongr
        exact hC s hs
    _ = C ^ 2 * Real.exp (-((2 * b - 1) * s)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- The series `∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges, and its sum divided by `n` is the
integral of the step function `t ↦ Φ(n) Φ(⌈nt⌉)⁻¹ K (Φ(n) Φ(⌈nt⌉)⁻¹)ᵀ` over `(1, ∞)`. -/
theorem hasSum_covTerm (hb : 1 / 2 < b) (hA : ∀ z ∈ eigenvalues A, b < z.re) (K : Matrix ι ι ℝ)
    {n : ℕ} (hn : 1 ≤ n)
    (hint : IntegrableOn (fun t : ℝ ↦ covTerm A K n ⌈(n : ℝ) * t⌉₊) (Ioi 1)) :
    HasSum (fun k : ℕ ↦ (n : ℝ)⁻¹ • covTerm A K n (n + k + 1))
      (∫ t in Ioi (1 : ℝ), covTerm A K n ⌈(n : ℝ) * t⌉₊) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge
    (fun z hz ↦ lt_trans (by linarith) (hA z hz)) hA
  have h1 : Summable fun k : ℕ ↦ (n : ℝ)⁻¹ • covTerm A K n (n + k + 1) := by
    have h2 : Summable fun k : ℕ ↦ ((k + (n + 1) : ℕ) : ℝ) ^ (-(2 * b)) :=
      (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-(2 * b))) (n + 1)).2
        (Real.summable_nat_rpow.2 (by linarith))
    refine Summable.of_norm_bounded
      (h2.mul_left ((n : ℝ)⁻¹ * (C ^ 2 * (n : ℝ) ^ (2 * b) * ‖K‖))) fun k ↦ ?_
    have hk0 : (0 : ℝ) < ((k + (n + 1) : ℕ) : ℝ) := by positivity
    have h3 : n + k + 1 = k + (n + 1) := by omega
    rw [norm_smul, norm_inv, Real.norm_natCast, h3]
    calc (n : ℝ)⁻¹ * ‖covTerm A K n (k + (n + 1))‖
        ≤ (n : ℝ)⁻¹ * ((C * (((k + (n + 1) : ℕ) : ℝ) / n) ^ (-b)) ^ 2 * ‖K‖) := by
          gcongr
          refine (norm_mul_mul_transpose_self_le _ _).trans ?_
          gcongr
          exact hC n _ hn (by omega)
      _ = _ := by
          rw [mul_pow, ← rpow_neg_two_mul (by positivity), Real.div_rpow hk0.le hn0.le,
            Real.rpow_neg hn0.le (2 * b), div_inv_eq_mul]
          ring
  have h4 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (n : ℝ)⁻¹ • covTerm A K n (n + k + 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), covTerm A K n ⌈(n : ℝ) * t⌉₊)) := by
    have h5 : Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ) / n) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N ↦ Nat.le_add_left N n) tendsto_id)).atTop_div_const hn0
    refine (intervalIntegral_tendsto_integral_Ioi 1 hint h5).congr fun N ↦ ?_
    have h6 := intervalIntegral_comp_ceil (covTerm A K n) hn n N
    rw [div_self hn0.ne'] at h6
    rw [h6, Finset.smul_sum]
  have h7 := h1.hasSum
  rwa [tendsto_nhds_unique h7.tendsto_sum_nat h4] at h7

/-- The covariance matrix in Theorem 1.2 (b) of the manuscript, which is denoted by `-Ξ` there: if
the eigenvalues of `A` have real parts greater than `1/2`, then
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K` has a unique solution `Ξ`, which is positive (semi)definite if `K`
is, and `(1/n) ∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → Ξ`. -/
theorem exists_supercritical_covariance {A : Matrix ι ι ℝ}
    (hA : ∀ z ∈ eigenvalues A, 1 / 2 < z.re) (K : Matrix ι ι ℝ) :
    ∃ Ξ : Matrix ι ι ℝ, lyapunov A Ξ = -K ∧ (∀ Ξ', lyapunov A Ξ' = -K → Ξ' = Ξ) ∧
      (K.PosSemidef → Ξ.PosSemidef) ∧ (K.PosDef → Ξ.PosDef) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑' k : ℕ,
        (Phi A n * (Phi A (n + k + 1))⁻¹) * K * (Phi A n * (Phi A (n + k + 1))⁻¹).transpose)
        atTop (𝓝 Ξ) := by
  obtain ⟨b, hb, hAb⟩ := exists_gt_of_lt_re hA
  have hA0 : ∀ z ∈ eigenvalues A, 0 < z.re := fun z hz ↦ by linarith [hA z hz]
  have h1 := lyapunov_integral_Ioi hb hAb K
  obtain ⟨C, -, hC⟩ := exists_norm_Phi_ceil_le_of_one_lt (by linarith) hAb
  obtain ⟨hint, h2⟩ := tendsto_setIntegral_covTerm hA0 K measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) (integrableOn_Ioi_rpow hb) hC
  have hs := fun (n : ℕ) (hn : 1 ≤ n) ↦ hasSum_covTerm hb hAb K hn (hint n hn)
  set Ξ : Matrix ι ι ℝ := ∫ t in Ioi (1 : ℝ), expConj A K (-Real.log t) with hΞ
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑' k : ℕ, covTerm A K n (n + k + 1)) atTop
      (𝓝 Ξ) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← (hs n hn).tsum_eq, tsum_const_smul'']
  have h5 : K.PosSemidef → Ξ.PosSemidef := by
    intro hK
    refine posSemidef_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine posSemidef_of_tendsto (hs n hn) (Eventually.of_forall fun s ↦ ?_)
    exact Matrix.posSemidef_sum _ fun k _ ↦ (posSemidef_mul_mul_transpose hK _).smul
      (by positivity)
  refine ⟨Ξ, h1, fun Ξ' h ↦ ?_, h5, fun hK ↦ ?_, h3⟩
  · refine sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero_of_lt_re hA ?_)
    rw [lyapunov_sub, h, h1, sub_self]
  · refine posDef_of_lyapunov (A := A) (h5 hK.posSemidef) fun v hv ↦ ?_
    rw [h1, Matrix.neg_mulVec, dotProduct_neg]
    exact neg_ne_zero.2 (hK.dotProduct_mulVec_pos hv).ne'

end RWSD
