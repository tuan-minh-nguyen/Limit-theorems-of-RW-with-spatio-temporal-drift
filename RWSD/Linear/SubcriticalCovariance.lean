module

public import RWSD.Linear.CovarianceIntegral

/-! # The covariance matrix in the subcritical case

Let `A` be a real matrix whose eigenvalues have real parts in `(0, 1/2)`. We show that
`(1/n) ∑_{k=1}^n Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges to `Ξ = ∫_0^1 t^(-A) K t^(-Aᵀ) dt`, and
that `Ξ` is the unique solution of the Lyapunov equation `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = K`. The
integrands are bounded by `C t^(-2a)` with `max Re z < a < 1/2`. -/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {a : ℝ}

private theorem integrableOn_Ioc_rpow (ha : a < 1 / 2) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * a))) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

/-- If the eigenvalues of `A` have real parts less than `a`, then `‖t^(-A)‖ ≤ C t^(-a)` for all
`t ∈ (0, 1]`. -/
theorem exists_norm_exp_neg_log_le (ha : ∀ z ∈ eigenvalues A, z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-a) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_smul_le ha
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  have h1 := hC (-Real.log t) (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2))
  rwa [mul_neg, ← neg_mul, mul_comm (-a), ← Real.rpow_def_of_pos ht.1] at h1

/-- `‖Φ(n) Φ(⌈nt⌉)⁻¹‖ ≤ C t^(-a)` for all `n ≥ 1` and `t ∈ (0, 1]`, if the eigenvalues of `A` have
real parts in `(0, a)`. -/
theorem exists_norm_Phi_ceil_le (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (ha0 : 0 ≤ a)
    (ha : ∀ z ∈ eigenvalues A, z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖Phi A n * (Phi A ⌈(n : ℝ) * t⌉₊)⁻¹‖ ≤ C * t ^ (-a) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le hA ha
  refine ⟨C, hC0, fun n hn t ht ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := ht.1
  have h1 : 0 < ⌈(n : ℝ) * t⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2 : ⌈(n : ℝ) * t⌉₊ ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_right hn0.le ht.2)
  refine (hC _ n h1 h2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h3 : (0 : ℝ) < ⌈(n : ℝ) * t⌉₊ := by exact_mod_cast h1
  rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
  refine Real.rpow_le_rpow (by positivity) ?_ ha0
  rw [div_le_iff₀ h3, inv_mul_eq_div, le_div_iff₀ ht0]
  exact Nat.le_ceil _

/-- If `max Re z < a < 1/2`, then `Ξ = ∫_0^1 t^(-A) K t^(-Aᵀ) dt` solves the equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = K`. -/
theorem lyapunov_integral_Ioc (ha : a < 1 / 2) (hA : ∀ z ∈ eigenvalues A, z.re < a)
    (K : Matrix ι ι ℝ) :
    lyapunov A (∫ t in Ioc (0 : ℝ) 1, expConj A K (-Real.log t)) = K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_log_le hA
  have hF := integrableOn_expConj K measurableSet_Ioc (fun t ht ↦ ht.1)
    (integrableOn_Ioc_rpow ha) hC
  have hF' : IntegrableOn (fun t ↦ lyapunov A (expConj A K (-Real.log t))) (Ioc 0 1) := by
    simp only [lyapunov]
    exact (hF.const_mul _).add (hF.mul_const _)
  have hcont : ContinuousOn (fun t : ℝ ↦ t • expConj A K (-Real.log t)) (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h1 : Tendsto (fun t : ℝ ↦ C ^ 2 * ‖K‖ * t ^ (1 - 2 * a)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have h2 : ContinuousAt (fun t : ℝ ↦ C ^ 2 * ‖K‖ * t ^ (1 - 2 * a)) 0 :=
          (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).const_mul _
        have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1))
        rwa [Real.zero_rpow (by linarith), mul_zero] at h3
      rw [ContinuousWithinAt, zero_smul]
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [zero_smul, norm_zero, Real.zero_rpow (by linarith), mul_zero]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖expConj A K (-Real.log t)‖
            ≤ t * ((C * t ^ (-a)) ^ 2 * ‖K‖) := by
              gcongr
              refine (norm_expConj_le _ _ _).trans ?_
              gcongr
              exact hC t ⟨ht0, ht.2⟩
          _ = C ^ 2 * ‖K‖ * t ^ (1 - 2 * a) := by
              rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one, rpow_neg_two_mul ht0]
              ring
    · exact (hasDerivAt_smul_expConj_neg_log A K ht0).continuousAt.continuousWithinAt
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun t ht ↦ hasDerivAt_smul_expConj_neg_log A K ht.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hF')
  rw [lyapunov_integral A hF, ← intervalIntegral.integral_of_le zero_le_one, h4]
  simp

/-- The equation `(I/2 - A) Δ + Δ (I/2 - Aᵀ) = 0` has only the solution `Δ = 0` if the eigenvalues
of `A` have real parts less than `1/2`. -/
theorem eq_zero_of_lyapunov_eq_zero_of_re_lt (hA : ∀ z ∈ eigenvalues A, z.re < 1 / 2)
    {Δ : Matrix ι ι ℝ} (h : lyapunov A Δ = 0) : Δ = 0 := by
  obtain ⟨a, -, ha, hAa⟩ := exists_lt_of_re_lt (show (0 : ℝ) < 1 / 2 by norm_num) hA
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_smul_le hAa
  refine eq_zero_of_lyapunov_eq_zero h (l := atTop) (u := fun s ↦ s) ?_
  have h1 : Tendsto (fun s : ℝ ↦ C ^ 2 * Real.exp (-((1 - 2 * a) * s))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ (1 - 2 * a) * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun s ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with s hs
  calc Real.exp (-s) * ‖NormedSpace.exp (s • A)‖ ^ 2
      ≤ Real.exp (-s) * (C * Real.exp (a * s)) ^ 2 := by
        gcongr
        exact hC s hs
    _ = C ^ 2 * Real.exp (-((1 - 2 * a) * s)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- The covariance matrix in Theorem 1.2 (a) of the manuscript: if the eigenvalues of `A` have real
parts in `(0, 1/2)`, then `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = K` has a unique solution `Ξ`, which is
positive (semi)definite if `K` is, and
`(1/n) ∑_{k=1}^n Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → Ξ`. -/
theorem exists_subcritical_covariance {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    (hA' : ∀ z ∈ eigenvalues A, z.re < 1 / 2) (K : Matrix ι ι ℝ) :
    ∃ Ξ : Matrix ι ι ℝ, lyapunov A Ξ = K ∧ (∀ Ξ', lyapunov A Ξ' = K → Ξ' = Ξ) ∧
      (K.PosSemidef → Ξ.PosSemidef) ∧ (K.PosDef → Ξ.PosDef) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
        (Phi A n * (Phi A k)⁻¹) * K * (Phi A n * (Phi A k)⁻¹).transpose) atTop (𝓝 Ξ) := by
  obtain ⟨a, ha0, ha, hAa⟩ := exists_lt_of_re_lt (show (0 : ℝ) < 1 / 2 by norm_num) hA'
  have h1 := lyapunov_integral_Ioc ha hAa K
  obtain ⟨C, -, hC⟩ := exists_norm_Phi_ceil_le hA ha0.le hAa
  have h2 := (tendsto_setIntegral_covTerm hA K measurableSet_Ioc (fun t ht ↦ ht.1)
    (integrableOn_Ioc_rpow ha) hC).2
  set Ξ : Matrix ι ι ℝ := ∫ t in Ioc (0 : ℝ) 1, expConj A K (-Real.log t) with hΞ
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, covTerm A K n k) atTop
      (𝓝 Ξ) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h4 := intervalIntegral_comp_ceil (covTerm A K n) hn 0 n
    rw [zero_add, Nat.cast_zero, zero_div, div_self hn0] at h4
    rw [← intervalIntegral.integral_of_le zero_le_one, h4, Finset.range_eq_Ico]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, ← zero_add 1, ← Finset.sum_Ico_add']
    simp only [zero_add]
  have h5 : K.PosSemidef → Ξ.PosSemidef := by
    intro hK
    refine posSemidef_of_tendsto h3 (Eventually.of_forall fun n ↦ ?_)
    exact (Matrix.posSemidef_sum _ fun k _ ↦ posSemidef_mul_mul_transpose hK _).smul
      (by positivity)
  refine ⟨Ξ, h1, fun Ξ' h ↦ ?_, h5, fun hK ↦ ?_, h3⟩
  · refine sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero_of_re_lt hA' ?_)
    rw [lyapunov_sub, h, h1, sub_self]
  · refine posDef_of_lyapunov (A := A) (h5 hK.posSemidef) fun v hv ↦ ?_
    rw [h1]
    exact (hK.dotProduct_mulVec_pos hv).ne'

end RWSD
