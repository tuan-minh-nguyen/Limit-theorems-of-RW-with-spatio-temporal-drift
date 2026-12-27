module

public import RWSD.Linear.CovarianceIntegral
public import RWSD.Linear.Sums

/-! # The covariance matrix in the subcritical case

Let `A` be a real matrix whose eigenvalues have real parts in `(0, 1/2)`. We show that
`(1/n) ∑_{k=1}^n Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges to `Ξ = ∫_0^1 t^(-A) K t^(-Aᵀ) dt`, and
that `Ξ` is the unique solution of the Lyapunov equation `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = K`.

As in the manuscript, the terms with `k ≤ δn` and the integral over `(0, δ)` are bounded by
`C δ^(1-2a)`, where `max Re z < a < 1/2`. On `[δ, 1]` we use equation (66). We let first `n → ∞` and
then `δ → 0`. -/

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

/-- Equation (68) of the manuscript, the sum: if `‖Φ(n) Φ(k)⁻¹‖ ≤ C (n/k)^a` for `k ≤ n`, where
`0 ≤ a < 1/2`, then `(1/n) ∑_{k ≤ δn} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` is bounded by a multiple of
`δ^(1-2a)`, uniformly in `n`. -/
theorem norm_sum_covTerm_le {C : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (hC : ∀ k n : ℕ, 1 ≤ k → k ≤ n → ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((n : ℝ) / k) ^ a)
    (K : Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc 0 ⌊δ * n⌋₊, covTerm A K n k‖ ≤
      C ^ 2 * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha2 : 0 < 1 - 2 * a := by linarith
  have hδn : ⌊δ * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn0.le hδ1)
  have h1 : ∀ k ∈ Finset.Ioc 0 ⌊δ * n⌋₊,
      ‖covTerm A K n k‖ ≤ C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * a) * (k : ℝ) ^ (-(2 * a)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    calc ‖covTerm A K n k‖ ≤ (C * ((n : ℝ) / k) ^ a) ^ 2 * ‖K‖ := by
          refine (norm_covTerm_le _ _ _ _).trans ?_
          gcongr
          exact hC k n hk1 (hk2.trans hδn)
      _ = C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * a) * (k : ℝ) ^ (-(2 * a)) := by
          have h2 : ((n : ℝ) / k) ^ a = ((n : ℝ) / k)⁻¹ ^ (-a) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
          rw [mul_pow, h2, ← rpow_neg_two_mul (by positivity), Real.inv_rpow (by positivity),
            Real.div_rpow hn0.le hk0.le, Real.rpow_neg hn0.le]
          field_simp
  have h2 : ∑ k ∈ Finset.Ioc 0 ⌊δ * n⌋₊, (k : ℝ) ^ (-(2 * a)) ≤
      (δ * n) ^ (1 - 2 * a) / (1 - 2 * a) := by
    have h3 : Finset.Ioc 0 ⌊δ * n⌋₊ = Finset.Icc 1 ⌊δ * n⌋₊ := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [h3]
    refine (sum_rpow_neg_le (by linarith) (by linarith) _).trans ?_
    gcongr
    exact Nat.floor_le (by positivity)
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Ioc 0 ⌊δ * n⌋₊, covTerm A K n k‖
      ≤ (n : ℝ)⁻¹ * (C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * a) *
          ((δ * n) ^ (1 - 2 * a) / (1 - 2 * a))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le_of_le _ h1).trans ?_
        rw [← Finset.mul_sum]
        gcongr
    _ = C ^ 2 * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a) *
          ((n : ℝ)⁻¹ * ((n : ℝ) ^ (2 * a) * (n : ℝ) ^ (1 - 2 * a))) := by
        rw [Real.mul_rpow hδ0 hn0.le]
        ring
    _ = C ^ 2 * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a) := by
        rw [← Real.rpow_add hn0, add_sub_cancel, Real.rpow_one, inv_mul_cancel₀ hn0.ne', mul_one]

/-- Equation (68) of the manuscript, the integral: if `‖t^(-A)‖ ≤ C t^(-a)` on `(0, 1]`, where
`a < 1/2`, then the integral of `t^(-A) K t^(-Aᵀ)` over `(0, δ)` is bounded by a multiple of
`δ^(1-2a)`. -/
theorem norm_integral_expConj_le {C : ℝ} (ha : a < 1 / 2)
    (hC : ∀ t ∈ Ioc (0 : ℝ) 1, ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-a))
    (K : Matrix ι ι ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖∫ t in (0 : ℝ)..δ, expConj A K (-Real.log t)‖ ≤
      C ^ 2 * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a) := by
  have h1 := (integrableOn_expConj K measurableSet_Ioc (fun t ht ↦ ht.1)
    ((integrableOn_Ioc_rpow ha).mono_set (Ioc_subset_Ioc_right hδ1))
    fun t ht ↦ hC t ⟨ht.1, ht.2.trans hδ1⟩).2
  rw [← intervalIntegral.integral_of_le hδ0, ← intervalIntegral.integral_of_le hδ0,
    integral_rpow (Or.inl (by linarith)), neg_add_eq_sub, Real.zero_rpow (by linarith),
    sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- If `max Re z < a < 1/2`, then `Ξ = ∫_0^1 t^(-A) K t^(-Aᵀ) dt` solves the equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = K`. -/
theorem lyapunov_integral_Ioc (ha : a < 1 / 2) (hA : ∀ z ∈ eigenvalues A, z.re < a)
    (K : Matrix ι ι ℝ) :
    lyapunov A (∫ t in Ioc (0 : ℝ) 1, expConj A K (-Real.log t)) = K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_log_le hA
  have hF := (integrableOn_expConj K measurableSet_Ioc (fun t ht ↦ ht.1)
    (integrableOn_Ioc_rpow ha) hC).1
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

/-- **Equation (69)** of the manuscript: if the eigenvalues of `A` have real parts in `(0, 1/2)`,
then `(1/n) ∑_{k=1}^n Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → ∫_0^1 t^(-A) K t^(-Aᵀ) dt`. -/
theorem tendsto_subcritical_covariance {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    (hA' : ∀ z ∈ eigenvalues A, z.re < 1 / 2) (K : Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, covTerm A K n k) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, expConj A K (-Real.log t))) := by
  obtain ⟨a, ha0, ha, hAa⟩ := exists_lt_of_re_lt (show (0 : ℝ) < 1 / 2 by norm_num) hA'
  have ha2 : 0 < 1 - 2 * a := by linarith
  obtain ⟨C, -, hC⟩ := exists_norm_Phi_mul_inv_le hA hAa
  obtain ⟨C', -, hC'⟩ := exists_norm_exp_neg_log_le hAa
  have hint := (integrableOn_expConj K measurableSet_Ioc (fun t ht ↦ ht.1)
    (integrableOn_Ioc_rpow ha) hC').1
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 := Ioo_mem_nhdsGT zero_lt_one
  -- first `n → ∞`, then `δ → 0`
  refine tendsto_of_approximation (l := 𝓝[>] (0 : ℝ))
    (x' := fun δ n ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc ⌊δ * n⌋₊ ⌊1 * (n : ℝ)⌋₊, covTerm A K n k)
    (y' := fun δ ↦ ∫ t in δ..1, expConj A K (-Real.log t))
    (ε := fun δ ↦ (C ^ 2 + C' ^ 2) * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a)) ?_ ?_ ?_ ?_
  · filter_upwards [hlt] with δ hδ
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hδn : ⌊δ * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hδ.2.le)
    have h1 : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [one_mul, Nat.floor_natCast, h1, ← smul_sub, ← Finset.sum_Ioc_consecutive _
      (Nat.zero_le _) hδn, add_sub_cancel_right]
    refine (norm_sum_covTerm_le ha0.le ha hC K hn hδ.1.le hδ.2.le).trans ?_
    have := Real.rpow_nonneg hδ.1.le (1 - 2 * a)
    gcongr
    linarith [sq_nonneg C']
  · filter_upwards [hlt] with δ hδ using tendsto_compact_covariance hA K hδ.1 hδ.2.le
  · filter_upwards [hlt] with δ hδ
    have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        IntervalIntegrable (fun t ↦ expConj A K (-Real.log t)) volume a b := fun h1 h2 h3 ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).2
        (hint.mono_set (Ioc_subset_Ioc h1 h3))
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hδ.1.le hδ.2.le)
        (hi hδ.1.le hδ.2.le le_rfl), sub_add_cancel_right, norm_neg]
    refine (norm_integral_expConj_le ha hC' K hδ.1.le hδ.2.le).trans ?_
    have := Real.rpow_nonneg hδ.1.le (1 - 2 * a)
    gcongr
    linarith [sq_nonneg C]
  · have h1 : ContinuousAt (fun δ : ℝ ↦ (C ^ 2 + C' ^ 2) * ‖K‖ / (1 - 2 * a) * δ ^ (1 - 2 * a)) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr ha2.le)).const_mul _
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow ha2.ne', mul_zero] at h2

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
  obtain ⟨a, -, ha, hAa⟩ := exists_lt_of_re_lt (show (0 : ℝ) < 1 / 2 by norm_num) hA'
  have h1 := lyapunov_integral_Ioc ha hAa K
  have h3 := tendsto_subcritical_covariance hA hA' K
  set Ξ : Matrix ι ι ℝ := ∫ t in Ioc (0 : ℝ) 1, expConj A K (-Real.log t) with hΞ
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
