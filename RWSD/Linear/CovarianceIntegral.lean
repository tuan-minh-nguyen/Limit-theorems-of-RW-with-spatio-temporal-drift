module

public import RWSD.Linear.Lyapunov
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of the covariance sums to an integral

Let `g(n, k) = Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ`. The sum of the terms `g(n, k) / n` over a range of
indices `k` is the integral of the step function `t ↦ g(n, ⌈nt⌉)`. By Lemma 3.1 of the manuscript,
this function converges to `t^(-A) K t^(-Aᵀ)` for every `t > 0`. We apply the dominated convergence
theorem, with a bound of the form `C t^(-2c)`. -/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

/-- The integral of a step function: `∫ h(⌈nt⌉) dt` over `(m/n, (m+N)/n]` is
`(1/n) ∑_{m < k ≤ m+N} h(k)`. -/
theorem intervalIntegral_comp_ceil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : ℕ → E) {n : ℕ} (hn : 1 ≤ n) (m N : ℕ) :
    ∫ t in ((m : ℝ) / n)..(((m + N : ℕ) : ℝ) / n), h ⌈(n : ℝ) * t⌉₊ =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range N, h (m + k + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ → ℝ := fun k ↦ ((m + k : ℕ) : ℝ) / n with ha
  have hle : ∀ k, a k ≤ a (k + 1) := fun k ↦ by
    simp only [ha]
    gcongr
    omega
  have hstep : ∀ k, EqOn (fun _ : ℝ ↦ h (m + k + 1)) (fun t : ℝ ↦ h ⌈(n : ℝ) * t⌉₊)
      (uIoc (a k) (a (k + 1))) := by
    intro k t ht
    rw [uIoc_of_le (hle k)] at ht
    have h1 : ((m + k : ℕ) : ℝ) < n * t := by
      have := (div_lt_iff₀ hn0).1 ht.1
      linarith
    have h2 : (n : ℝ) * t ≤ ((m + k + 1 : ℕ) : ℝ) := by
      have := (le_div_iff₀ hn0).1 ht.2
      rw [← add_assoc] at this
      linarith
    have h3 : ⌈(n : ℝ) * t⌉₊ = m + k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      exact ⟨by simpa using h1, h2⟩
    simp only [h3]
  have hint : ∀ k < N, IntervalIntegrable (fun t : ℝ ↦ h ⌈(n : ℝ) * t⌉₊) volume
      (a k) (a (k + 1)) := fun k _ ↦
    (intervalIntegrable_const (c := h (m + k + 1))).congr (hstep k)
  have h4 := intervalIntegral.sum_integral_adjacent_intervals hint
  have h5 : a 0 = (m : ℝ) / n := by simp [ha]
  rw [h5] at h4
  rw [← h4, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ hstep k ht),
    intervalIntegral.integral_const]
  congr 1
  simp only [ha]
  push_cast
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `k_n / n → t > 0`, then `Φ(n) Φ(k_n)⁻¹ → t^(-A)`. -/
theorem tendsto_Phi_mul_inv {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) {k : ℕ → ℕ}
    {t : ℝ} (ht : 0 < t) (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n ↦ Phi A n * (Phi A (k n))⁻¹) atTop
      (𝓝 (NormedSpace.exp ((-Real.log t) • A))) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hk1 : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    refine (hk.pos_mul_atTop ht tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn0]
  have hk2 : ∀ᶠ n in atTop, 1 ≤ k n :=
    (tendsto_natCast_atTop_iff.1 hk1).eventually (eventually_ge_atTop 1)
  -- the normalised products
  have h1 : Tendsto (fun n ↦ scaledPhi A n * (scaledPhi A (k n))⁻¹) atTop (𝓝 1) := by
    obtain ⟨-, -, -, C, -, -, hC⟩ := exists_Phi_limit hA
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ ↦ C * (1 / (n : ℝ) + 1 / (k n : ℝ))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h4 : Tendsto (fun n : ℕ ↦ 1 / (k n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hk1
      simpa using (h3.add h4).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 1, hk2] with n hn hkn
    rw [← natPow_mul_Phi_mul_inv]
    exact hC n (k n) hn hkn
  have h2 : Tendsto (fun n : ℕ ↦ Real.log n - Real.log (k n)) atTop (𝓝 (-Real.log t)) := by
    refine ((Real.continuousAt_log ht.ne').tendsto.comp hk).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hk2] with n hn hkn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hkn0 : (k n : ℝ) ≠ 0 := by positivity
    rw [Function.comp_apply, Real.log_div hkn0 hn0]
    ring
  have h3 := ((h2.smul_const A).exp).mul h1
  rw [mul_one] at h3
  exact h3.congr fun n ↦ (Phi_mul_inv_eq A n (k n)).symm

/-- `t^(-2c) = (t^(-c))²` for `t > 0`. -/
theorem rpow_neg_two_mul {t : ℝ} (ht : 0 < t) (c : ℝ) : t ^ (-(2 * c)) = (t ^ (-c)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  push_cast
  ring

/-- The matrix `t^(-A) K t^(-Aᵀ)` is integrable over a set `S` of positive numbers if
`‖t^(-A)‖ ≤ C t^(-c)` on `S` and `t^(-2c)` is integrable. -/
theorem integrableOn_expConj {A : Matrix ι ι ℝ} (K : Matrix ι ι ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {c C : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * c))) S)
    (hC : ∀ t ∈ S, ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-c)) :
    IntegrableOn (fun t ↦ expConj A K (-Real.log t)) S := by
  have h1 : ContinuousOn (fun t ↦ expConj A K (-Real.log t)) S := by
    intro t ht
    have ht0 : (0 : ℝ) < t := hS0 ht
    exact ((hasDerivAt_expConj A K _).continuousAt.comp
      (Real.continuousAt_log ht0.ne').neg).continuousWithinAt
  refine Integrable.mono' (hint.const_mul (C ^ 2 * ‖K‖)) (h1.aestronglyMeasurable hS) ?_
  refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun t ht ↦ ?_)
  have ht0 : (0 : ℝ) < t := hS0 ht
  calc ‖expConj A K (-Real.log t)‖
      ≤ ‖NormedSpace.exp ((-Real.log t) • A)‖ ^ 2 * ‖K‖ := norm_expConj_le _ _ _
    _ ≤ (C * t ^ (-c)) ^ 2 * ‖K‖ := by
        gcongr
        exact hC t ht
    _ = C ^ 2 * ‖K‖ * t ^ (-(2 * c)) := by
        rw [rpow_neg_two_mul ht0]
        ring

/-- The map `Ξ ↦ (I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` commutes with integrals. -/
theorem lyapunov_integral (A : Matrix ι ι ℝ) {S : Set ℝ} {F : ℝ → Matrix ι ι ℝ}
    (hF : IntegrableOn F S) :
    lyapunov A (∫ t in S, F t) = ∫ t in S, lyapunov A (F t) := by
  simp only [lyapunov]
  rw [integral_add, integral_const_mul_of_integrable hF, integral_mul_const_of_integrable hF]
  · exact hF.const_mul _
  · exact hF.mul_const _

/-- The terms `Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` of the covariance sums. -/
@[expose] noncomputable def covTerm (A K : Matrix ι ι ℝ) (n k : ℕ) : Matrix ι ι ℝ :=
  (Phi A n * (Phi A k)⁻¹) * K * (Phi A n * (Phi A k)⁻¹).transpose

/-- Suppose that `‖Φ(n) Φ(⌈nt⌉)⁻¹‖ ≤ C t^(-c)` for all `n ≥ 1` and `t ∈ S`, where `t^(-2c)` is
integrable over the set `S` of positive numbers. By dominated convergence, the integrals of the step
functions `t ↦ Φ(n) Φ(⌈nt⌉)⁻¹ K (Φ(n) Φ(⌈nt⌉)⁻¹)ᵀ` over `S` converge to
`∫_S t^(-A) K t^(-Aᵀ) dt`. -/
theorem tendsto_setIntegral_covTerm {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    (K : Matrix ι ι ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {c C : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * c))) S)
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ S, ‖Phi A n * (Phi A ⌈(n : ℝ) * t⌉₊)⁻¹‖ ≤ C * t ^ (-c)) :
    (∀ n : ℕ, 1 ≤ n → IntegrableOn (fun t ↦ covTerm A K n ⌈(n : ℝ) * t⌉₊) S) ∧
      Tendsto (fun n : ℕ ↦ ∫ t in S, covTerm A K n ⌈(n : ℝ) * t⌉₊) atTop
        (𝓝 (∫ t in S, expConj A K (-Real.log t))) := by
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun t : ℝ ↦ covTerm A K n ⌈(n : ℝ) * t⌉₊)
      (volume.restrict S) := fun n ↦ by
    have h1 : StronglyMeasurable (covTerm A K n) := StronglyMeasurable.of_discrete
    exact (h1.comp_measurable
      (Nat.measurable_ceil.comp (measurable_const_mul (n : ℝ)))).aestronglyMeasurable
  have hb : ∀ n : ℕ, 1 ≤ n → ∀ᵐ t ∂(volume.restrict S),
      ‖covTerm A K n ⌈(n : ℝ) * t⌉₊‖ ≤ C ^ 2 * ‖K‖ * t ^ (-(2 * c)) := by
    intro n hn
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht0 : (0 : ℝ) < t := hS0 ht
    refine (norm_mul_mul_transpose_self_le _ _).trans ?_
    calc ‖Phi A n * (Phi A ⌈(n : ℝ) * t⌉₊)⁻¹‖ ^ 2 * ‖K‖ ≤ (C * t ^ (-c)) ^ 2 * ‖K‖ := by
          gcongr
          exact hC n hn t ht
      _ = C ^ 2 * ‖K‖ * t ^ (-(2 * c)) := by
          rw [rpow_neg_two_mul ht0]
          ring
  refine ⟨fun n hn ↦ Integrable.mono' (hint.const_mul _) (hm n) (hb n hn), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ C ^ 2 * ‖K‖ * t ^ (-(2 * c)))
    (Eventually.of_forall hm) ?_ (hint.const_mul _) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using hb n hn
  · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht0 : (0 : ℝ) < t := hS0 ht
    have h1 : Tendsto (fun n : ℕ ↦ (⌈(n : ℝ) * t⌉₊ : ℝ) / n) atTop (𝓝 t) := by
      refine ((tendsto_nat_ceil_mul_div_atTop ht0.le).comp tendsto_natCast_atTop_atTop).congr
        fun n ↦ ?_
      rw [Function.comp_apply, mul_comm]
    have h2 := tendsto_Phi_mul_inv hA ht0 h1
    have h3 := (continuous_id.matrix_transpose.tendsto
      (NormedSpace.exp ((-Real.log t) • A))).comp h2
    exact (h2.mul_const K).mul h3

end RWSD
