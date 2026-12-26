module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Logarithmic sums

Let `z` be a complex number with `Re z = 1`, and let `q ∈ ℕ`. We show that
`∑_{k=1}^n k^(-z) (log k)^q` is `(log n)^(q+1) / (q+1) + O(1)` if `z = 1`, and `O(1 + (log n)^q)` if
`z ≠ 1`. This is the estimate of the logarithmic sums in the critical case in Section 3 of the
manuscript, where `z = 1 + iω`.

The derivative of `t^(-z) (log t)^q` is `O(t^(-3/2))`, and hence the sum differs from the integral
`∫_1^n t^(-z) (log t)^q dt` by a bounded term. For `z = 1` the integral is explicit, and for `z ≠ 1`
we integrate by parts and use induction on `q`. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace RWSD

/-- The function `t ↦ t^(-z) (log t)^q`, where `t^(-z) = e^{-z log t}`. -/
@[expose] noncomputable def logPow (z : ℂ) (q : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(Real.log t : ℂ) * z) * (Real.log t : ℂ) ^ q

/-- `t^(-1) · t^(-z) (log t)^q = t^(-(z+1)) (log t)^q`. -/
theorem inv_mul_logPow (z : ℂ) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ)⁻¹ * logPow z q t = logPow (z + 1) q t := by
  have h1 : (t : ℂ)⁻¹ = Complex.exp (-(Real.log t : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log ht,
      Complex.ofReal_inv]
  rw [logPow, logPow, h1, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `|t^(-z) (log t)^q| = t^(-Re z) (log t)^q` for `t ≥ 1`. -/
theorem norm_logPow (z : ℂ) (q : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖logPow z q t‖ = Real.exp (-Real.log t * z.re) * Real.log t ^ q := by
  rw [logPow, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg ht)]
  congr 2
  simp

/-- The derivative of `t^(-z) (log t)^q` is `-z t^(-z-1) (log t)^q + q t^(-z-1) (log t)^(q-1)`. -/
theorem hasDerivAt_logPow (z : ℂ) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPow z q) (-z * logPow (z + 1) q t + q * logPow (z + 1) (q - 1) t) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Real.log t : ℂ) * z))
      (Complex.exp (-(Real.log t : ℂ) * z) * (-((t⁻¹ : ℝ) : ℂ) * z)) t :=
    (h1.neg.mul_const z).cexp
  refine (h2.mul (h1.pow q)).congr_deriv ?_
  rw [← inv_mul_logPow z q ht, ← inv_mul_logPow z (q - 1) ht, logPow, logPow, Pi.pow_apply]
  push_cast
  ring

theorem continuousOn_logPow (z : ℂ) (q : ℕ) : ContinuousOn (logPow z q) (Ici 1) := fun _ ht ↦
  (hasDerivAt_logPow z q (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt

theorem intervalIntegrable_logPow (z : ℂ) (q : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (logPow z q) volume a b :=
  ((continuousOn_logPow z q).mono fun _ ht ↦ (le_inf ha hb).trans ht.1).intervalIntegrable

/-- `t^(-2) (log t)^q ≤ C t^(-3/2)` for `t ≥ 1`. -/
private theorem exp_mul_log_pow_le (q : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-Real.log t * 2) * Real.log t ^ q ≤ 2 ^ q * q.factorial * t ^ (-(3 / 2 : ℝ)) := by
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.pow_div_factorial_le_exp (Real.log t / 2) (by positivity) q
  have h2 : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ h2, div_pow, div_le_iff₀ (by positivity)] at h1
  rw [Real.rpow_def_of_pos (by linarith)]
  calc Real.exp (-Real.log t * 2) * Real.log t ^ q
      ≤ Real.exp (-Real.log t * 2) * (Real.exp (Real.log t / 2) * q.factorial * 2 ^ q) := by
        gcongr
    _ = 2 ^ q * q.factorial * (Real.exp (-Real.log t * 2) * Real.exp (Real.log t / 2)) := by ring
    _ = 2 ^ q * q.factorial * Real.exp (Real.log t * -(3 / 2)) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- If `Re z = 1`, then the derivative of `t^(-z) (log t)^q` is bounded by `C t^(-3/2)` for
`t ≥ 1`. -/
theorem exists_norm_deriv_logPow_le {z : ℂ} (hz : z.re = 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖-z * logPow (z + 1) q t + q * logPow (z + 1) (q - 1) t‖ ≤ C * t ^ (-(3 / 2 : ℝ)) := by
  refine ⟨‖z‖ * (2 ^ q * q.factorial) + q * (2 ^ (q - 1) * (q - 1).factorial), by positivity,
    fun t ht ↦ ?_⟩
  have h1 : ∀ p : ℕ, ‖logPow (z + 1) p t‖ ≤ 2 ^ p * p.factorial * t ^ (-(3 / 2 : ℝ)) := by
    intro p
    rw [norm_logPow _ _ ht, Complex.add_re, hz, Complex.one_re, one_add_one_eq_two]
    exact exp_mul_log_pow_le p ht
  calc ‖-z * logPow (z + 1) q t + q * logPow (z + 1) (q - 1) t‖
      ≤ ‖z‖ * ‖logPow (z + 1) q t‖ + q * ‖logPow (z + 1) (q - 1) t‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast]
    _ ≤ ‖z‖ * (2 ^ q * q.factorial * t ^ (-(3 / 2 : ℝ))) +
        q * (2 ^ (q - 1) * (q - 1).factorial * t ^ (-(3 / 2 : ℝ))) := by
        gcongr
        · exact h1 q
        · exact h1 (q - 1)
    _ = _ := by ring

/-- Comparison of a sum with an integral: if `Re z = 1`, then
`∑_{k=1}^n k^(-z) (log k)^q = ∫_1^n t^(-z) (log t)^q dt + O(1)`. -/
theorem exists_norm_sum_sub_integral_le {z : ℂ} (hz : z.re = 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n, logPow z q k - ∫ t in (1 : ℝ)..n, logPow z q t‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_deriv_logPow_le hz q
  have hs : Summable fun k : ℕ ↦ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left C
  have h0 : ∀ k : ℕ, 0 ≤ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := fun k ↦ by positivity
  -- one interval of length one
  have h1 : ∀ k : ℕ, 1 ≤ k → ‖logPow z q ((k + 1 : ℕ) : ℝ) -
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), logPow z q t‖ ≤ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
    have h2 : ∀ t ∈ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ‖logPow z q ((k + 1 : ℕ) : ℝ) - logPow z q t‖ ≤ C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro t ht
      have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hasDerivAt_logPow z q
          (show 0 < s by linarith [hs.1])).hasDerivWithinAt)
        (fun s hs ↦ (hC s (hk1.trans hs.1)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 (by norm_num)) hC0))
        (convex_Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ht (right_mem_Icc.2 hk2)
      refine h3.trans (mul_le_of_le_one_right (h0 k) ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      have := ht.1
      push_cast
      linarith
    have h4 : logPow z q ((k + 1 : ℕ) : ℝ) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), logPow z q t =
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (logPow z q ((k + 1 : ℕ) : ℝ) - logPow z q t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_logPow z q hk1 (hk1.trans hk2)), intervalIntegral.integral_const]
      simp
    rw [h4]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * (k : ℝ) ^ (-(3 / 2 : ℝ))) fun t ht ↦ ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le hk2] at ht
      exact h2 t ⟨ht.1.le, ht.2⟩
    · push_cast
      simp
  refine ⟨‖logPow z q 1‖ + ∑' k : ℕ, C * (k : ℝ) ^ (-(3 / 2 : ℝ)),
    add_nonneg (norm_nonneg _) (tsum_nonneg h0), fun n hn ↦ ?_⟩
  have h5 : ‖∑ k ∈ Finset.Icc 1 n, logPow z q k - ∫ t in (1 : ℝ)..n, logPow z q t‖ ≤
      ‖logPow z q 1‖ + ∑ k ∈ Finset.range n, C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
        intervalIntegral.integral_same, sub_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ h0 k)
    | succ n hn ih =>
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.le_succ
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_logPow z q le_rfl hn1)
          (intervalIntegrable_logPow z q hn1 (hn1.trans hn2)), add_sub_add_comm, ← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add ih (h1 n hn))
  exact h5.trans (add_le_add le_rfl (hs.sum_le_tsum _ fun k _ ↦ h0 k))

/-- `∫_1^b t^(-1) (log t)^q dt = (log b)^(q+1) / (q+1)`. -/
theorem integral_logPow_one (q : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, logPow 1 q t = (Real.log b : ℂ) ^ (q + 1) / (q + 1) := by
  have hq : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast q.succ_ne_zero
  have h1 : ∀ t ∈ uIcc 1 b, HasDerivAt (fun t : ℝ ↦ logPow 0 (q + 1) t / (q + 1))
      (logPow 1 q t) t := by
    intro t ht
    rw [uIcc_of_le hb] at ht
    refine ((hasDerivAt_logPow 0 (q + 1) (by linarith [ht.1])).div_const _).congr_deriv ?_
    rw [zero_add, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (intervalIntegrable_logPow 1 q le_rfl hb)]
  simp [logPow]

/-- Integration by parts: with `w = z - 1`,
`w ∫_1^b t^(-z) (log t)^q dt = q ∫_1^b t^(-z) (log t)^(q-1) dt - [t^(-w) (log t)^q]_1^b`. -/
theorem sub_one_mul_integral_logPow (z : ℂ) (q : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    (z - 1) * ∫ t in (1 : ℝ)..b, logPow z q t =
      q * (∫ t in (1 : ℝ)..b, logPow z (q - 1) t) -
        (logPow (z - 1) q b - logPow (z - 1) q 1) := by
  have h1 : ∀ t ∈ uIcc 1 b, HasDerivAt (logPow (z - 1) q)
      (-(z - 1) * logPow z q t + q * logPow z (q - 1) t) t := by
    intro t ht
    rw [uIcc_of_le hb] at ht
    have h2 := hasDerivAt_logPow (z - 1) q (show 0 < t by linarith [ht.1])
    rwa [sub_add_cancel] at h2
  have h3 := intervalIntegrable_logPow z q le_rfl hb
  have h4 := intervalIntegrable_logPow z (q - 1) le_rfl hb
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((h3.const_mul _).add (h4.const_mul _))
  rw [intervalIntegral.integral_add (h3.const_mul _) (h4.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h5
  rw [← h5]
  ring

/-- If `Re z = 1` and `z ≠ 1`, then `∫_1^b t^(-z) (log t)^q dt = O(1 + (log b)^q)`. -/
theorem exists_norm_integral_logPow_le {z : ℂ} (hz : z.re = 1) (hz1 : z ≠ 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b →
      ‖∫ t in (1 : ℝ)..b, logPow z q t‖ ≤ C * (1 + Real.log b ^ q) := by
  have hw : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
  have hw0 : (z - 1).re = 0 := by simp [hz]
  -- the boundary terms
  have h1 : ∀ (q : ℕ) (b : ℝ), 1 ≤ b →
      ‖logPow (z - 1) q b - logPow (z - 1) q 1‖ ≤ 1 + Real.log b ^ q := by
    intro q b hb
    refine (norm_sub_le _ _).trans ?_
    rw [norm_logPow _ _ hb, norm_logPow _ _ le_rfl, hw0, mul_zero, mul_zero, Real.exp_zero,
      one_mul, one_mul, Real.log_one, add_comm]
    gcongr
    exact pow_le_one₀ le_rfl zero_le_one
  induction q with
  | zero =>
    refine ⟨‖z - 1‖⁻¹, by positivity, fun b hb ↦ ?_⟩
    have h2 := sub_one_mul_integral_logPow z 0 hb
    rw [Nat.cast_zero, zero_mul, zero_sub] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, norm_neg] at h3
    rw [inv_mul_eq_div, le_div_iff₀ hw, mul_comm, h3]
    exact h1 0 b hb
  | succ q ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨‖z - 1‖⁻¹ * ((q + 1) * (2 * C) + 1), by positivity, fun b hb ↦ ?_⟩
    have hl : 0 ≤ Real.log b := Real.log_nonneg hb
    have h2 := sub_one_mul_integral_logPow z (q + 1) hb
    rw [Nat.add_sub_cancel] at h2
    have h3 := congrArg norm h2
    rw [norm_mul] at h3
    have h4 : Real.log b ^ q ≤ 1 + Real.log b ^ (q + 1) := by
      rcases le_total (Real.log b) 1 with h | h
      · exact (pow_le_one₀ hl h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h q.le_succ).trans (le_add_of_nonneg_left zero_le_one)
    have h5 : 0 ≤ Real.log b ^ (q + 1) := by positivity
    rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hw, mul_comm, h3]
    calc _ ≤ ‖((q + 1 : ℕ) : ℂ)‖ * ‖∫ t in (1 : ℝ)..b, logPow z q t‖ +
          ‖logPow (z - 1) (q + 1) b - logPow (z - 1) (q + 1) 1‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ (q + 1) * (C * (1 + Real.log b ^ q)) + (1 + Real.log b ^ (q + 1)) := by
          rw [Complex.norm_natCast]
          push_cast
          gcongr
          · exact hC b hb
          · exact h1 (q + 1) b hb
      _ ≤ (q + 1) * (C * (2 * (1 + Real.log b ^ (q + 1)))) + (1 + Real.log b ^ (q + 1)) := by
          gcongr
          linarith
      _ = _ := by ring

/-- The logarithmic sums for `z = 1`:
`∑_{k=1}^n k^(-1) (log k)^q = (log n)^(q+1) / (q+1) + O(1)`. -/
theorem exists_norm_logSum_sub_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n, logPow 1 q k - (Real.log n : ℂ) ^ (q + 1) / (q + 1)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sum_sub_integral_le Complex.one_re q
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  rw [← integral_logPow_one q (by exact_mod_cast hn)]
  exact hC n hn

/-- The logarithmic sums for `Re z = 1` and `z ≠ 1`:
`∑_{k=1}^n k^(-z) (log k)^q = O(1 + (log n)^q)`. -/
theorem exists_norm_logSum_le {z : ℂ} (hz : z.re = 1) (hz1 : z ≠ 1) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∑ k ∈ Finset.Icc 1 n, logPow z q k‖ ≤ C * (1 + Real.log n ^ q) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sum_sub_integral_le hz q
  obtain ⟨D, hD0, hD⟩ := exists_norm_integral_logPow_le hz hz1 q
  refine ⟨C + D, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n ^ q := pow_nonneg (Real.log_nonneg hn1) q
  have h1 : ∑ k ∈ Finset.Icc 1 n, logPow z q k =
      (∑ k ∈ Finset.Icc 1 n, logPow z q k - ∫ t in (1 : ℝ)..n, logPow z q t) +
        ∫ t in (1 : ℝ)..n, logPow z q t := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add (hC n hn) (hD n hn1)).trans ?_)
  nlinarith [mul_nonneg hC0 hl]

/-- Let `Re z = 1` and `q ≤ p`. After division by `(log n)^(p+1)`, the sums
`∑_{k=1}^n k^(-z) (log k)^q` converge to `1 / (p+1)` if `z = 1` and `q = p`, and to `0`
otherwise. -/
theorem tendsto_logSum {z : ℂ} (hz : z.re = 1) {q p : ℕ} (hq : q ≤ p) :
    Tendsto (fun n : ℕ ↦ ((Real.log n : ℂ) ^ (p + 1))⁻¹ * ∑ k ∈ Finset.Icc 1 n, logPow z q k)
      atTop (𝓝 (if z = 1 ∧ q = p then ((p : ℂ) + 1)⁻¹ else 0)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : ∀ j : ℕ, 0 < j → Tendsto (fun n : ℕ ↦ (Real.log n ^ j)⁻¹) atTop (𝓝 0) :=
    fun j hj ↦ ((tendsto_pow_atTop hj.ne').comp hlog).inv_tendsto_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < Real.log n :=
    (eventually_ge_atTop 1).and (hlog.eventually (eventually_gt_atTop 0))
  -- `(log n)^j / (log n)^(p+1)` tends to zero for `j ≤ p`
  have hquot : ∀ j : ℕ, j ≤ p →
      Tendsto (fun n : ℕ ↦ (Real.log n ^ (p + 1))⁻¹ * Real.log n ^ j) atTop (𝓝 0) := by
    intro j hj
    refine (hinv (p + 1 - j) (by omega)).congr' ?_
    filter_upwards [hpos] with n hn
    have h1 : p + 1 = (p + 1 - j) + j := by omega
    have h2 : Real.log n ^ j ≠ 0 := (pow_pos hn.2 j).ne'
    conv_rhs => rw [h1, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  by_cases hz1 : z = 1
  · subst hz1
    obtain ⟨C, hC0, hC⟩ := exists_norm_logSum_sub_le q
    have h1 : Tendsto (fun n : ℕ ↦ ((Real.log n : ℂ) ^ (p + 1))⁻¹ *
        (∑ k ∈ Finset.Icc 1 n, logPow 1 q k - (Real.log n : ℂ) ^ (q + 1) / (q + 1)))
        atTop (𝓝 0) := by
      have h2 := (hinv (p + 1) p.succ_pos).mul_const C
      rw [zero_mul] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [hpos] with n hn
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn.2]
      have := hn.2
      gcongr
      exact hC n hn.1
    have h3 : Tendsto (fun n : ℕ ↦ ((Real.log n : ℂ) ^ (p + 1))⁻¹ *
        ((Real.log n : ℂ) ^ (q + 1) / (q + 1))) atTop
        (𝓝 (if (1 : ℂ) = 1 ∧ q = p then ((p : ℂ) + 1)⁻¹ else 0)) := by
      by_cases hqp : q = p
      · subst hqp
        rw [if_pos ⟨rfl, rfl⟩]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hpos] with n hn
        have h4 : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast hn.2.ne'
        field_simp
      · rw [if_neg (fun h ↦ hqp h.2)]
        have h5 := (Complex.continuous_ofReal.tendsto 0).comp (hquot (q + 1) (by omega))
        have h6 := h5.div_const ((q : ℂ) + 1)
        rw [Complex.ofReal_zero, zero_div] at h6
        refine h6.congr fun n ↦ ?_
        simp only [Function.comp_apply]
        push_cast
        ring
    have h7 := h1.add h3
    rw [zero_add] at h7
    refine h7.congr fun n ↦ ?_
    ring
  · rw [if_neg (fun h ↦ hz1 h.1)]
    obtain ⟨C, hC0, hC⟩ := exists_norm_logSum_le hz hz1 q
    have h2 := ((hinv (p + 1) p.succ_pos).add (hquot q hq)).const_mul C
    rw [add_zero, mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hpos] with n hn
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn.2]
    have h3 := hn.2
    calc (Real.log n ^ (p + 1))⁻¹ * ‖∑ k ∈ Finset.Icc 1 n, logPow z q k‖
        ≤ (Real.log n ^ (p + 1))⁻¹ * (C * (1 + Real.log n ^ q)) := by
          gcongr
          exact hC n hn.1
      _ = _ := by ring

end RWSD
