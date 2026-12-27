module

public import RWSD.Linear.Lyapunov
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The covariance sums over compact intervals

Let `g(n, k) = Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ`. By Lemma 3.1 of the manuscript, `Φ(n) Φ(k)⁻¹` differs
from `t^(-A)` with `t = k / n` by at most `C / n` if `t` stays in a compact subset of `(0, ∞)`. We
compare the sum of the terms `g(n, k) / n` with an integral over intervals of length `1 / n`, and
obtain equation (66) of the manuscript: for `0 < u ≤ v`,
`(1/n) ∑_{⌊un⌋ < k ≤ ⌊vn⌋} g(n, k) → ∫_u^v t^(-A) K t^(-Aᵀ) dt`. -/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

/-! ### Sums as integrals of step functions -/

section StepFunction

variable {E : Type*} [NormedAddCommGroup E] (h : ℕ → E) {n : ℕ}

omit [NormedAddCommGroup E] in
private theorem eqOn_comp_ceil (hn : 1 ≤ n) (k : ℕ) :
    EqOn (fun _ : ℝ ↦ h (k + 1)) (fun t : ℝ ↦ h ⌈(n : ℝ) * t⌉₊)
      (uIoc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro t ht
  rw [uIoc_of_le (by gcongr; omega)] at ht
  have h1 : (k : ℝ) < n * t := by
    have := (div_lt_iff₀ hn0).1 ht.1
    linarith
  have h2 : (n : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
    have := (le_div_iff₀ hn0).1 ht.2
    linarith
  have h3 : ⌈(n : ℝ) * t⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    exact ⟨by simpa using h1, h2⟩
  simp only [h3]

private theorem intervalIntegrable_comp_ceil_succ (hn : 1 ≤ n) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ h ⌈(n : ℝ) * t⌉₊) volume ((k : ℝ) / n)
      (((k + 1 : ℕ) : ℝ) / n) :=
  (intervalIntegrable_const (c := h (k + 1))).congr (eqOn_comp_ceil h hn k)

/-- The step function `t ↦ h(⌈nt⌉)` is integrable over `(m/n, m'/n]`. -/
theorem intervalIntegrable_comp_ceil (hn : 1 ≤ n) {m m' : ℕ} (hm : m ≤ m') :
    IntervalIntegrable (fun t : ℝ ↦ h ⌈(n : ℝ) * t⌉₊) volume ((m : ℝ) / n) ((m' : ℝ) / n) :=
  IntervalIntegrable.trans_iterate_Ico (a := fun k : ℕ ↦ (k : ℝ) / n) hm fun k _ ↦
    intervalIntegrable_comp_ceil_succ h hn k

/-- The integral of a step function: `∫ h(⌈nt⌉) dt` over `(m/n, m'/n]` is
`(1/n) ∑_{m < k ≤ m'} h(k)`. -/
theorem intervalIntegral_comp_ceil [NormedSpace ℝ E] [CompleteSpace E] (hn : 1 ≤ n) {m m' : ℕ}
    (hm : m ≤ m') :
    ∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), h ⌈(n : ℝ) * t⌉₊ =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc m m', h k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction m', hm using Nat.le_induction with
  | base => simp
  | succ m' hm ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_comp_ceil h hn hm)
      (intervalIntegrable_comp_ceil_succ h hn m'), ih, Finset.sum_Ioc_succ_top hm, smul_add,
      ← intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun t ht ↦ eqOn_comp_ceil h hn m' ht),
      intervalIntegral.integral_const]
    congr 2
    push_cast
    field_simp
    ring

end StepFunction

/-! ### The function `t ↦ t^(-A) K t^(-Aᵀ)` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `t^(-2c) = (t^(-c))²` for `t > 0`. -/
theorem rpow_neg_two_mul {t : ℝ} (ht : 0 < t) (c : ℝ) : t ^ (-(2 * c)) = (t ^ (-c)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  push_cast
  ring

/-- The function `t ↦ t^(-A) K t^(-Aᵀ)` is bounded and Lipschitz continuous on `[u, v]` if
`0 < u`, since its derivative is bounded there. -/
theorem exists_lipschitz_expConj_neg_log (A K : Matrix ι ι ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t ∈ Icc u v, ‖expConj A K (-Real.log t)‖ ≤ C) ∧
      ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
        ‖expConj A K (-Real.log s) - expConj A K (-Real.log t)‖ ≤ C * |s - t| := by
  set F' : ℝ → Matrix ι ι ℝ := fun t ↦ (-t⁻¹) •
    (A * expConj A K (-Real.log t) + expConj A K (-Real.log t) * A.transpose) with hF'
  have hd : ∀ t ∈ Icc u v, HasDerivAt (fun t ↦ expConj A K (-Real.log t)) (F' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-t⁻¹) t :=
      (Real.hasDerivAt_log (hu.trans_le ht.1).ne').neg
    exact (hasDerivAt_expConj A K (-Real.log t)).scomp t h1
  have hc : ContinuousOn (fun t ↦ expConj A K (-Real.log t)) (Icc u v) := fun t ht ↦
    (hd t ht).continuousAt.continuousWithinAt
  have hc' : ContinuousOn F' (Icc u v) := by
    have h0 : ContinuousOn (fun t : ℝ ↦ -t⁻¹) (Icc u v) :=
      (continuousOn_id.inv₀ fun t ht ↦ (hu.trans_le ht.1).ne').neg
    exact h0.smul ((continuousOn_const.mul hc).add (hc.mul continuousOn_const))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun t ht ↦ (hC₁ t ht).trans
    ((le_max_left _ _).trans (le_max_left _ _)), fun s hs t ht ↦ ?_⟩
  refine ((convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hd x hx).hasDerivWithinAt) hC₂ ht hs).trans ?_
  rw [Real.norm_eq_abs]
  gcongr
  exact (le_max_right _ _).trans (le_max_left _ _)

/-- The matrix `t^(-A) K t^(-Aᵀ)` is integrable over a set `S` of positive numbers if
`‖t^(-A)‖ ≤ C t^(-c)` on `S` and `t^(-2c)` is integrable. -/
theorem integrableOn_expConj {A : Matrix ι ι ℝ} (K : Matrix ι ι ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {c C : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * c))) S)
    (hC : ∀ t ∈ S, ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-c)) :
    IntegrableOn (fun t ↦ expConj A K (-Real.log t)) S ∧
      ‖∫ t in S, expConj A K (-Real.log t)‖ ≤ C ^ 2 * ‖K‖ * ∫ t in S, t ^ (-(2 * c)) := by
  have h1 : ContinuousOn (fun t ↦ expConj A K (-Real.log t)) S := by
    intro t ht
    have ht0 : (0 : ℝ) < t := hS0 ht
    exact ((hasDerivAt_expConj A K _).continuousAt.comp
      (Real.continuousAt_log ht0.ne').neg).continuousWithinAt
  have h2 : ∀ᵐ t ∂(volume.restrict S), ‖expConj A K (-Real.log t)‖ ≤
      C ^ 2 * ‖K‖ * t ^ (-(2 * c)) := by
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
  refine ⟨Integrable.mono' (hint.const_mul (C ^ 2 * ‖K‖)) (h1.aestronglyMeasurable hS) h2, ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul _) h2

/-- The map `Ξ ↦ (I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` commutes with integrals. -/
theorem lyapunov_integral (A : Matrix ι ι ℝ) {S : Set ℝ} {F : ℝ → Matrix ι ι ℝ}
    (hF : IntegrableOn F S) :
    lyapunov A (∫ t in S, F t) = ∫ t in S, lyapunov A (F t) := by
  simp only [lyapunov]
  rw [integral_add, integral_const_mul_of_integrable hF, integral_mul_const_of_integrable hF]
  · exact hF.const_mul _
  · exact hF.mul_const _

/-! ### The covariance sums -/

/-- The terms `Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` of the covariance sums. -/
@[expose] noncomputable def covTerm (A K : Matrix ι ι ℝ) (n k : ℕ) : Matrix ι ι ℝ :=
  (Phi A n * (Phi A k)⁻¹) * K * (Phi A n * (Phi A k)⁻¹).transpose

theorem norm_covTerm_le (A K : Matrix ι ι ℝ) (n k : ℕ) :
    ‖covTerm A K n k‖ ≤ ‖Phi A n * (Phi A k)⁻¹‖ ^ 2 * ‖K‖ :=
  norm_mul_mul_transpose_self_le _ _

/-- A consequence of Lemma 3.1 of the manuscript: `‖Φ(n) Φ(k)⁻¹ - (k/n)^(-A)‖ ≤ C / n` for all
`n, k` with `u ≤ k / n ≤ v`, where `0 < u`. -/
theorem exists_norm_Phi_mul_inv_sub_le {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → (k : ℝ) / n ∈ Icc u v →
      ‖NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A)‖ ≤ C ∧
      ‖Phi A n * (Phi A k)⁻¹ - NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A)‖ ≤ C / n := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  obtain ⟨-, -, -, C₁, hC₁0, -, hC₁⟩ := exists_Phi_limit hA
  have hc : ContinuousOn (fun t : ℝ ↦ NormedSpace.exp ((-Real.log t) • A)) (Icc u v) := by
    intro t ht
    have h1 : ContinuousAt (fun t : ℝ ↦ (-Real.log t) • A) t :=
      (Real.continuousAt_log (hu.trans_le ht.1).ne').neg.smul_const A
    exact (NormedSpace.exp_continuous.continuousAt.comp h1).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C₂| + |C₂| * (C₁ * (1 + u⁻¹)), by positivity, fun n k hn hk ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by
    have h1 := (le_div_iff₀ hn0).1 hk.1
    exact (by positivity : 0 < u * n).trans_le h1
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hb := (hC₂ _ hk).trans (le_abs_self C₂)
  have h0 : 0 ≤ |C₂| * (C₁ * (1 + u⁻¹)) := by positivity
  refine ⟨hb.trans (by linarith), ?_⟩
  have h1 : Phi A n * (Phi A k)⁻¹ - NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A) =
      NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A) *
        (natPow k A * natPow n (-A) * Phi A n * (Phi A k)⁻¹ - 1) := by
    rw [Phi_mul_inv_eq, natPow_mul_Phi_mul_inv, mul_sub, mul_one, Real.log_div hk0.ne' hn0.ne',
      neg_sub]
  have h2 : 1 / (k : ℝ) ≤ u⁻¹ / n := by
    have h3 := (le_div_iff₀ hn0).1 hk.1
    rw [div_le_div_iff₀ hk0 hn0, one_mul, inv_mul_eq_div, le_div_iff₀ hu]
    linarith
  rw [h1]
  calc ‖NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A) *
        (natPow k A * natPow n (-A) * Phi A n * (Phi A k)⁻¹ - 1)‖
      ≤ |C₂| * (C₁ * (1 / n + 1 / k)) :=
        (norm_mul_le _ _).trans (mul_le_mul hb (hC₁ n k hn hk1) (norm_nonneg _) (abs_nonneg _))
    _ ≤ |C₂| * (C₁ * (1 / n + u⁻¹ / n)) := by gcongr
    _ = |C₂| * (C₁ * (1 + u⁻¹)) / n := by ring
    _ ≤ (|C₂| + |C₂| * (C₁ * (1 + u⁻¹))) / n := by
        gcongr
        linarith [abs_nonneg C₂]

/-- The terms of the covariance sums differ from `t^(-A) K t^(-Aᵀ)` with `t = k / n` by at most
`C / n` for all `n, k` with `u ≤ k / n ≤ v`, where `0 < u`. -/
theorem exists_norm_covTerm_sub_le {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    (K : Matrix ι ι ℝ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → (k : ℝ) / n ∈ Icc u v →
      ‖covTerm A K n k - expConj A K (-Real.log ((k : ℝ) / n))‖ ≤ C / n := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_sub_le hA hu v
  refine ⟨C * ‖K‖ * (3 * C), by positivity, fun n k hn hk ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := hC n k hn hk
  set Y := NormedSpace.exp ((-Real.log ((k : ℝ) / n)) • A) with hY
  set X := Phi A n * (Phi A k)⁻¹ with hX
  have h3 : ‖X‖ ≤ 2 * C := by
    have h4 : ‖X - Y‖ ≤ C := h2.trans (div_le_self hC0 hn1)
    calc ‖X‖ = ‖(X - Y) + Y‖ := by rw [sub_add_cancel]
      _ ≤ ‖X - Y‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ 2 * C := by linarith
  have h5 : covTerm A K n k - expConj A K (-Real.log ((k : ℝ) / n)) =
      (X - Y) * K * X.transpose + Y * K * (X - Y).transpose := by
    rw [covTerm, expConj, Matrix.transpose_sub]
    simp only [sub_mul, mul_sub]
    abel
  rw [h5]
  calc ‖(X - Y) * K * X.transpose + Y * K * (X - Y).transpose‖
      ≤ ‖X - Y‖ * ‖K‖ * ‖X‖ + ‖Y‖ * ‖K‖ * ‖X - Y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_mul_le _ _).trans ?_
          rw [l2_opNorm_transpose]
          gcongr
          exact norm_mul_le _ _
        · refine (norm_mul_le _ _).trans ?_
          rw [l2_opNorm_transpose]
          gcongr
          exact norm_mul_le _ _
    _ ≤ C / n * ‖K‖ * (2 * C) + C * ‖K‖ * (C / n) := by gcongr
    _ = C * ‖K‖ * (3 * C) / n := by ring

/-- **Equation (66)** of the manuscript: for `0 < u ≤ v`,
`(1/n) ∑_{⌊un⌋ < k ≤ ⌊vn⌋} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → ∫_u^v t^(-A) K t^(-Aᵀ) dt`. We compare the
sum with the integral over intervals of length `1/n`; the two boundary intervals contribute at most
`C / n`. -/
theorem tendsto_compact_covariance {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    (K : Matrix ι ι ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊, covTerm A K n k) atTop
      (𝓝 (∫ t in u..v, expConj A K (-Real.log t))) := by
  have hu2 : 0 < u / 2 := half_pos hu
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_covTerm_sub_le hA K hu2 v
  obtain ⟨C₂, hC₂0, hb, hl⟩ := exists_lipschitz_expConj_neg_log A K hu2 v
  set F : ℝ → Matrix ι ι ℝ := fun t ↦ expConj A K (-Real.log t) with hF
  have hFc : ContinuousOn F (Icc (u / 2) v) := by
    intro t ht
    exact ((hasDerivAt_expConj A K _).continuousAt.comp
      (Real.continuousAt_log (hu2.trans_le ht.1).ne').neg).continuousWithinAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((C₁ + C₂) * v + 2 * C₂))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 / u⌉₊] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hun : 1 / (n : ℝ) ≤ u / 2 := by
    have h1 : 2 / u ≤ n := Nat.ceil_le.1 hn2
    rw [div_le_iff₀ hu] at h1
    rw [div_le_iff₀ hn0]
    linarith
  set m := ⌊u * n⌋₊ with hm
  set m' := ⌊v * n⌋₊ with hm'
  have hmm : m ≤ m' := Nat.floor_le_floor (by gcongr)
  -- the boundary points
  have ha : (m : ℝ) / n ≤ u := (div_le_iff₀ hn0).2 (Nat.floor_le (by positivity))
  have ha' : u - 1 / n ≤ (m : ℝ) / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
    exact (Nat.lt_floor_add_one _).le
  have hb1 : (m' : ℝ) / n ≤ v :=
    (div_le_iff₀ hn0).2 (Nat.floor_le (mul_nonneg (hu.le.trans huv) hn0.le))
  have hb2 : v - 1 / n ≤ (m' : ℝ) / n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
    exact (Nat.lt_floor_add_one _).le
  have hab : (m : ℝ) / n ≤ (m' : ℝ) / n := by gcongr
  have ha2 : u / 2 ≤ (m : ℝ) / n := by linarith
  have hFi : ∀ {a b : ℝ}, u / 2 ≤ a → a ≤ v → u / 2 ≤ b → b ≤ v → IntervalIntegrable F volume a b :=
    fun h1 h2 h3 h4 ↦ (hFc.mono (uIcc_subset_Icc ⟨h1, h2⟩ ⟨h3, h4⟩)).intervalIntegrable
  -- the intervals of length `1 / n`
  have h1 : ‖(∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), covTerm A K n ⌈(n : ℝ) * t⌉₊) -
      ∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), F t‖ ≤ (C₁ + C₂) / n * v := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_comp_ceil _ hn hmm)
      (hFi ha2 (ha.trans huv) (ha2.trans hab) hb1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C₁ + C₂) / n)
      fun t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le hab] at ht
      have ht0 : 0 < t := hu2.trans_le (ha2.trans ht.1.le)
      set k := ⌈(n : ℝ) * t⌉₊ with hk
      have h2 : t ≤ (k : ℝ) / n := by
        rw [le_div_iff₀ hn0, mul_comm]
        exact Nat.le_ceil _
      have h3 : (k : ℝ) / n ≤ t + 1 / n := by
        rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn0]
        have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * t by positivity)
        linarith
      have h4 : (k : ℝ) / n ≤ v := by
        refine le_trans ?_ hb1
        have h5 : k ≤ m' := Nat.ceil_le.2 (by
          have := (le_div_iff₀ hn0).1 ht.2
          linarith)
        gcongr
      have h5 : (k : ℝ) / n ∈ Icc (u / 2) v := ⟨(ha2.trans ht.1.le).trans h2, h4⟩
      have h6 : t ∈ Icc (u / 2) v := ⟨ha2.trans ht.1.le, h2.trans h4⟩
      calc ‖covTerm A K n k - F t‖ = ‖(covTerm A K n k - F ((k : ℝ) / n)) +
            (F ((k : ℝ) / n) - F t)‖ := by rw [sub_add_sub_cancel]
        _ ≤ C₁ / n + C₂ * |(k : ℝ) / n - t| :=
            (norm_add_le _ _).trans (add_le_add (hC₁ n k hn h5) (hl _ h5 _ h6))
        _ ≤ C₁ / n + C₂ * (1 / n) := by
            gcongr
            rw [abs_of_nonneg (by linarith)]
            linarith
        _ = (C₁ + C₂) / n := by ring
    · rw [abs_of_nonneg (by linarith)]
      gcongr
      have : 0 ≤ (m : ℝ) / n := by positivity
      linarith
  -- the boundary intervals
  have h2 : ‖(∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), F t) - ∫ t in u..v, F t‖ ≤ 2 * C₂ / n := by
    have hv2 : u / 2 ≤ v := by linarith
    rw [intervalIntegral.integral_interval_sub_interval_comm
      (hFi ha2 (ha.trans huv) (ha2.trans hab) hb1) (hFi (by linarith) huv hv2 le_rfl)
      (hFi ha2 (ha.trans huv) (by linarith) huv)]
    have h3 : ∀ {a b : ℝ}, u / 2 ≤ a → a ≤ b → b ≤ v → b - 1 / n ≤ a →
        ‖∫ t in a..b, F t‖ ≤ C₂ * (1 / n) := fun {a b} h4 h5 h6 h7 ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₂) fun t ht ↦ ?_).trans ?_
      · rw [uIoc_of_le h5] at ht
        exact hb t ⟨h4.trans ht.1.le, ht.2.trans h6⟩
      · rw [abs_of_nonneg (by linarith)]
        gcongr
        linarith
    refine (norm_sub_le _ _).trans ((add_le_add (h3 ha2 ha huv ha')
      (h3 (ha2.trans hab) hb1 le_rfl hb2)).trans (le_of_eq ?_))
    ring
  rw [← intervalIntegral_comp_ceil (covTerm A K n) hn hmm]
  calc _ = ‖((∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), covTerm A K n ⌈(n : ℝ) * t⌉₊) -
          ∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), F t) +
        ((∫ t in ((m : ℝ) / n)..((m' : ℝ) / n), F t) - ∫ t in u..v, F t)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ (C₁ + C₂) / n * v + 2 * C₂ / n := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ((C₁ + C₂) * v + 2 * C₂) / n := by ring

/-- To prove `x_n → y`, we may first let `n → ∞` in an approximation `x_{δ,n}` and then let `δ`
tend to its limit: `x_n → y` if `‖x_n - x_{δ,n}‖ ≤ ε(δ)`, `x_{δ,n} → y_δ` as `n → ∞`,
`‖y_δ - y‖ ≤ ε(δ)` and `ε(δ) → 0`. -/
theorem tendsto_of_approximation {E : Type*} [SeminormedAddCommGroup E] {l : Filter ℝ} [l.NeBot]
    {x : ℕ → E} {x' : ℝ → ℕ → E} {y : E} {y' : ℝ → E} {ε : ℝ → ℝ}
    (h1 : ∀ᶠ δ in l, ∀ᶠ n in atTop, ‖x n - x' δ n‖ ≤ ε δ)
    (h2 : ∀ᶠ δ in l, Tendsto (x' δ) atTop (𝓝 (y' δ))) (h3 : ∀ᶠ δ in l, ‖y' δ - y‖ ≤ ε δ)
    (h4 : Tendsto ε l (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨δ, h5, h6, h7, h8⟩ := (h1.and (h2.and (h3.and
    (h4.eventually (gt_mem_nhds (show 0 < η / 3 by positivity)))))).exists
  obtain ⟨N, hN⟩ :=
    (h5.and ((Metric.tendsto_nhds.1 h6) (η / 3) (by positivity))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h9, h10⟩ := hN n hn.le
  rw [dist_eq_norm] at h10 ⊢
  calc ‖x n - y‖ = ‖(x n - x' δ n) + (x' δ n - y' δ) + (y' δ - y)‖ := by
        congr 1
        abel
    _ ≤ ‖x n - x' δ n‖ + ‖x' δ n - y' δ‖ + ‖y' δ - y‖ := norm_add₃_le
    _ < η := by linarith

end RWSD
