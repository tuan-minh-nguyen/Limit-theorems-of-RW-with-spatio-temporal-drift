module

public import RWSD.Nonlinear.Basic
public import RWSD.Probability.RobbinsSiegmund
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Almost sure bounds for the walk

This file contains Lemma 3.1 and Lemma 3.8 of the manuscript. In both lemmas the Robbins–Siegmund
theorem is applied to `Z_n = ‖S_n‖² / n^θ`, with `θ = 1 + 2ε` above the critical line and with
`θ = 2γ + 2ε` below it. The estimate of the drift by Young's inequality is the same, and we carry it
out for every exponent `θ > 1` such that `θ + (2β - 1 - α) / (1 - α) > 1`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

/-! ### Two inequalities for real numbers -/

/-- `(n / (n+1))^θ ≤ 1 - θ / (n+1) + θ² / (2 (n+1)²)`. -/
theorem div_rpow_le {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    ((n : ℝ) / (n + 1)) ^ θ ≤ 1 - θ / (n + 1) + θ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set y : ℝ := θ / (n + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : (n : ℝ) / (n + 1) ≤ Real.exp (-(1 / ((n : ℝ) + 1))) := by
    have h2 := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    refine le_trans (le_of_eq ?_) h2
    field_simp
    ring
  have h3 : ((n : ℝ) / (n + 1)) ^ θ ≤ Real.exp (-y) := by
    refine (Real.rpow_le_rpow (by positivity) h1 hθ).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    rw [hy]
    ring
  have h4 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    have h5 := Real.quadratic_le_exp_of_nonneg hy0
    have h6 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) h6]
    refine le_trans ?_ h5
    rw [inv_le_iff_one_le_mul₀ h6]
    nlinarith [sq_nonneg (y ^ 2)]
  refine (h3.trans h4).trans (le_of_eq ?_)
  rw [hy, div_pow]
  field_simp

/-- The estimate of the drift by Young's inequality: for `n ≥ 1` and `w ≥ 0`,
`n^(-β) w^(α+1) / (n+1)^θ ≤ θ / (4n) · w² / n^θ + C n^(-s)` with
`s = θ + (2β - 1 - α) / (1 - α)` and `C = (4/θ)^((α+1)/(1-α))`. -/
theorem young_drift {α β θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ} (hw : 0 ≤ w) :
    ((n : ℝ) ^ β)⁻¹ * w ^ (α + 1) / ((n : ℝ) + 1) ^ θ ≤
      θ / (4 * n) * (w ^ 2 / (n : ℝ) ^ θ) +
        (4 / θ) ^ ((α + 1) / (1 - α)) * (n : ℝ) ^ (-(θ + (2 * β - 1 - α) / (1 - α))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1α : 0 < 1 - α := by linarith
  have hα1' : 0 < α + 1 := by linarith
  set m : ℝ := θ / (4 * n) with hm
  have hm0 : 0 < m := by positivity
  set x : ℝ := m * (w ^ 2 / (n : ℝ) ^ θ) with hx
  have hx0 : 0 ≤ x := by positivity
  set B : ℝ := ((n : ℝ) ^ θ / m) ^ ((α + 1) / 2) * (n : ℝ) ^ (-(β + θ)) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the left-hand side in terms of `x`
  have h1 : w ^ (α + 1) = x ^ ((α + 1) / 2) * ((n : ℝ) ^ θ / m) ^ ((α + 1) / 2) := by
    rw [← Real.mul_rpow hx0 (by positivity)]
    have h2 : x * ((n : ℝ) ^ θ / m) = w ^ 2 := by
      rw [hx]
      have := (Real.rpow_pos_of_pos hn0 θ).ne'
      field_simp
    rw [h2, ← Real.rpow_two, ← Real.rpow_mul hw]
    congr 1
    ring
  have h2 : ((n : ℝ) ^ β)⁻¹ * w ^ (α + 1) / ((n : ℝ) + 1) ^ θ ≤ x ^ ((α + 1) / 2) * B := by
    calc ((n : ℝ) ^ β)⁻¹ * w ^ (α + 1) / ((n : ℝ) + 1) ^ θ
        ≤ ((n : ℝ) ^ β)⁻¹ * w ^ (α + 1) / (n : ℝ) ^ θ := by
          gcongr
          linarith
      _ = x ^ ((α + 1) / 2) * B := by
          rw [h1, hB, Real.rpow_neg hn0.le, Real.rpow_add hn0]
          have h3 := (Real.rpow_pos_of_pos hn0 β).ne'
          have h4 := (Real.rpow_pos_of_pos hn0 θ).ne'
          field_simp
  -- Young's inequality with the exponents `2 / (α+1)` and `2 / (1-α)`
  have hpq : (2 / (α + 1)).HolderConjugate (2 / (1 - α)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ hα1']
      linarith
    · field_simp
      ring
  have h3 := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx0 ((α + 1) / 2)) hB0 hpq
  have h4 : (x ^ ((α + 1) / 2)) ^ (2 / (α + 1)) = x := by
    rw [← Real.rpow_mul hx0, show (α + 1) / 2 * (2 / (α + 1)) = 1 by field_simp, Real.rpow_one]
  have h5 : B ^ (2 / (1 - α)) =
      (4 / θ) ^ ((α + 1) / (1 - α)) * (n : ℝ) ^ (-(θ + (2 * β - 1 - α) / (1 - α))) := by
    have h6 : (n : ℝ) ^ θ / m = (4 / θ) * (n : ℝ) ^ (θ + 1) := by
      rw [hm, Real.rpow_add hn0, Real.rpow_one]
      field_simp
    rw [hB, h6, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le, mul_assoc,
      ← Real.rpow_add hn0]
    congr 2
    · field_simp
    · field_simp
      ring
  rw [h4, h5] at h3
  refine (h2.trans h3).trans (add_le_add ?_ ?_)
  · refine div_le_self hx0 ?_
    rw [le_div_iff₀ hα1']
    linarith
  · refine div_le_self (by positivity) ?_
    rw [le_div_iff₀ h1α]
    linarith

/-! ### The bound for the walk -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α β : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- Let `θ > 1` and `θ + (2β - 1 - α) / (1 - α) > 1`. Then almost surely `‖S_n‖² ≤ C n^θ` for all
`n ≥ 1`, with a random constant `C`. -/
theorem NonlinearAssumption.ae_norm_walk_sq_le (hα : 0 < α) (hα1 : α < 1)
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) {θ : ℝ}
    (hθ : 1 < θ) (hs : 1 < θ + (2 * β - 1 - α) / (1 - α)) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖walk X n ω‖ ^ 2 ≤ C * (n : ℝ) ^ θ := by
  have hθ0 : 0 < θ := one_pos.trans hθ
  have htr : 0 ≤ Sig.trace := h.posDef.posSemidef.trace_nonneg
  set s : ℝ := θ + (2 * β - 1 - α) / (1 - α) with hs'
  set K : ℝ := (4 / θ) ^ ((α + 1) / (1 - α)) with hK
  have hK0 : 0 ≤ K := by positivity
  set Z : ℕ → Ω → ℝ := fun n ω ↦ ‖walk X n ω‖ ^ 2 / (n : ℝ) ^ θ with hZ
  have hZ0 : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦ by positivity
  have hZm : ∀ n, Measurable[history X hX n] (Z n) := fun n ↦
    (((measurable_norm (α := Vec d)).pow_const 2).div_const ((n : ℝ) ^ θ)).comp
      (measurable_walk_history hX le_rfl)
  have hZi : ∀ n, Integrable (Z n) μ := fun n ↦
    ((hm.memLp_two_walk hX n).integrable_norm_pow two_ne_zero).div_const _
  -- the coefficients in the Robbins-Siegmund theorem
  set a : ℕ → ℝ := fun n ↦ θ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2) with ha
  set b : ℕ → ℝ := fun n ↦ if n = 0 then ∫ ω, Z 1 ω ∂μ else
    2 * (K * (n : ℝ) ^ (-s)) + Sig.trace * ((n : ℝ) + 1) ^ (-θ) with hb
  set Y : ℕ → Ω → ℝ := fun n ω ↦ (θ * ((n : ℝ) - 1) / (2 * n * (n + 1))) * Z n ω with hY
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ by
    simp only [hb]
    split_ifs
    · exact integral_nonneg fun ω ↦ hZ0 1 ω
    · positivity
  have hY0 : ∀ n ω, 0 ≤ Y n ω := fun n ω ↦ by
    refine mul_nonneg ?_ (hZ0 n ω)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
  have hstep : ∀ n, μ[Z (n + 1) | history X hX n] ≤ᵐ[μ]
      fun ω ↦ (1 + a n) * Z n ω + b n - Y n ω := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : μ[Z (0 + 1) | history X hX 0] = fun _ ↦ ∫ ω, Z 1 ω ∂μ := by
        rw [history_zero, condExp_bot]
      rw [h1]
      refine ae_of_all _ fun ω ↦ ?_
      have h2 : Z 0 ω = 0 := by simp [hZ]
      simp [h2, hb, hY]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : Z (n + 1) = (((n : ℝ) + 1) ^ θ)⁻¹ • fun ω ↦ ‖walk X (n + 1) ω‖ ^ 2 := by
        funext ω
        simp only [hZ, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [h1]
      filter_upwards [condExp_smul (((n : ℝ) + 1) ^ θ)⁻¹ (fun ω ↦ ‖walk X (n + 1) ω‖ ^ 2)
        (history X hX n), h.condExp_norm_walk_sq hα hm hn] with ω h2 h3
      rw [h2, Pi.smul_apply, h3, smul_eq_mul]
      have h4 := young_drift (β := β) hα hα1 hθ0 hn (norm_nonneg (walk X n ω))
      have h5 := mul_le_mul_of_nonneg_right (div_rpow_le hθ0.le n) (hZ0 n ω)
      have h6 : (((n : ℝ) + 1) ^ θ)⁻¹ * ‖walk X n ω‖ ^ 2 = ((n : ℝ) / (n + 1)) ^ θ * Z n ω := by
        rw [Real.div_rpow hn0.le (by positivity)]
        simp only [hZ]
        have := (Real.rpow_pos_of_pos hn0 θ).ne'
        field_simp
      have h7 : (((n : ℝ) + 1) ^ θ)⁻¹ * (‖walk X n ω‖ ^ 2 +
            2 * (((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ (α + 1)) + Sig.trace) =
          ((n : ℝ) / (n + 1)) ^ θ * Z n ω +
            2 * (((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ (α + 1) / ((n : ℝ) + 1) ^ θ) +
            Sig.trace * ((n : ℝ) + 1) ^ (-θ) := by
        rw [← h6, Real.rpow_neg (by positivity)]
        ring
      rw [h7]
      have h8 : b n = 2 * (K * (n : ℝ) ^ (-s)) + Sig.trace * ((n : ℝ) + 1) ^ (-θ) := by
        simp only [hb]
        rw [if_neg hn.ne']
      have h9 : (1 + a n) * Z n ω - Y n ω =
          (1 - θ / (n + 1) + θ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) * Z n ω +
            2 * (θ / (4 * n) * Z n ω) := by
        simp only [ha, hY]
        field_simp
        ring
      have h10 : (1 + a n) * Z n ω + b n - Y n ω =
          ((1 + a n) * Z n ω - Y n ω) + b n := by ring
      rw [h10, h9, h8]
      have h11 : θ / (4 * n) * (‖walk X n ω‖ ^ 2 / (n : ℝ) ^ θ) = θ / (4 * n) * Z n ω := rfl
      rw [h11] at h4
      linarith
  have hsa : Summable a := by
    have h1 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      have h2 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using h2
    refine (h1.mul_left (θ ^ 2 / 2)).congr fun n ↦ ?_
    simp only [ha]
    field_simp
  have hsb : Summable b := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
    have h2 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-θ) := by
      have h3 := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow (p := -θ).2 (by linarith))
      simpa using h3
    have h3 : Summable fun n : ℕ ↦ 2 * (K * (n : ℝ) ^ (-s)) + Sig.trace * ((n : ℝ) + 1) ^ (-θ) :=
      ((h1.mul_left K).mul_left 2).add (h2.mul_left _)
    refine (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 h3).congr fun n ↦ ?_)
    simp only [hb]
    rw [if_neg n.succ_ne_zero]
  have hRS := robbins_siegmund (μ := μ) (ℱ := history X hX) (Z := Z) (a := fun n _ ↦ a n)
    (b := fun n _ ↦ b n) (Y := Y) hZm (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun n ↦ (hZm n).const_mul _) hZ0 (fun n _ ↦ by positivity) (fun n _ ↦ hb0 n) hY0 hZi hstep
  filter_upwards [hRS] with ω hω
  obtain ⟨⟨z, hz⟩, -⟩ := hω hsa hsb
  obtain ⟨C, hC⟩ := hz.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Z n ω ≤ max C 0 := (hC ⟨n, rfl⟩).trans (le_max_left _ _)
  rwa [hZ, div_le_iff₀ (Real.rpow_pos_of_pos hn0 θ)] at h1

/-- **Lemma 3.1.** Let `α < 2β - 1`. For every `ε > 0` there is almost surely a constant `C` with
`‖S_n‖ ≤ C n^(1/2 + ε)` for all `n ≥ 1`. -/
theorem NonlinearAssumption.ae_norm_walk_le_above (hα : 0 < α) (hα1 : α < 1)
    (hαβ : α < 2 * β - 1) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖walk X n ω‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  have h1 : 0 < (2 * β - 1 - α) / (1 - α) := div_pos (by linarith) (by linarith)
  filter_upwards [h.ae_norm_walk_sq_le hα hα1 hm (θ := 1 + 2 * ε) (by linarith) (by linarith)]
    with ω ⟨C, hC0, hC⟩
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_sq (norm_nonneg (walk X n ω))]
  refine (Real.sqrt_le_sqrt (hC n hn)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hC0, Real.sqrt_eq_rpow ((n : ℝ) ^ (1 + 2 * ε)), ← Real.rpow_mul hn0.le]
  congr 2
  ring

/-- **Lemma 3.8.** Let `2β - 1 < α` and `γ = (1 - β) / (1 - α)`. For every `ε > 0` there is almost
surely a constant `C` with `‖n^(-γ) S_n‖ ≤ C n^ε` for all `n ≥ 1`. -/
theorem NonlinearAssumption.ae_norm_walk_le_below (hα : 0 < α) (hα1 : α < 1)
    (hαβ : 2 * β - 1 < α) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-((1 - β) / (1 - α))) * ‖walk X n ω‖ ≤ C * (n : ℝ) ^ ε := by
  have h1α : 0 < 1 - α := by linarith
  set γ : ℝ := (1 - β) / (1 - α) with hγ
  have hγ1 : 1 / 2 < γ := by
    rw [hγ, lt_div_iff₀ h1α]
    linarith
  have h1 : (2 * β - 1 - α) / (1 - α) = 1 - 2 * γ := by
    rw [hγ]
    field_simp
    ring
  filter_upwards [h.ae_norm_walk_sq_le hα hα1 hm (θ := 2 * γ + 2 * ε) (by linarith)
    (by rw [h1]; linarith)] with ω ⟨C, hC0, hC⟩
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ‖walk X n ω‖ ≤ Real.sqrt C * (n : ℝ) ^ (γ + ε) := by
    rw [← Real.sqrt_sq (norm_nonneg (walk X n ω))]
    refine (Real.sqrt_le_sqrt (hC n hn)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC0, Real.sqrt_eq_rpow ((n : ℝ) ^ (2 * γ + 2 * ε)), ← Real.rpow_mul hn0.le]
    congr 2
    ring
  calc (n : ℝ) ^ (-γ) * ‖walk X n ω‖ ≤ (n : ℝ) ^ (-γ) * (Real.sqrt C * (n : ℝ) ^ (γ + ε)) := by
        gcongr
    _ = Real.sqrt C * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ (γ + ε)) := by ring
    _ = Real.sqrt C * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn0]
        congr 2
        ring

end RWSD
