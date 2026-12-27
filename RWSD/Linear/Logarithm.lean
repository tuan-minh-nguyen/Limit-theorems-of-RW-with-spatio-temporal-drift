module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The logarithm `log(1 + X)` in a Banach algebra

For `‖X‖ < 1` the series `log(1 + X) = ∑_{ℓ ≥ 1} (-1)^(ℓ+1) X^ℓ / ℓ` converges. We show that
`exp(log(1 + X)) = 1 + X` and `‖log(1 + X) - X‖ ≤ ‖X‖²` for `‖X‖ ≤ 1/2`. These facts are used for
the matrices `X = A / j` in the proof of Lemma 3.1 of the manuscript. -/

public section

open Filter Set
open scoped Topology

namespace RWSD

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The series `log(1 + X) = ∑_{ℓ ≥ 1} (-1)^(ℓ+1) X^ℓ / ℓ`, where the index is shifted by one. -/
@[expose] noncomputable def logOneAdd (X : 𝔸) : 𝔸 :=
  ∑' l : ℕ, ((-1) ^ l / ((l : ℝ) + 1)) • X ^ (l + 1)

@[simp]
theorem logOneAdd_zero : logOneAdd (0 : 𝔸) = 0 := by
  simp [logOneAdd]

/-- If `Y` commutes with `X`, then it commutes with `log(1 + X)`. -/
theorem commute_logOneAdd {X Y : 𝔸} (h : Commute Y X) : Commute Y (logOneAdd X) :=
  Commute.tsum_right _ fun l ↦ (h.pow_right (l + 1)).smul_right _

variable [CompleteSpace 𝔸]

/-- The chain rule for the exponential of a curve whose values commute. -/
theorem hasDerivAt_exp_of_commute {g : ℝ → 𝔸} {g' : 𝔸} {t : ℝ} (hg : HasDerivAt g g' t)
    (hc : ∀ s, Commute (g t) (g s)) :
    HasDerivAt (fun s ↦ NormedSpace.exp (g s)) (NormedSpace.exp (g t) * g') t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ _
  have h1 : HasDerivAt (fun s ↦ NormedSpace.exp (g s - g t)) g' t := by
    have h2 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (g t - g t) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    have h3 := h2.comp_hasDerivAt t (hg.sub_const (g t))
    rwa [one_apply_eq_self] at h3
  have h3 : (fun s ↦ NormedSpace.exp (g s)) =
      fun s ↦ NormedSpace.exp (g t) * NormedSpace.exp (g s - g t) := by
    funext s
    rw [← NormedSpace.exp_add_of_commute ((hc s).sub_right (Commute.refl _)), add_sub_cancel]
  rw [h3]
  exact h1.const_mul _

omit [CompleteSpace 𝔸] in
/-- The terms of the series of `log(1 + sX)` and their derivatives. -/
private theorem hasDerivAt_logTerm (X : 𝔸) (l : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((-1) ^ l / ((l : ℝ) + 1)) • (s • X) ^ (l + 1))
      (((-1) ^ l * s ^ l) • X ^ (l + 1)) s := by
  have h1 := ((hasDerivAt_pow (l + 1) s).smul_const (X ^ (l + 1))).const_smul
    ((-1) ^ l / ((l : ℝ) + 1))
  have h2 : (fun s : ℝ ↦ ((-1) ^ l / ((l : ℝ) + 1)) • (s • X) ^ (l + 1)) =
      fun s : ℝ ↦ ((-1) ^ l / ((l : ℝ) + 1)) • (s ^ (l + 1) • X ^ (l + 1)) := by
    funext s
    rw [smul_pow]
  rw [h2]
  refine h1.congr_deriv ?_
  have h4 : ((l : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_smul]
  congr 1
  push_cast
  field_simp

/-- The derivative of `log(1 + tX)` is `X (1 + tX)⁻¹ = X ∑_ℓ (-tX)^ℓ` if `‖tX‖ < 1`. -/
theorem hasDerivAt_logOneAdd_smul {X : 𝔸} {t : ℝ} (ht : ‖t • X‖ < 1) :
    HasDerivAt (fun s : ℝ ↦ logOneAdd (s • X)) (X * ∑' l : ℕ, (-(t • X)) ^ l) t := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between ht
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  -- differentiation of the series on the interval `{s : ‖sX‖ < ρ}`
  set U : Set ℝ := (fun s : ℝ ↦ s • X) ⁻¹' Metric.ball 0 ρ with hU
  have hUo : IsOpen U := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hlin : IsLinearMap ℝ fun s : ℝ ↦ s • X := IsLinearMap.isLinearMap_smul' X
  have hUc : IsPreconnected U := ((convex_ball (0 : 𝔸) ρ).is_linear_preimage hlin).isPreconnected
  have hmem : ∀ s ∈ U, ‖s • X‖ < ρ := fun s hs ↦ by simpa [hU] using hs
  have hbound : ∀ (l : ℕ) (s : ℝ), s ∈ U → ‖((-1 : ℝ) ^ l * s ^ l) • X ^ (l + 1)‖ ≤
      ‖X‖ * ρ ^ l := fun l s hs ↦ by
    calc ‖((-1 : ℝ) ^ l * s ^ l) • X ^ (l + 1)‖ ≤ |s| ^ l * ‖X‖ ^ (l + 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
            one_mul]
          gcongr
          exact norm_pow_le' X (Nat.succ_pos l)
      _ = ‖X‖ * ‖s • X‖ ^ l := by
          rw [norm_smul, Real.norm_eq_abs]
          ring
      _ ≤ ‖X‖ * ρ ^ l := by
          gcongr
          exact (hmem s hs).le
  have hu : Summable fun l : ℕ ↦ ‖X‖ * ρ ^ l := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
  have h0 : (0 : ℝ) ∈ U := by simp [hU, hρ0]
  have hs0 : Summable fun l : ℕ ↦ ((-1) ^ l / ((l : ℝ) + 1)) • ((0 : ℝ) • X) ^ (l + 1) := by
    simp
  have htU : t ∈ U := by simpa [hU] using hρ
  have h1 : HasDerivAt (fun s : ℝ ↦ ∑' l : ℕ, ((-1) ^ l / ((l : ℝ) + 1)) • (s • X) ^ (l + 1))
      (∑' l : ℕ, ((-1 : ℝ) ^ l * t ^ l) • X ^ (l + 1)) t :=
    hasDerivAt_tsum_of_isPreconnected hu hUo hUc (fun l s _ ↦ hasDerivAt_logTerm X l s) hbound h0
      hs0 htU
  have h2 : ∑' l : ℕ, ((-1 : ℝ) ^ l * t ^ l) • X ^ (l + 1) = X * ∑' l : ℕ, (-(t • X)) ^ l := by
    have h3 : Summable fun l : ℕ ↦ (-(t • X)) ^ l :=
      summable_geometric_of_norm_lt_one (by rwa [norm_neg])
    rw [← h3.tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [← neg_smul, smul_pow, neg_pow t l, mul_smul_comm, ← pow_succ']
  rw [← h2]
  exact h1

/-- `exp(log(1 + X)) = 1 + X` for `‖X‖ < 1`. -/
theorem exp_logOneAdd {X : 𝔸} (hX : ‖X‖ < 1) : NormedSpace.exp (logOneAdd X) = 1 + X := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ _
  -- the derivative of `exp(-log(1 + tX)) (1 + tX)` vanishes
  set f : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (-logOneAdd (t • X)) * (1 + t • X) with hf
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 t := by
    intro t ht
    have ht1 : ‖t • X‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hX
    have hc : ∀ s : ℝ, Commute (-logOneAdd (t • X)) (-logOneAdd (s • X)) := fun s ↦ by
      have h1 : Commute (logOneAdd (t • X)) X :=
        (commute_logOneAdd ((Commute.refl X).smul_right t)).symm
      exact (commute_logOneAdd (h1.smul_right s)).neg_left.neg_right
    have h1 := hasDerivAt_exp_of_commute (hasDerivAt_logOneAdd_smul ht1).neg hc
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X t := by
      simpa using ((hasDerivAt_id t).smul_const X).const_add (1 : 𝔸)
    refine (h1.mul h2).congr_deriv ?_
    have h3 : (∑' l : ℕ, (-(t • X)) ^ l) * (1 + t • X) = 1 := by
      have h4 := geom_series_mul_neg (-(t • X)) (by rwa [norm_neg])
      rwa [sub_neg_eq_add] at h4
    rw [mul_assoc, neg_mul, mul_assoc X, h3, mul_one, ← mul_add, neg_add_cancel, mul_zero]
  have h1 := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simp only [hf, one_smul, zero_smul, logOneAdd_zero, neg_zero, NormedSpace.exp_zero, add_zero,
    mul_one] at h1
  calc NormedSpace.exp (logOneAdd X) = NormedSpace.exp (logOneAdd X) *
        (NormedSpace.exp (-logOneAdd X) * (1 + X)) := by rw [h1, mul_one]
    _ = 1 + X := by
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_right),
          add_neg_cancel, NormedSpace.exp_zero, one_mul]

/-- `‖log(1 + X) - X‖ ≤ ‖X‖²` for `‖X‖ ≤ 1/2`. -/
theorem norm_logOneAdd_sub_le {X : 𝔸} (hX : ‖X‖ ≤ 1 / 2) : ‖logOneAdd X - X‖ ≤ ‖X‖ ^ 2 := by
  have hb : ∀ l : ℕ, ‖((-1 : ℝ) ^ (l + 1) / (((l + 1 : ℕ) : ℝ) + 1)) • X ^ (l + 1 + 1)‖ ≤
      ‖X‖ ^ 2 * (1 / 2 * (1 / 2) ^ l) := fun l ↦ by
    have h1 : |(-1 : ℝ) ^ (l + 1) / (((l + 1 : ℕ) : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      push_cast
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    calc _ ≤ 1 / 2 * ‖X‖ ^ (l + 2) := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact norm_pow_le' X (by omega)
      _ = ‖X‖ ^ 2 * (1 / 2 * ‖X‖ ^ l) := by ring
      _ ≤ _ := by gcongr
  have hs : HasSum (fun l : ℕ ↦ ‖X‖ ^ 2 * (1 / 2 * (1 / 2 : ℝ) ^ l)) (‖X‖ ^ 2) := by
    have h1 := (hasSum_geometric_two.mul_left (1 / 2 : ℝ)).mul_left (‖X‖ ^ 2)
    norm_num at h1 ⊢
    exact h1
  have h1 : Summable fun l : ℕ ↦ ((-1 : ℝ) ^ l / ((l : ℝ) + 1)) • X ^ (l + 1) :=
    (summable_nat_add_iff 1).1 (Summable.of_norm_bounded hs.summable hb)
  have h2 : logOneAdd X - X =
      ∑' l : ℕ, ((-1 : ℝ) ^ (l + 1) / (((l + 1 : ℕ) : ℝ) + 1)) • X ^ (l + 1 + 1) := by
    rw [logOneAdd, h1.tsum_eq_zero_add]
    simp
  rw [h2]
  exact tsum_of_norm_bounded hs hb

end RWSD
