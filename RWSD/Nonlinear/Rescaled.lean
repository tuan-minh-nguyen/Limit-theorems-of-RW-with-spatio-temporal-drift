module

public import RWSD.Nonlinear.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The rescaled walk

Let `γ = (1 - β) / (1 - α)`. The rescaled walk `G_n = n^(-γ) S_n` satisfies

`G_{n+1} = G_n + (F(G_n) + R_n) / (n+1) + U_{n+1} / (n+1)^γ`, where `F(x) = -γ x + H(x)`

and `‖R_n‖ ≤ (‖G_n‖ + ‖G_n‖^α) / n`. On the critical line `β = (α+1)/2` we have `γ = 1/2`, and this is the
recursion (3.7) of the manuscript; below the critical line it is the recursion (3.23). -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} {X : ℕ → Ω → Vec d}

/-- The rescaled walk `G_n = n^(-γ) S_n`. -/
@[expose] noncomputable def rescaled (γ : ℝ) (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : Vec d :=
  (n : ℝ) ^ (-γ) • walk X n ω

/-- The vector field `F(x) = -γ x + H(x)`. -/
@[expose] noncomputable def rescaledField (α γ : ℝ) (x : Vec d) : Vec d :=
  -γ • x + driftField α x

/-- The remainder `R_n` in the recursion for the rescaled walk, as a function of `x = G_n`. -/
@[expose] noncomputable def remainder (α γ : ℝ) (n : ℕ) (x : Vec d) : Vec d :=
  (((n : ℝ) + 1) * (((n : ℝ) / (n + 1)) ^ γ - 1) + γ) • x +
    (((n : ℝ) + 1) * ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) - 1) • driftField α x

/-- `H(c x) = c^α H(x)` for `c > 0`. -/
theorem driftField_smul (α : ℝ) {c : ℝ} (hc : 0 < c) (x : Vec d) :
    driftField α (c • x) = c ^ α • driftField α x := by
  rw [driftField, driftField, norm_smul, Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le (norm_nonneg x), smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (‖x‖ ^ (α - 1)) c, ← mul_assoc, Real.rpow_sub_one hc.ne',
    div_mul_cancel₀ _ hc.ne']

theorem measurable_rescaledField (α γ : ℝ) : Measurable (rescaledField (d := d) α γ) := by
  unfold rescaledField
  exact (Measurable.const_smul (M := ℝ) measurable_id _).add (measurable_driftField α)

theorem measurable_remainder (α γ : ℝ) (n : ℕ) : Measurable (remainder (d := d) α γ n) := by
  unfold remainder
  exact (Measurable.const_smul (M := ℝ) measurable_id _).add
    (Measurable.const_smul (M := ℝ) (measurable_driftField α) _)

theorem measurable_rescaled_history (hX : ∀ n, Measurable (X n)) (γ : ℝ) (n : ℕ) :
    Measurable[history X hX n] (rescaled γ X n) :=
  Measurable.const_smul (M := ℝ) (measurable_walk_history hX le_rfl) _

theorem measurable_rescaled (hX : ∀ n, Measurable (X n)) (γ : ℝ) (n : ℕ) :
    Measurable (rescaled γ X n) :=
  (measurable_rescaled_history hX γ n).mono ((history X hX).le n) le_rfl

theorem norm_rescaled (γ : ℝ) (n : ℕ) (ω : Ω) :
    ‖rescaled γ X n ω‖ = (n : ℝ) ^ (-γ) * ‖walk X n ω‖ := by
  rw [rescaled, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- `⟪x, F(x)⟫ = ‖x‖^(α+1) - γ ‖x‖²`. -/
theorem inner_rescaledField {α : ℝ} (hα : 0 < α) (γ : ℝ) (x : Vec d) :
    ⟪x, rescaledField α γ x⟫ = ‖x‖ ^ (α + 1) - γ * ‖x‖ ^ 2 := by
  rw [rescaledField, inner_add_right, inner_smul_right, inner_driftField hα,
    real_inner_self_eq_norm_sq]
  ring

theorem norm_rescaledField_le {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : Vec d) : ‖rescaledField α γ x‖ ≤ 1 + 2 * ‖x‖ := by
  calc ‖rescaledField α γ x‖ ≤ ‖-γ • x‖ + ‖driftField α x‖ := norm_add_le _ _
    _ ≤ 1 * ‖x‖ + (1 + ‖x‖) := by
        refine add_le_add ?_ (norm_driftField_le hα hα1 x)
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hγ0]
        gcongr
    _ = 1 + 2 * ‖x‖ := by ring

/-- `‖R_n‖ ≤ (‖G_n‖ + ‖G_n‖^α) / n`. -/
theorem norm_remainder_le {α γ : ℝ} (hα : 0 < α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (x : Vec d) : ‖remainder α γ n x‖ ≤ (‖x‖ + ‖x‖ ^ α) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- the first coefficient
  have h1 : |((n : ℝ) + 1) * (((n : ℝ) / (n + 1)) ^ γ - 1) + γ| ≤ 1 / n := by
    have e : (n : ℝ) / (n + 1) = 1 + -(1 / ((n : ℝ) + 1)) := by
      field_simp
      ring
    have hup : ((n : ℝ) / (n + 1)) ^ γ ≤ 1 - γ / (n + 1) := by
      rw [e]
      refine (rpow_one_add_le_one_add_mul_self ?_ hγ0 hγ1).trans (le_of_eq (by ring))
      rw [neg_le_neg_iff, div_le_one hn1]
      linarith
    have hlow : 1 - γ / n ≤ ((n : ℝ) / (n + 1)) ^ γ := by
      have h2 : Real.exp (-(1 / (n : ℝ))) ≤ (n : ℝ) / (n + 1) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (1 / (n : ℝ)))
        field_simp
        ring
      calc 1 - γ / n ≤ Real.exp (-(γ / n)) := by
            have := Real.add_one_le_exp (-(γ / n))
            linarith
        _ = Real.exp (-(1 / (n : ℝ))) ^ γ := by
            rw [← Real.exp_mul]
            congr 1
            ring
        _ ≤ ((n : ℝ) / (n + 1)) ^ γ := Real.rpow_le_rpow (Real.exp_pos _).le h2 hγ0
    rw [abs_le]
    have h3 : ((n : ℝ) + 1) * (γ / (n + 1)) = γ := by field_simp
    have h4 : ((n : ℝ) + 1) * (γ / n) = γ + γ / n := by field_simp
    have h5 : γ / n ≤ 1 / n := by gcongr
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlow hn1.le]
    · have h6 : 0 ≤ 1 / (n : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hup hn1.le]
  -- the second coefficient
  have h2 : |((n : ℝ) + 1) * ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) - 1| ≤ 1 / n := by
    have e : ((n : ℝ) + 1) * ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) =
        (1 + 1 / (n : ℝ)) ^ (1 - γ) := by
      have e1 : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n := by field_simp
      rw [e1, Real.div_rpow hn1.le hn0.le, show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hn0.le,
        show 1 - γ = 1 + -γ by ring, Real.rpow_add hn1, Real.rpow_one]
      field_simp
    have h3 : 0 ≤ 1 / (n : ℝ) := by positivity
    have h4 : (1 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ (1 - γ) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have h5 : (1 + 1 / (n : ℝ)) ^ (1 - γ) ≤ 1 + (1 - γ) * (1 / (n : ℝ)) :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
    rw [e, abs_of_nonneg (by linarith)]
    nlinarith
  calc ‖remainder α γ n x‖ ≤ 1 / n * ‖x‖ + 1 / n * ‖x‖ ^ α := by
        rw [remainder]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          gcongr
        · rw [norm_smul, Real.norm_eq_abs, norm_driftField hα]
          gcongr
    _ = (‖x‖ + ‖x‖ ^ α) / n := by ring

/-- The recursion for the rescaled walk: with `γ (1 - α) = 1 - β` and for `n ≥ 1`,
`G_{n+1} = G_n + (F(G_n) + R_n) / (n+1) + U_{n+1} / (n+1)^γ`. -/
theorem rescaled_succ {α β γ : ℝ} (hγ : γ * (1 - α) = 1 - β) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    rescaled γ X (n + 1) ω = rescaled γ X n ω +
      ((n : ℝ) + 1)⁻¹ • (rescaledField α γ (rescaled γ X n ω) +
        remainder α γ n (rescaled γ X n ω)) +
      ((n : ℝ) + 1) ^ (-γ) • noise X (nonlinearDrift α β X) (n + 1) ω := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set G := rescaled γ X n ω with hG
  -- the walk and its drift in terms of `G`
  have hS : walk X n ω = (n : ℝ) ^ γ • G := by
    rw [hG, rescaled, smul_smul, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero, one_smul]
  have hD : nonlinearDrift α β X n ω = (n : ℝ) ^ (γ - 1) • driftField α G := by
    rw [nonlinearDrift, hS, driftField_smul α (Real.rpow_pos_of_pos hn0 γ), smul_smul,
      ← Real.rpow_neg hn0.le, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 2
    linarith
  have hX' : X (n + 1) ω = noise X (nonlinearDrift α β X) (n + 1) ω +
      nonlinearDrift α β X n ω := by
    rw [noise_succ, sub_add_cancel]
  have hL : rescaled γ X (n + 1) ω = ((n : ℝ) / (n + 1)) ^ γ • G +
      ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) • driftField α G +
        ((n : ℝ) + 1) ^ (-γ) • noise X (nonlinearDrift α β X) (n + 1) ω := by
    rw [rescaled, walk_succ, hX', hD, hS]
    push_cast
    rw [smul_add, smul_add, smul_smul, smul_smul, Real.div_rpow hn0.le hn1.le,
      Real.rpow_neg hn1.le]
    have e1 : (((n : ℝ) + 1) ^ γ)⁻¹ * (n : ℝ) ^ γ = (n : ℝ) ^ γ / ((n : ℝ) + 1) ^ γ := by ring
    rw [e1, mul_comm ((n : ℝ) ^ (γ - 1))]
    abel
  rw [hL]
  congr 1
  rw [rescaledField, remainder]
  have h1 : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ hn1.ne'
  -- compare the coefficients of `G` and of `H(G)`
  have e2 : ((n : ℝ) / (n + 1)) ^ γ • G = G + ((n : ℝ) + 1)⁻¹ • (-γ • G +
      (((n : ℝ) + 1) * (((n : ℝ) / (n + 1)) ^ γ - 1) + γ) • G) := by
    rw [← add_smul, smul_smul]
    nth_rw 2 [← one_smul ℝ G]
    rw [← add_smul]
    congr 1
    field_simp
    ring
  have e3 : ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) • driftField α G =
      ((n : ℝ) + 1)⁻¹ • (driftField α G +
        (((n : ℝ) + 1) * ((n : ℝ) ^ (γ - 1) * ((n : ℝ) + 1) ^ (-γ)) - 1) • driftField α G) := by
    nth_rw 2 [← one_smul ℝ (driftField α G)]
    rw [← add_smul, smul_smul]
    congr 1
    rw [add_sub_cancel, ← mul_assoc, h1, one_mul]
  nth_rw 1 [e2, e3]
  rw [add_assoc, ← smul_add]
  congr 2
  abel

end RWSD
