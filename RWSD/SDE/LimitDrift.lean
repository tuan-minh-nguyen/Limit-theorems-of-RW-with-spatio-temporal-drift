module

public import RWSD.Nonlinear.Basic
public import RWSD.SDE.Basic

/-! # The drift of the limiting equation

Elementary properties of the drift `F(x) = -x/2 + H(x)`, `H(x) = ‖x‖^(α-1) x`, of the limiting
equation in Theorem 1.1(b) of the manuscript: it is continuous, `‖F(x)‖ ≤ 1 + 2 ‖x‖`, and
`⟪x, F(x)⟫ = -‖x‖²/2 + ‖x‖^(α+1)`. -/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace RWSD

variable {d : ℕ}

theorem continuous_limitDrift {α : ℝ} (hα : 0 < α) : Continuous (limitDrift α : Vec d → Vec d) :=
  (continuous_const_smul _).add (continuous_driftField hα)

/-- `‖F(x)‖ ≤ 1 + 2 ‖x‖`. -/
theorem norm_limitDrift_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (x : Vec d) :
    ‖limitDrift α x‖ ≤ 1 + 2 * ‖x‖ := by
  have h1 : ‖-(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
    rw [norm_smul]
    norm_num
    ring
  calc ‖limitDrift α x‖ ≤ ‖-(1 / 2 : ℝ) • x‖ + ‖driftField α x‖ := norm_add_le _ _
    _ ≤ ‖x‖ / 2 + (1 + ‖x‖) := by rw [h1]; gcongr; exact norm_driftField_le hα hα1 x
    _ ≤ 1 + 2 * ‖x‖ := by linarith [norm_nonneg x]

@[fun_prop]
theorem measurable_limitDrift (α : ℝ) : Measurable (limitDrift α : Vec d → Vec d) :=
  (measurable_id.const_smul (-(1 / 2 : ℝ))).add (measurable_driftField α)

/-- `⟪x, F(x)⟫ = -‖x‖²/2 + ‖x‖^(α+1)`. -/
theorem inner_limitDrift {α : ℝ} (hα : 0 < α) (x : Vec d) :
    ⟪x, limitDrift α x⟫ = -(‖x‖ ^ 2 / 2) + ‖x‖ ^ (α + 1) := by
  rw [limitDrift, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_driftField hα]
  ring

/-- `⟪x, F(x)⟫ ≥ -‖x‖²/2`. -/
theorem neg_norm_sq_div_two_le_inner_limitDrift {α : ℝ} (hα : 0 < α) (x : Vec d) :
    -(‖x‖ ^ 2 / 2) ≤ ⟪x, limitDrift α x⟫ := by
  rw [inner_limitDrift hα]
  exact le_add_of_nonneg_right (by positivity)

end RWSD
