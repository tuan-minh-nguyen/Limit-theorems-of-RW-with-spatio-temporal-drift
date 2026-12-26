module

public import RWSD.SDE.Basic
public import RWSD.MulVec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Regularised Lipschitz estimates for the drift

The drift `F(x) = -x/2 + H(x)` of the limiting equation, where `H(x) = ‖x‖^(α-1) x` and `0 < α < 1`,
is continuous, but it is not Lipschitz continuous at the origin. We use the weights
`κ_δ(x) = (‖x‖² + δ²)^((α-1)/2)` and show in `norm_limitDrift_sub_le` that

`‖F(x) - F(y)‖ ≤ (1/2 + 4 κ_δ(y)) ‖x - y‖ + 4 δ^α` for all `x, y` and `δ > 0`.

In `norm_sub_euler_le` we compare a solution of `dx = F(x) dt + σ dw`, where `w` is a given path,
with the Euler scheme that is driven by the increments of `w`. The error is controlled by the sum of
the weights `κ_δ` along the scheme, by the oscillation of the solution on the time intervals of the
scheme, and by `δ^α`. -/

@[expose] public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {α δ : ℝ}

/-! ### Elementary properties of the drift -/

/-- The field `H(x) = ‖x‖^(α-1) x` satisfies `‖H(x)‖ = ‖x‖^α`. -/
theorem euler_aux_norm_driftField (hα : 0 < α) (x : Vec d) : ‖driftField α x‖ = ‖x‖ ^ α := by
  rw [driftField, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hα.ne']
  · rw [← Real.rpow_add_one (norm_ne_zero_iff.2 hx), sub_add_cancel]

/-- The vector field `H(x) = ‖x‖^(α-1) x` is continuous, also at the origin. -/
theorem euler_aux_continuous_driftField (hα : 0 < α) :
    Continuous (driftField α : Vec d → Vec d) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : driftField α (0 : Vec d) = 0 := by simp [driftField]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [euler_aux_norm_driftField hα]
    have h1 : Continuous fun z : Vec d ↦ ‖z‖ ^ α := continuous_norm.rpow_const fun _ ↦ Or.inr hα.le
    simpa [Real.zero_rpow hα.ne'] using h1.tendsto (0 : Vec d)
  · exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx))).smul
      continuousAt_id

theorem euler_aux_continuous_limitDrift (hα : 0 < α) :
    Continuous (limitDrift α : Vec d → Vec d) :=
  (continuous_id.const_smul (-(1 / 2 : ℝ))).add (euler_aux_continuous_driftField hα)

theorem euler_aux_measurable_limitDrift (hα : 0 < α) :
    Measurable (limitDrift α : Vec d → Vec d) :=
  (euler_aux_continuous_limitDrift hα).measurable

private theorem rpow_le_one_add (hα : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 ≤ a) :
    a ^ α ≤ 1 + a := by
  rcases le_total a 1 with h | h
  · linarith [Real.rpow_le_one ha h hα.le]
  · have := Real.rpow_le_rpow_of_exponent_le h hα1.le
    rw [Real.rpow_one] at this
    linarith

/-- The drift `F(x) = -x/2 + H(x)` has at most linear growth: `‖F(x)‖ ≤ 1 + 2 ‖x‖`. -/
theorem euler_aux_norm_limitDrift_le (hα : 0 < α) (hα1 : α < 1) (x : Vec d) :
    ‖limitDrift α x‖ ≤ 1 + 2 * ‖x‖ := by
  have h1 : ‖limitDrift α x‖ ≤ ‖-(1 / 2 : ℝ) • x‖ + ‖driftField α x‖ := norm_add_le _ _
  rw [norm_smul, euler_aux_norm_driftField hα] at h1
  have h2 := rpow_le_one_add hα hα1 (norm_nonneg x)
  norm_num at h1
  linarith [norm_nonneg x]

/-- The drift points at most weakly towards the origin: `⟪x, F(x)⟫ ≥ -‖x‖²/2`. -/
theorem euler_aux_inner_limitDrift_ge (x : Vec d) : -(‖x‖ ^ 2 / 2) ≤ ⟪x, limitDrift α x⟫ := by
  have h1 : ⟪x, limitDrift α x⟫ = -(‖x‖ ^ 2 / 2) + ‖x‖ ^ (α - 1) * ‖x‖ ^ 2 := by
    rw [limitDrift, driftField, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [h1]
  have := Real.rpow_nonneg (norm_nonneg x) (α - 1)
  nlinarith [sq_nonneg ‖x‖, mul_nonneg this (sq_nonneg ‖x‖)]

/-! ### A regularised Lipschitz estimate -/

/-- The weight `κ_δ(x) = (‖x‖² + δ²)^((α-1)/2)`, a regularisation of `‖x‖^(α-1)`. -/
noncomputable def regWeight (α δ : ℝ) (x : Vec d) : ℝ :=
  (‖x‖ ^ 2 + δ ^ 2) ^ ((α - 1) / 2)

theorem regWeight_nonneg (α δ : ℝ) (x : Vec d) : 0 ≤ regWeight α δ x :=
  Real.rpow_nonneg (by positivity) _

theorem continuous_regWeight (hδ : 0 < δ) : Continuous (regWeight α δ : Vec d → ℝ) :=
  ((continuous_norm.pow 2).add continuous_const).rpow_const fun x ↦ Or.inl <| by
    have : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
    exact this.ne'

/-- If `‖x‖² + δ² ≤ r²`, then `κ_δ(x) ≥ r^(α-1)`. -/
theorem rpow_le_regWeight (hα1 : α < 1) (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) {x : Vec d}
    (h : ‖x‖ ^ 2 + δ ^ 2 ≤ r ^ 2) : r ^ (α - 1) ≤ regWeight α δ x := by
  have h1 : r ^ (α - 1) = (r ^ 2) ^ ((α - 1) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [h1]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)

theorem euler_aux_half_le_two_rpow (hα : 0 < α) : (1 / 2 : ℝ) ≤ 2 ^ (α - 1) := by
  have h := Real.rpow_le_rpow_of_exponent_le one_le_two (show (-1 : ℝ) ≤ α - 1 by linarith)
  rwa [Real.rpow_neg_one, inv_eq_one_div] at h

/-- For `a ≥ 0` and `b > 0` we have `|a^α - b^(α-1) a| ≤ b^(α-1) |a - b|`. -/
private theorem abs_rpow_mul_sub_le (hα : 0 < α) (hα1 : α < 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) : |a ^ (α - 1) * a - b ^ (α - 1) * a| ≤ b ^ (α - 1) * |a - b| := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [mul_zero, sub_zero, abs_zero]
    positivity
  have h1 {c : ℝ} (hc : 0 < c) : c ^ (α - 1) * c = c ^ α := by
    rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
  rcases le_total a b with hab | hab
  · have h2 : b ^ (α - 1) * a ≤ a ^ (α - 1) * a :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) ha.le
    have h3 : a ^ (α - 1) * a ≤ b ^ (α - 1) * b := by
      rw [h1 ha, h1 hb]
      exact Real.rpow_le_rpow ha.le hab hα.le
    rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonpos (sub_nonpos.2 hab)]
    linarith
  · have h2 : a ^ (α - 1) * a ≤ b ^ (α - 1) * a :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hb hab (by linarith)) ha.le
    have h3 : b ^ (α - 1) * b ≤ a ^ (α - 1) * a := by
      rw [h1 ha, h1 hb]
      exact Real.rpow_le_rpow hb.le hab hα.le
    rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonneg (sub_nonneg.2 hab)]
    linarith

/-- Away from the origin the field `H` is Lipschitz: `‖H(x) - H(y)‖ ≤ 2 ‖y‖^(α-1) ‖x - y‖`. -/
theorem norm_driftField_sub_le_of_ne (hα : 0 < α) (hα1 : α < 1) (x : Vec d) {y : Vec d}
    (hy : y ≠ 0) :
    ‖driftField α x - driftField α y‖ ≤ 2 * ‖y‖ ^ (α - 1) * ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : driftField α x - driftField α y =
      ‖y‖ ^ (α - 1) • (x - y) + (‖x‖ ^ (α - 1) - ‖y‖ ^ (α - 1)) • x := by
    simp only [driftField, smul_sub, sub_smul]
    abel
  have h2 : ‖(‖x‖ ^ (α - 1) - ‖y‖ ^ (α - 1)) • x‖ ≤ ‖y‖ ^ (α - 1) * ‖x - y‖ := by
    have h3 := abs_rpow_mul_sub_le hα hα1 (norm_nonneg x) hy0
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg x), ← abs_mul,
      abs_of_nonneg (norm_nonneg x), sub_mul]
    exact h3.trans (by gcongr; exact abs_norm_sub_norm_le x y)
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- For all `x, y` and `δ > 0` we have `‖H(x) - H(y)‖ ≤ 4 κ_δ(y) ‖x - y‖ + 4 δ^α`. -/
theorem norm_driftField_sub_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (x y : Vec d) :
    ‖driftField α x - driftField α y‖ ≤ 4 * regWeight α δ y * ‖x - y‖ + 4 * δ ^ α := by
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hhalf := euler_aux_half_le_two_rpow hα
  have hw := regWeight_nonneg α δ y
  rcases le_or_gt δ ‖y‖ with hy | hy
  · have hy0 : 0 < ‖y‖ := hδ.trans_le hy
    have h2 : ‖y‖ ^ (α - 1) ≤ 2 * regWeight α δ y := by
      have h3 := rpow_le_regWeight hα1 hδ (r := 2 * ‖y‖) (by positivity) (x := y) (by nlinarith)
      rw [Real.mul_rpow two_pos.le hy0.le] at h3
      nlinarith [Real.rpow_pos_of_pos hy0 (α - 1)]
    calc ‖driftField α x - driftField α y‖ ≤ 2 * ‖y‖ ^ (α - 1) * ‖x - y‖ :=
          norm_driftField_sub_le_of_ne hα hα1 x (norm_pos_iff.1 hy0)
      _ ≤ 2 * (2 * regWeight α δ y) * ‖x - y‖ := by gcongr
      _ ≤ _ := by linarith
  · have h1 : ‖driftField α x - driftField α y‖ ≤ ‖x‖ ^ α + δ ^ α := by
      refine (norm_sub_le _ _).trans ?_
      rw [euler_aux_norm_driftField hα, euler_aux_norm_driftField hα]
      gcongr
    have h0 : 0 ≤ regWeight α δ y * ‖x - y‖ := by positivity
    rcases le_or_gt ‖x‖ (2 * δ) with hx | hx
    · have h2 : ‖x‖ ^ α ≤ 2 * δ ^ α := by
        calc ‖x‖ ^ α ≤ (2 * δ) ^ α := by gcongr
          _ = 2 ^ α * δ ^ α := Real.mul_rpow two_pos.le hδ.le
          _ ≤ 2 ^ (1 : ℝ) * δ ^ α := by gcongr; exact one_le_two
          _ = 2 * δ ^ α := by rw [Real.rpow_one]
      linarith
    · have hx0 : 0 < ‖x‖ := by linarith
      have h2 : (2 * δ) ^ (α - 1) ≤ regWeight α δ y :=
        rpow_le_regWeight hα1 hδ (by positivity) (by nlinarith [norm_nonneg y])
      have h3 : ‖x‖ ^ (α - 1) ≤ (2 * δ) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx.le (by linarith)
      have h4 : ‖x‖ ≤ 2 * ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have h5 : ‖x‖ ^ α ≤ regWeight α δ y * (2 * ‖x - y‖) := by
        calc ‖x‖ ^ α = ‖x‖ ^ (α - 1) * ‖x‖ := by
              rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
          _ ≤ _ := by gcongr; exact h3.trans h2
      linarith

/-- For all `x, y` and `δ > 0` the drift `F(x) = -x/2 + H(x)` satisfies
`‖F(x) - F(y)‖ ≤ (1/2 + 4 κ_δ(y)) ‖x - y‖ + 4 δ^α`. -/
theorem norm_limitDrift_sub_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (x y : Vec d) :
    ‖limitDrift α x - limitDrift α y‖ ≤
      (1 / 2 + 4 * regWeight α δ y) * ‖x - y‖ + 4 * δ ^ α := by
  have h1 : limitDrift α x - limitDrift α y =
      -(1 / 2 : ℝ) • (x - y) + (driftField α x - driftField α y) := by
    simp only [limitDrift, smul_sub]
    abel
  have h2 := norm_driftField_sub_le hα hα1 hδ x y
  have h3 : ‖-(1 / 2 : ℝ) • (x - y)‖ = 1 / 2 * ‖x - y‖ := by
    rw [norm_smul]
    norm_num
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [h3]
  linarith

/-! ### Comparison of a solution with the Euler scheme -/

/-- A discrete Grönwall inequality on a finite range of indices: if `u_0 = 0` and
`u_{i+1} ≤ (1 + a_i) u_i + b_i` for `i < n`, then
`u_n ≤ (b_0 + ⋯ + b_{n-1}) exp(a_0 + ⋯ + a_{n-1})`. -/
private theorem le_sum_mul_exp_sum {u a b : ℕ → ℝ} (h0 : u 0 = 0) {n : ℕ}
    (hu : ∀ i < n, u (i + 1) ≤ (1 + a i) * u i + b i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    u n ≤ (∑ i ∈ Finset.range n, b i) * Real.exp (∑ i ∈ Finset.range n, a i) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 := ih fun i hi ↦ hu i (hi.trans n.lt_succ_self)
    have h2 := hu n n.lt_succ_self
    have h3 : 0 ≤ ∑ i ∈ Finset.range n, b i := Finset.sum_nonneg fun i _ ↦ hb i
    have h4 : 1 + a n ≤ Real.exp (a n) := by linarith [Real.add_one_le_exp (a n)]
    have h5 : 1 ≤ Real.exp (∑ i ∈ Finset.range n, a i) :=
      Real.one_le_exp (Finset.sum_nonneg fun i _ ↦ ha i)
    have h6 : 1 ≤ Real.exp (a n) := Real.one_le_exp (ha n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
    calc u (n + 1) ≤ (1 + a n) * u n + b n := h2
      _ ≤ Real.exp (a n) * ((∑ i ∈ Finset.range n, b i) *
          Real.exp (∑ i ∈ Finset.range n, a i)) + b n * 1 := by
        have h7 : (1 + a n) * u n ≤ (1 + a n) * ((∑ i ∈ Finset.range n, b i) *
            Real.exp (∑ i ∈ Finset.range n, a i)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [ha n])
        have h8 : (1 + a n) * ((∑ i ∈ Finset.range n, b i) *
            Real.exp (∑ i ∈ Finset.range n, a i)) ≤ Real.exp (a n) *
            ((∑ i ∈ Finset.range n, b i) * Real.exp (∑ i ∈ Finset.range n, a i)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        linarith
      _ ≤ Real.exp (a n) * ((∑ i ∈ Finset.range n, b i) *
          Real.exp (∑ i ∈ Finset.range n, a i)) +
          b n * (Real.exp (∑ i ∈ Finset.range n, a i) * Real.exp (a n)) := by
        gcongr
        · exact hb n
        · exact one_le_mul_of_one_le_of_one_le h5 h6
      _ = _ := by ring

/-- One step of the comparison between a solution `x` of `dx = F(x) dt + σ dw` and the Euler scheme:
if `‖x_r - x_τ‖ ≤ c` for `τ ≤ r ≤ τ'`, then
`‖x_τ' - (y + (τ' - τ) F(y) + σ (w_τ' - w_τ))‖` is at most
`(1 + (τ' - τ) ρ) ‖x_τ - y‖ + (τ' - τ) (c ρ + 4 δ^α)`, where `ρ = 1/2 + 4 κ_δ(y)`. -/
private theorem norm_sub_euler_step_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    {x w : ℝ≥0 → Vec d} (hx : Continuous x) {σ : Matrix (Fin d) (Fin d) ℝ}
    (heq : ∀ t : ℝ≥0, x t =
      x 0 + (∫ r in (0 : ℝ)..t, limitDrift α (x r.toNNReal)) + mulVec σ (w t))
    {τ τ' : ℝ≥0} (hτ : τ ≤ τ') (y : Vec d) {c : ℝ}
    (hc : ∀ r : ℝ≥0, τ ≤ r → r ≤ τ' → ‖x r - x τ‖ ≤ c) :
    ‖x τ' - (y + ((τ' : ℝ) - τ) • limitDrift α y + mulVec σ (w τ' - w τ))‖ ≤
      (1 + ((τ' : ℝ) - τ) * (1 / 2 + 4 * regWeight α δ y)) * ‖x τ - y‖ +
        ((τ' : ℝ) - τ) * (c * (1 / 2 + 4 * regWeight α δ y) + 4 * δ ^ α) := by
  have hτ' : (τ : ℝ) ≤ τ' := by exact_mod_cast hτ
  have hF : Continuous fun r : ℝ ↦ limitDrift α (x r.toNNReal) :=
    (euler_aux_continuous_limitDrift hα).comp (hx.comp continuous_real_toNNReal)
  have h1 : ∫ r in (0 : ℝ)..τ', limitDrift α (x r.toNNReal) =
      (∫ r in (0 : ℝ)..τ, limitDrift α (x r.toNNReal)) +
        ∫ r in (τ : ℝ)..τ', limitDrift α (x r.toNNReal) :=
    (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)).symm
  have h2 : ∫ r in (τ : ℝ)..τ', (limitDrift α (x r.toNNReal) - limitDrift α y) =
      (∫ r in (τ : ℝ)..τ', limitDrift α (x r.toNNReal)) - ((τ' : ℝ) - τ) • limitDrift α y := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
  have h3 : x τ' - (y + ((τ' : ℝ) - τ) • limitDrift α y + mulVec σ (w τ' - w τ)) =
      (x τ - y) + ∫ r in (τ : ℝ)..τ', (limitDrift α (x r.toNNReal) - limitDrift α y) := by
    rw [h2, heq τ', heq τ, h1, mulVec_sub]
    abel
  set ρ : ℝ := 1 / 2 + 4 * regWeight α δ y
  have hρ0 : 0 ≤ ρ := by
    have := regWeight_nonneg α δ y
    positivity
  have h4 : ‖∫ r in (τ : ℝ)..τ', (limitDrift α (x r.toNNReal) - limitDrift α y)‖ ≤
      (ρ * (‖x τ - y‖ + c) + 4 * δ ^ α) * |(τ' : ℝ) - τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [Set.uIoc_of_le hτ'] at hr
    have h5 := norm_limitDrift_sub_le hα hα1 hδ (x r.toNNReal) y
    have h6 : ‖x r.toNNReal - y‖ ≤ ‖x τ - y‖ + c := by
      have h7 := hc r.toNNReal (NNReal.le_toNNReal_of_coe_le hr.1.le)
        (Real.toNNReal_le_iff_le_coe.2 hr.2)
      have h8 := norm_add_le (x r.toNNReal - x τ) (x τ - y)
      rw [sub_add_sub_cancel] at h8
      linarith
    exact h5.trans (by gcongr)
  rw [abs_of_nonneg (sub_nonneg.2 hτ')] at h4
  rw [h3]
  calc ‖x τ - y + ∫ r in (τ : ℝ)..τ', (limitDrift α (x r.toNNReal) - limitDrift α y)‖
      ≤ ‖x τ - y‖ + (ρ * (‖x τ - y‖ + c) + 4 * δ ^ α) * ((τ' : ℝ) - τ) :=
        (norm_add_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- **Comparison of a solution with the Euler scheme.** Let `x` be a continuous solution of
`dx = F(x) dt + σ dw` and let `y` be the Euler scheme with step `h`, started at `y_0 = x_s` and
driven by the increments of `w`. Put `S = h ∑_{i<n} (1/2 + 4 κ_δ(y_i))`. If the oscillation of `x`
on each of the first `n` time intervals is at most `c`, then
`‖x_{s+nh} - y_n‖ ≤ (c S + 4 n h δ^α) exp(S)`. -/
theorem norm_sub_euler_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    {x w : ℝ≥0 → Vec d} (hx : Continuous x) {σ : Matrix (Fin d) (Fin d) ℝ}
    (heq : ∀ t : ℝ≥0, x t =
      x 0 + (∫ r in (0 : ℝ)..t, limitDrift α (x r.toNNReal)) + mulVec σ (w t))
    {s h : ℝ≥0} {y : ℕ → Vec d} (hy0 : y 0 = x s)
    (hy : ∀ i : ℕ, y (i + 1) = y i + (h : ℝ) • limitDrift α (y i) +
      mulVec σ (w (s + (i + 1 : ℕ) * h) - w (s + i * h)))
    {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ i < n, ∀ r : ℝ≥0, s + i * h ≤ r → r ≤ s + (i + 1 : ℕ) * h →
      ‖x r - x (s + i * h)‖ ≤ c) :
    ‖x (s + n * h) - y n‖ ≤
      (c * (h * ∑ i ∈ Finset.range n, (1 / 2 + 4 * regWeight α δ (y i))) + 4 * (n * h) * δ ^ α) *
        Real.exp (h * ∑ i ∈ Finset.range n, (1 / 2 + 4 * regWeight α δ (y i))) := by
  have hρ (i : ℕ) : 0 ≤ 1 / 2 + 4 * regWeight α δ (y i) := by
    have := regWeight_nonneg α δ (y i)
    positivity
  have hδα : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.le α
  have h1 := le_sum_mul_exp_sum (u := fun i ↦ ‖x (s + i * h) - y i‖)
    (a := fun i ↦ (h : ℝ) * (1 / 2 + 4 * regWeight α δ (y i)))
    (b := fun i ↦ (h : ℝ) * (c * (1 / 2 + 4 * regWeight α δ (y i)) + 4 * δ ^ α)) (n := n)
    (by simp [hy0]) (fun i hi ↦ ?_) (fun i ↦ mul_nonneg h.2 (hρ i))
    (fun i ↦ mul_nonneg h.2 (add_nonneg (mul_nonneg hc0 (hρ i)) (by positivity)))
  · refine h1.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  · have hle : s + i * h ≤ s + (i + 1 : ℕ) * h := by
      gcongr
      exact i.le_succ
    have hsub : ((s + (i + 1 : ℕ) * h : ℝ≥0) : ℝ) - ((s + i * h : ℝ≥0) : ℝ) = h := by
      push_cast
      ring
    have h2 := norm_sub_euler_step_le hα hα1 hδ hx heq hle (y i) (hc i hi)
    rw [hsub] at h2
    simp only [hy i]
    exact h2

end RWSD
