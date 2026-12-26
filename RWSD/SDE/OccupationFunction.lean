module

public import RWSD.SDE.DriftEstimate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # A regularised power of the norm

For `0 < α < 1` and `δ > 0` we consider the function `φ_δ(x) = (‖x‖² + δ²)^((1+α)/2)` on `ℝ^d`. It
is convex, its gradient is `(1+α) κ_δ(x) x`, and its second derivative in the direction `y` is at
least `α(1+α) κ_δ(x) ‖y‖²`, where `κ_δ(x) = (‖x‖² + δ²)^((α-1)/2)`. We derive the lower Taylor
estimates

* `φ_δ(x + y) ≥ φ_δ(x) + (1+α) κ_δ(x) ⟪x, y⟫` for all `x, y`;
* `φ_δ(x + y) ≥ φ_δ(x) + (1+α) κ_δ(x) ⟪x, y⟫ + α(1+α)/4 κ_δ(x) ‖y‖²` if `‖y‖² ≤ ‖x‖² + δ²`.

They are used in the occupation estimate for the Euler scheme. -/

@[expose] public section

open scoped RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {α δ : ℝ}

/-! ### A lower Taylor estimate -/

/-- If `f'' ≥ m` on `[0, 1]`, then `f(1) ≥ f(0) + f'(0) + m/2`. -/
private theorem add_add_half_le_of_hasDerivAt {f f' f'' : ℝ → ℝ} {m : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hf' : ∀ u, HasDerivAt f' (f'' u) u)
    (hm : ∀ u ∈ Set.Icc (0 : ℝ) 1, m ≤ f'' u) : f 0 + f' 0 + m / 2 ≤ f 1 := by
  have hc {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u)
      (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' u) : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u _ ↦ (hg u).continuousAt.continuousWithinAt) (fun u _ ↦ (hg u).hasDerivWithinAt)
      fun u hu ↦ h0 u (interior_subset hu)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' u - f' 0 - m * u := by
    intro u hu
    have h2 := hc (g := fun u ↦ f' u - m * u) (g' := fun u ↦ f'' u - m)
      (fun u ↦ ((hf' u).sub ((hasDerivAt_id u).const_mul m)).congr_deriv (by rw [mul_one]))
      (fun u hu ↦ sub_nonneg.2 (hm u hu)) h0 hu hu.1
    simp only [mul_zero, sub_zero] at h2
    linarith
  have h3 := hc (g := fun u ↦ f u - f' 0 * u - m / 2 * u ^ 2) (g' := fun u ↦ f' u - f' 0 - m * u)
    (fun u ↦ by
      have h4 := ((hf u).sub ((hasDerivAt_id u).const_mul (f' 0))).sub
        ((hasDerivAt_pow 2 u).const_mul (m / 2))
      refine h4.congr_deriv ?_
      simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)
    h1 h0 (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [mul_zero, mul_one, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h3
  linarith

/-- Let `q(u) = A + 2Bu + Cu²` be positive with `(B + Cu)² ≤ C q(u)`. If `m` is a lower bound for
`α(1+α) C q(u)^((α-1)/2)` on `[0, 1]`, then
`q(1)^((1+α)/2) ≥ q(0)^((1+α)/2) + (1+α) B q(0)^((α-1)/2) + m/2`. -/
private theorem rpow_quadratic_ge (hα : 0 < α) (hα1 : α < 1) {A B C m : ℝ}
    (hq : ∀ u : ℝ, 0 < A + 2 * B * u + C * u ^ 2)
    (hB : ∀ u : ℝ, (B + C * u) ^ 2 ≤ C * (A + 2 * B * u + C * u ^ 2))
    (hm : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      m ≤ α * (1 + α) * C * (A + 2 * B * u + C * u ^ 2) ^ ((α - 1) / 2)) :
    A ^ ((1 + α) / 2) + (1 + α) * B * A ^ ((α - 1) / 2) + m / 2 ≤
      (A + 2 * B + C) ^ ((1 + α) / 2) := by
  have hq' (u : ℝ) : HasDerivAt (fun u : ℝ ↦ A + 2 * B * u + C * u ^ 2) (2 * B + 2 * C * u) u := by
    have h1 := (((hasDerivAt_id u).const_mul (2 * B)).const_add A).add
      ((hasDerivAt_pow 2 u).const_mul C)
    refine h1.congr_deriv ?_
    simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hl (u : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * B + 2 * C * u) (2 * C) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * C)).const_add (2 * B)
  have he1 : (1 + α) / 2 - 1 = (α - 1) / 2 := by ring
  have h1 (u : ℝ) : HasDerivAt (fun u : ℝ ↦ (A + 2 * B * u + C * u ^ 2) ^ ((1 + α) / 2))
      ((2 * B + 2 * C * u) * ((1 + α) / 2) * (A + 2 * B * u + C * u ^ 2) ^ ((α - 1) / 2)) u := by
    have h2 := (hq' u).rpow_const (p := (1 + α) / 2) (Or.inl (hq u).ne')
    rwa [he1] at h2
  have h2 (u : ℝ) := ((hl u).mul_const ((1 + α) / 2)).mul
    ((hq' u).rpow_const (p := (α - 1) / 2) (Or.inl (hq u).ne'))
  have h3 := add_add_half_le_of_hasDerivAt (m := m) h1 h2 fun u hu ↦ (hm u hu).trans ?_
  · simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one,
      one_pow] at h3
    refine le_trans (le_of_eq ?_) h3
    ring
  · set Q : ℝ := A + 2 * B * u + C * u ^ 2 with hQ
    have hQ0 : 0 < Q := hq u
    have hR : Q ^ ((α - 1) / 2) = Q ^ ((α - 1) / 2 - 1) * Q := by
      rw [← Real.rpow_add_one hQ0.ne', sub_add_cancel]
    have hR0 : 0 < Q ^ ((α - 1) / 2 - 1) := Real.rpow_pos_of_pos hQ0 _
    rw [hR]
    set R : ℝ := Q ^ ((α - 1) / 2 - 1)
    have h4 : 0 ≤ (1 + α) * (1 - α) * R * (C * Q - (B + C * u) ^ 2) := by
      have := hB u
      have h5 : 0 ≤ 1 - α := by linarith
      have h6 : 0 ≤ C * Q - (B + C * u) ^ 2 := by linarith
      positivity
    linarith

/-- The function `φ_δ(x) = (‖x‖² + δ²)^((1+α)/2)`, a regularisation of `‖x‖^(1+α)`. -/
noncomputable def regPower (α δ : ℝ) (x : Vec d) : ℝ :=
  (‖x‖ ^ 2 + δ ^ 2) ^ ((1 + α) / 2)

theorem regPower_nonneg (α δ : ℝ) (x : Vec d) : 0 ≤ regPower α δ x :=
  Real.rpow_nonneg (by positivity) _

theorem continuous_regPower (hα : 0 < α) : Continuous (regPower α δ : Vec d → ℝ) :=
  ((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)

/-- For `0 < δ ≤ 1` we have `φ_δ(x) ≤ 2 (1 + ‖x‖²)`. -/
theorem regPower_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : Vec d) :
    regPower α δ x ≤ 2 * (1 + ‖x‖ ^ 2) := by
  have h0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have h1 : δ ^ 2 ≤ 1 := by nlinarith
  calc regPower α δ x ≤ (1 + ‖x‖ ^ 2 + 1) ^ ((1 + α) / 2) := by
        rw [regPower]
        gcongr
        · linarith
    _ ≤ (1 + ‖x‖ ^ 2 + 1) ^ (1 : ℝ) := by
        gcongr
        · linarith
        · linarith
    _ ≤ _ := by
        rw [Real.rpow_one]
        linarith

private theorem inner_quadratic (x y : Vec d) (u : ℝ) :
    ‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2 = ‖x + u • y‖ ^ 2 + δ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem inner_quadratic_sq (x y : Vec d) (u : ℝ) :
    (⟪x, y⟫ + ‖y‖ ^ 2 * u) ^ 2 ≤
      ‖y‖ ^ 2 * (‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2) := by
  have h1 : ⟪x, y⟫ + ‖y‖ ^ 2 * u = ⟪x + u • y, y⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [inner_quadratic, h1]
  have h2 := abs_real_inner_le_norm (x + u • y) y
  have h3 : ⟪x + u • y, y⟫ ^ 2 ≤ (‖x + u • y‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs]
    gcongr
  nlinarith [sq_nonneg ‖y‖, sq_nonneg δ, mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg δ)]

/-- The function `φ_δ` lies above its tangent planes:
`φ_δ(x + y) ≥ φ_δ(x) + (1+α) κ_δ(x) ⟪x, y⟫`. -/
theorem regPower_add_ge (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (x y : Vec d) :
    regPower α δ x + (1 + α) * regWeight α δ x * ⟪x, y⟫ ≤ regPower α δ (x + y) := by
  have hq (u : ℝ) : 0 < ‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2 := by
    rw [inner_quadratic]
    positivity
  have h1 := rpow_quadratic_ge (m := 0) hα hα1 hq (inner_quadratic_sq x y) fun u _ ↦ by
    have := (hq u).le
    positivity
  have h2 := inner_quadratic (δ := δ) x y 1
  simp only [mul_one, one_pow, one_smul] at h2
  rw [h2] at h1
  simp only [regPower, regWeight]
  linarith

/-- If `‖y‖² ≤ ‖x‖² + δ²`, then
`φ_δ(x + y) ≥ φ_δ(x) + (1+α) κ_δ(x) ⟪x, y⟫ + α(1+α)/4 κ_δ(x) ‖y‖²`. -/
theorem regPower_add_ge_of_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {x y : Vec d}
    (hy : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + δ ^ 2) :
    regPower α δ x + (1 + α) * regWeight α δ x * ⟪x, y⟫ +
      α * (1 + α) / 4 * regWeight α δ x * ‖y‖ ^ 2 ≤ regPower α δ (x + y) := by
  have hq (u : ℝ) : 0 < ‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2 := by
    rw [inner_quadratic]
    positivity
  have hA : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
  have h1 := rpow_quadratic_ge (m := α * (1 + α) * ‖y‖ ^ 2 * (1 / 2 * regWeight α δ x))
    hα hα1 hq (inner_quadratic_sq x y) fun u hu ↦ by
      have h3 : ‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2 ≤
          2 ^ 2 * (‖x‖ ^ 2 + δ ^ 2) := by
        rw [inner_quadratic]
        have h4 : ‖x + u • y‖ ≤ ‖x‖ + ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hu.1]
          have := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg y)
          linarith
        have h5 : ‖x + u • y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg δ]
      have h6 : 1 / 2 * regWeight α δ x ≤
          (‖x‖ ^ 2 + δ ^ 2 + 2 * ⟪x, y⟫ * u + ‖y‖ ^ 2 * u ^ 2) ^ ((α - 1) / 2) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (hq u) h3 (by linarith))
        rw [Real.mul_rpow (by positivity) hA.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        have h7 : ((2 : ℕ) : ℝ) * ((α - 1) / 2) = α - 1 := by
          push_cast
          ring
        rw [h7]
        exact mul_le_mul_of_nonneg_right (euler_aux_half_le_two_rpow hα) (regWeight_nonneg α δ x)
      gcongr
  have h2 := inner_quadratic (δ := δ) x y 1
  simp only [mul_one, one_pow, one_smul] at h2
  rw [h2] at h1
  simp only [regPower, regWeight] at h1 ⊢
  linarith

end RWSD
