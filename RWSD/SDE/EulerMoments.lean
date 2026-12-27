module

public import RWSD.MulVec
public import RWSD.SDE.EulerKernel
public import RWSD.SDE.LimitDrift
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The second moments of the steps of the Euler scheme

One step of the Euler scheme maps `x` to `x + h F(x) + √h W`, where `W` has the law `N(0, Sig)`. We
have `𝔼‖a + c W‖² = ‖a‖² + c² tr(Sig)`, and by `⟪x, F(x)⟫ = -‖x‖²/2 + ‖x‖^(α+1)` the deterministic
part of a step with a small step size `h` satisfies `‖x + h F(x)‖² ≤ (1 - h/4) ‖x‖² + h C`; see
`exists_norm_add_smul_limitDrift_sq_le`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RWSD

variable {d : ℕ}

/-! ### The normal law `N(0, Sig)` -/

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem sqrt_smul_one {r : ℝ} (hr : 0 ≤ r) :
    CFC.sqrt (r • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.sqrt r • 1 := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [smul_mul_smul_comm, Real.mul_self_sqrt hr, one_mul]
  · exact smul_nonneg (Real.sqrt_nonneg r) zero_le_one

/-- If `Z` has the law `N(0, r I)`, then `Sig^(1/2) Z` has the law of `√r W`, where `W` has the law
`N(0, Sig)`. -/
theorem map_mulVec_sqrtMatrix_smul_one (Sig : Matrix (Fin d) (Fin d) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (multivariateGaussian (0 : Vec d) (r • (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (mulVec (sqrtMatrix Sig)) = (multivariateGaussian 0 Sig).map fun w ↦ Real.sqrt r • w := by
  rw [multivariateGaussian, multivariateGaussian, sqrt_smul_one hr,
    Measure.map_map (measurable_mulVec _) (by fun_prop), Measure.map_map (by fun_prop)
    (by fun_prop)]
  congr 1
  ext1 x
  simp only [Function.comp_apply, zero_add, map_smul, map_one, FunLike.coe_smul,
    Pi.smul_apply, one_apply_eq_self]
  rw [mulVec_smul]
  rfl

/-- The second moment of `N(0, Sig)` is the trace of `Sig`. -/
theorem integral_norm_sq_multivariateGaussian {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosSemidef) :
    ∫ w : Vec d, ‖w‖ ^ 2 ∂(multivariateGaussian 0 Sig) = Sig.trace := by
  have hL : MemLp (fun w : Vec d ↦ w) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have hc : ∀ i, MemLp (fun w : Vec d ↦ w i) 2 (multivariateGaussian 0 Sig) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hL
  have h0 : ∀ i, ∫ w : Vec d, w i ∂(multivariateGaussian 0 Sig) = 0 := fun i ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hL.integrable one_le_two)
    simpa using h1
  have h2 : ∀ i, ∫ w : Vec d, w i ^ 2 ∂(multivariateGaussian 0 Sig) = Sig i i := fun i ↦ by
    rw [← variance_eval_multivariateGaussian (μ := 0) hSig i,
      variance_of_integral_eq_zero (hc i).aestronglyMeasurable.aemeasurable (h0 i)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hc i).integrable_sq]
  simp [h2, Matrix.trace]

/-- `𝔼‖a + c W‖² = ‖a‖² + c² tr(Sig)`, where `W` has the law `N(0, Sig)`. -/
theorem lintegral_norm_add_smul_sq_multivariateGaussian {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosSemidef) (a : Vec d) (c : ℝ) :
    ∫⁻ w : Vec d, ENNReal.ofReal (‖a + c • w‖ ^ 2) ∂(multivariateGaussian 0 Sig) =
      ENNReal.ofReal (‖a‖ ^ 2 + c ^ 2 * Sig.trace) := by
  have hL : MemLp (fun w : Vec d ↦ w) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have h1 : Integrable (fun w : Vec d ↦ w) (multivariateGaussian 0 Sig) :=
    hL.integrable one_le_two
  have h2 : MemLp (fun w : Vec d ↦ a + c • w) 2 (multivariateGaussian 0 Sig) :=
    (memLp_const a).add (hL.const_smul c)
  rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_norm_pow'
    (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  have h3 : ∀ w : Vec d, ‖a + c • w‖ ^ 2 = ‖a‖ ^ 2 + 2 * c * ⟪a, w⟫ + c ^ 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h4 : ∫ w : Vec d, ⟪a, w⟫ ∂(multivariateGaussian 0 Sig) = 0 := by
    have h5 := (innerSL ℝ a).integral_comp_comm h1
    simpa using h5
  have h5 : Integrable (fun w : Vec d ↦ 2 * c * ⟪a, w⟫) (multivariateGaussian 0 Sig) :=
    ((innerSL ℝ a).integrable_comp h1).const_mul _
  have h6 : Integrable (fun w : Vec d ↦ c ^ 2 * ‖w‖ ^ 2) (multivariateGaussian 0 Sig) :=
    hL.integrable_norm_pow'.const_mul _
  have h7 : Integrable (fun w : Vec d ↦ ‖a‖ ^ 2 + 2 * c * ⟪a, w⟫) (multivariateGaussian 0 Sig) :=
    (integrable_const _).add h5
  simp_rw [h3]
  rw [integral_add h7 h6, integral_add (integrable_const _) h5, integral_const_mul,
    integral_const_mul, h4, integral_norm_sq_multivariateGaussian hSig]
  simp

/-! ### The deterministic part of a step -/

/-- For `α < 1` and `ε > 0` the function `ε r² + C` dominates `r^(α+1)` if `C` is large. -/
private theorem exists_rpow_add_one_le {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ (α + 1) ≤ ε * r ^ 2 + C := by
  have hα' : 0 < 1 - α := by linarith
  set M : ℝ := ε⁻¹ ^ (1 - α)⁻¹ with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M ^ (α + 1), by positivity, fun r hr ↦ ?_⟩
  rcases le_total r M with h | h
  · exact (Real.rpow_le_rpow hr h (by linarith)).trans (le_add_of_nonneg_left (by positivity))
  · have hr0 : 0 < r := hM0.trans_le h
    have h1 : ε⁻¹ ≤ r ^ (1 - α) := by
      calc ε⁻¹ = M ^ (1 - α) := by
            rw [hM, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα'.ne', Real.rpow_one]
        _ ≤ r ^ (1 - α) := Real.rpow_le_rpow hM0.le h hα'.le
    have h2 : r ^ 2 = r ^ (α + 1) * r ^ (1 - α) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_two]
      congr 1
      ring
    have h3 : r ^ (α + 1) ≤ ε * r ^ 2 := by
      calc r ^ (α + 1) = ε * (r ^ (α + 1) * ε⁻¹) := by field_simp
        _ ≤ ε * (r ^ (α + 1) * r ^ (1 - α)) := by gcongr
        _ = ε * r ^ 2 := by rw [h2]
    exact h3.trans (le_add_of_nonneg_right (by positivity))

/-- For small `h` the deterministic part of the step satisfies
`‖x + h F(x)‖² ≤ (1 - h/4) ‖x‖² + h C`. -/
theorem exists_norm_add_smul_limitDrift_sq_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 16 → ∀ x : Vec d,
      ‖x + h • limitDrift α x‖ ^ 2 ≤ (1 - h / 4) * ‖x‖ ^ 2 + h * C := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_add_one_le hα hα1 (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨2 * C + 1, by positivity, fun h h0 h1 x ↦ ?_⟩
  have h2 : ⟪x, limitDrift α x⟫ ≤ -(‖x‖ ^ 2 / 2) + (1 / 8 * ‖x‖ ^ 2 + C) := by
    rw [inner_limitDrift hα]
    gcongr
    exact hC _ (norm_nonneg x)
  have h3 : ‖limitDrift α x‖ ^ 2 ≤ 2 + 8 * ‖x‖ ^ 2 := by
    calc ‖limitDrift α x‖ ^ 2 ≤ (1 + 2 * ‖x‖) ^ 2 := by
          gcongr
          exact norm_limitDrift_le hα hα1.le x
      _ ≤ 2 + 8 * ‖x‖ ^ 2 := by linarith [sq_nonneg (1 - 2 * ‖x‖)]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : h * ⟪x, limitDrift α x⟫ ≤ h * (-(‖x‖ ^ 2 / 2) + (1 / 8 * ‖x‖ ^ 2 + C)) := by gcongr
  have h5 : h ^ 2 * ‖limitDrift α x‖ ^ 2 ≤ h * (1 / 16) * (2 + 8 * ‖x‖ ^ 2) := by
    rw [sq h]
    gcongr
  linarith

end RWSD
