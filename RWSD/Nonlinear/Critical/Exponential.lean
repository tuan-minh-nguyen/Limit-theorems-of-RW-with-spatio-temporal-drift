module

public import RWSD.Nonlinear.Critical.TestFunctions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Complex exponentials as test functions

For `ξ ∈ ℝ^d` the function `e_ξ(x) = exp(i⟨x, ξ⟩)` is a test function, and

`ℒ e_ξ(x) = -(v(ξ) - i⟨F(x), ξ⟩) e_ξ(x)`, where `v(ξ) = (1/2) ⟨ξ, Sig ξ⟩` and `F(x) = -x/2 + H(x)`.
The coefficient `v(ξ) - i⟨F(x), ξ⟩` is called `expRate α Sig ξ x`. -/

@[expose] public section

open Filter
open scoped NNReal Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ}

/-- The function `e_ξ(x) = exp(i⟨x, ξ⟩)`. -/
noncomputable def expInner (ξ x : Vec d) : ℂ :=
  Complex.exp ((⟪x, ξ⟫ : ℝ) * Complex.I)

/-- The quadratic form `v(ξ) = (1/2) ⟨ξ, Sig ξ⟩`. -/
noncomputable def halfCov (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ : Vec d) : ℝ :=
  1 / 2 * ∑ a, ∑ b, Sig a b * (ξ a * ξ b)

/-- The linear function `x ↦ i⟨x, ξ⟩`. -/
private noncomputable def innerI (ξ : Vec d) : Vec d →L[ℝ] ℂ :=
  (innerSL ℝ ξ).smulRight Complex.I

private theorem innerI_apply (ξ x : Vec d) : innerI ξ x = (⟪x, ξ⟫ : ℝ) * Complex.I := by
  rw [innerI, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul,
    real_inner_comm]

private theorem expInner_eq (ξ : Vec d) : expInner ξ = fun x ↦ Complex.exp (innerI ξ x) := by
  funext x
  rw [expInner, innerI_apply]

theorem norm_expInner (ξ x : Vec d) : ‖expInner ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem hasFDerivAt_expInner (ξ x : Vec d) :
    HasFDerivAt (expInner ξ) (expInner ξ x • innerI ξ) x := by
  rw [expInner_eq]
  exact (innerI ξ).hasFDerivAt.cexp

private theorem fderiv_expInner (ξ : Vec d) :
    fderiv ℝ (expInner ξ) = fun x ↦ expInner ξ x • innerI ξ :=
  funext fun x ↦ (hasFDerivAt_expInner ξ x).fderiv

private theorem fderiv_fderiv_expInner (ξ : Vec d) : fderiv ℝ (fderiv ℝ (expInner ξ)) =
    fun x ↦ (expInner ξ x • innerI ξ).smulRight (innerI ξ) := by
  rw [fderiv_expInner]
  exact funext fun x ↦ ((hasFDerivAt_expInner ξ x).smul_const (innerI ξ)).fderiv

theorem contDiff_expInner (ξ : Vec d) : ContDiff ℝ 2 (expInner ξ) := by
  rw [expInner_eq]
  exact (innerI ξ).contDiff.cexp

theorem continuous_expInner (ξ : Vec d) : Continuous (expInner ξ) :=
  (contDiff_expInner ξ).continuous

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_smul_smulRight_le (L : E →L[ℝ] ℂ) (c : ℂ) :
    ‖(c • L).smulRight L‖ ≤ ‖c‖ * (‖L‖ * ‖L‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, norm_smul, norm_smul]
  calc ‖c‖ * ‖L x‖ * ‖L‖ ≤ ‖c‖ * (‖L‖ * ‖x‖) * ‖L‖ := by
        gcongr
        exact L.le_opNorm x
    _ = ‖c‖ * (‖L‖ * ‖L‖) * ‖x‖ := by ring

private theorem uniformContinuous_smul_smulRight (L : E →L[ℝ] ℂ) {g : E → ℂ} {K : ℝ≥0}
    (hg : LipschitzWith K g) : UniformContinuous fun x ↦ (g x • L).smulRight L := by
  suffices h0 : LipschitzWith (K * (‖L‖₊ * ‖L‖₊)) fun x ↦ (g x • L).smulRight L from
    h0.uniformContinuous
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : (g x • L).smulRight L - (g y • L).smulRight L = ((g x - g y) • L).smulRight L := by
    ext v w
    simp only [ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have h2 := hg.dist_le_mul x y
  rw [dist_eq_norm] at h2
  rw [dist_eq_norm, h1]
  calc ‖((g x - g y) • L).smulRight L‖ ≤ ‖g x - g y‖ * (‖L‖ * ‖L‖) := norm_smul_smulRight_le L _
    _ ≤ K * dist x y * (‖L‖ * ‖L‖) := by gcongr
    _ = _ := by
        push_cast
        ring

end Bilinear

private theorem lipschitzWith_expInner (ξ : Vec d) : LipschitzWith ‖innerI ξ‖₊ (expInner ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ ↦ (hasFDerivAt_expInner ξ z).differentiableAt) (fun z _ ↦ ?_) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rw [fderiv_expInner, norm_smul, norm_expInner, one_mul, coe_nnnorm]

/-- The function `e_ξ(x) = exp(i⟨x, ξ⟩)` is a test function. -/
theorem isTestFunction_expInner (ξ : Vec d) : IsTestFunction (expInner ξ) where
  contDiff := contDiff_expInner ξ
  bounded := ⟨1, fun x ↦ (norm_expInner ξ x).le⟩
  bounded_fderiv := by
    refine ⟨‖innerI ξ‖, fun x ↦ ?_⟩
    rw [fderiv_expInner, norm_smul, norm_expInner, one_mul]
  bounded_fderiv_fderiv := by
    refine ⟨‖innerI ξ‖ * ‖innerI ξ‖, fun x ↦ ?_⟩
    rw [fderiv_fderiv_expInner]
    refine (norm_smul_smulRight_le (innerI ξ) (expInner ξ x)).trans ?_
    rw [norm_expInner, one_mul]
  uniformContinuous := by
    rw [fderiv_fderiv_expInner]
    exact uniformContinuous_smul_smulRight (innerI ξ) (lipschitzWith_expInner ξ)

/-- The coefficient `c(x) = v(ξ) - i⟨F(x), ξ⟩`. -/
noncomputable def expRate (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ x : Vec d) : ℂ :=
  halfCov Sig ξ - (⟪limitDrift α x, ξ⟫ : ℝ) * Complex.I

theorem continuous_expRate {α : ℝ} (hα : 0 < α) (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ : Vec d) :
    Continuous (expRate α Sig ξ) :=
  continuous_const.sub ((Complex.continuous_ofReal.comp
    ((DiffusionScheme.continuous_limitDrift hα).inner continuous_const)).mul continuous_const)

theorem expRate_re (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ x : Vec d) :
    (expRate α Sig ξ x).re = halfCov Sig ξ := by
  simp [expRate]

/-- `‖c(x)‖ ≤ (|v(ξ)| + 2 ‖ξ‖) (1 + ‖x‖)`. -/
theorem norm_expRate_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (ξ x : Vec d) : ‖expRate α Sig ξ x‖ ≤ (|halfCov Sig ξ| + 2 * ‖ξ‖) * (1 + ‖x‖) := by
  have h1 : ‖((⟪limitDrift α x, ξ⟫ : ℝ) : ℂ) * Complex.I‖ ≤ 2 * (1 + ‖x‖) * ‖ξ‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    linarith [DiffusionScheme.norm_limitDrift_le hα hα1.le x]
  have h2 : ‖((halfCov Sig ξ : ℝ) : ℂ)‖ = |halfCov Sig ξ| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [h2]
  have h3 : 0 ≤ |halfCov Sig ξ| * ‖x‖ := by positivity
  linarith

/-- `ℒ e_ξ(x) = -c(x) e_ξ(x)`, where `c(x) = v(ξ) - i⟨F(x), ξ⟩`. -/
theorem generator_expInner (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ x : Vec d) :
    generator α Sig (expInner ξ) x = -(expRate α Sig ξ x * expInner ξ x) := by
  have h1 : ∀ a : Fin d, innerI ξ (EuclideanSpace.single a 1) = ξ a * Complex.I := by
    intro a
    rw [innerI_apply, EuclideanSpace.inner_single_left]
    simp
  have h2 : ∀ a b : Fin d, Sig a b • fderiv ℝ (fderiv ℝ (expInner ξ)) x
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      -((Sig a b * (ξ a * ξ b) : ℝ) * expInner ξ x) := by
    intro a b
    rw [fderiv_fderiv_expInner]
    change Sig a b • ((expInner ξ x • innerI ξ).smulRight (innerI ξ))
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = _
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, h1, Complex.real_smul]
    push_cast
    linear_combination (Sig a b : ℂ) * expInner ξ x * ξ a * ξ b * Complex.I_mul_I
  have h3 : fderiv ℝ (expInner ξ) x (limitDrift α x) =
      expInner ξ x * ((⟪limitDrift α x, ξ⟫ : ℝ) * Complex.I) := by
    rw [fderiv_expInner]
    change (expInner ξ x • innerI ξ) (limitDrift α x) = _
    rw [smul_apply, innerI_apply, smul_eq_mul]
  rw [generator, h3]
  simp_rw [h2, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [expRate, halfCov, Complex.real_smul]
  push_cast
  ring

end RWSD
