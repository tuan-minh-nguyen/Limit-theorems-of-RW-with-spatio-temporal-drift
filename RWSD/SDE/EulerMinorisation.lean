module

public import RWSD.SDE.EulerMoments
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration

/-! # The Euler scheme: the minorisation condition

Let `F(x) = -x/2 + H(x)` be the drift of the limiting equation. We consider the Euler scheme with
`N + 1` steps of the size `h = 1/(N+1)`, which corresponds to the time `1`. The main result
`exists_eulerKernel_minorisation` is the minorisation condition: for every `R` there are `κ > 0` and
a probability measure `ν`, which do not depend on `N`, such that the law of the scheme started from
`x` is at least `κ ν` for all `x` with `‖x‖² ≤ R`. In the manuscript this follows from the lower
Gaussian bound for the transition density, which is cited from the literature. Here `ν` is the law
`N(0, Sig)`, conditioned to the unit ball.

The scheme is compared with the scheme without drift, whose law at the time `t` started from `x` is
`N(x, t Sig)`; see `eulerKernel_zero_pow_apply`. By the Cameron-Martin formula the law of the scheme
has the density `exp(Z)` with respect to the scheme without drift, where `Z` is the sum of the terms

`ζ_k = ⟪P F(X_k), X_{k+1} - X_k⟫ - h ⟪P F(X_k), F(X_k)⟫ / 2`, `P = Sig⁻¹`.

Since `exp(Z) ≥ exp(-C) (1 + C + Z)`, the probability that the scheme is in a set `A` at the time `1`
is at least `exp(-C) 𝔼[(1 + C + Z) 1_A(X_{N+1})]`, and it is sufficient to show
`𝔼[Z 1_A(X_{N+1})] ≥ -C ℙ(X_{N+1} ∈ A)` for all subsets `A` of the unit ball. The increments of the
scheme without drift between the times `k h` and `1` are exchangeable, and hence

`𝔼[⟪v, X_{k+1} - X_k⟫ 1_A(X_{N+1})] = 𝔼[⟪v, X_{N+1} - X_k⟫ 1_A(X_{N+1})] / (N + 1 - k)`.

Given `X_{N+1}`, the vector `X_{N+1} - X_k` is of the order `√(1 - k h)`, and `h ∑_k (1 - k h)^(-1/2)`
is bounded. We formulate both facts with the invariance of the measure `N(0, Sig) ⊗ N(0, Sig)` under
rotations; see `measurePreserving_rotation`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RWSD

variable {d : ℕ}

/-! ### Shifts of Gaussian measures -/

/-- The measure `N(a, 1)` has the density `exp(a x - a²/2)` with respect to `N(0, 1)`. -/
theorem gaussianReal_map_add_eq_withDensity (a : ℝ) :
    (gaussianReal 0 1).map (fun x ↦ x + a) = (gaussianReal 0 1).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  simp only [NNReal.coe_one]
  ring

/-- The density of a shift of the product of the measures `N(0, 1)` is the product of the
one-dimensional densities. -/
theorem pi_gaussianReal_map_add_eq_withDensity {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x i ↦ x i + a i) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).withDensity
        fun x ↦ ∏ i, ENNReal.ofReal (Real.exp (a i * x i - a i ^ 2 / 2)) := by
  rw [Measure.pi_map_pi (f := fun i x ↦ x + a i) fun i ↦ by fun_prop]
  refine Measure.pi_eq fun s hs ↦ ?_
  set f : ι → ℝ → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (Real.exp (a i * x - a i ^ 2 / 2)) with hf
  have hfm : ∀ i, Measurable (f i) := fun i ↦ by fun_prop
  have hgm : ∀ i, Measurable ((s i).indicator (f i)) := fun i ↦ (hfm i).indicator (hs i)
  have hs' : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hs', ← lintegral_indicator hs']
  have h1 : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun x ↦ ∏ i, f i (x i)) x =
      ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) (f i)).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  refine (lintegral_congr h1).trans ?_
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → ℝ) ↦ (s i).indicator (f i) (x i))
    (iIndepFun_pi (X := fun i ↦ (s i).indicator (f i)) fun i ↦ (hgm i).aemeasurable)
    fun i ↦ (hgm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).lintegral_comp (hgm i),
    lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
    ← gaussianReal_map_add_eq_withDensity]

/-- **The Cameron-Martin formula** for the standard Gaussian measure on `ℝ^d`: the shift by `a` has
the density `exp(⟪a, z⟫ - ‖a‖²/2)`. -/
theorem lintegral_stdGaussian_add (a : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (z + a) ∂(stdGaussian (Vec d)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, z⟫ - ‖a‖ ^ 2 / 2)) * f z ∂(stdGaussian (Vec d)) := by
  have h1 : ∀ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (⟪a, WithLp.toLp 2 x⟫ - ‖a‖ ^ 2 / 2)) =
      ∏ i, ENNReal.ofReal (Real.exp (a i * x i - a i ^ 2 / 2)) := by
    intro x
    have h2 : ⟪a, WithLp.toLp 2 x⟫ = ∑ i, a i * x i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div, EuclideanSpace.real_norm_sq_eq, h2]
  have hm : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Vec d) := by fun_prop
  have hfm : Measurable fun x : Fin d → ℝ ↦ f (WithLp.toLp 2 x) := hf.comp hm
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) hm, lintegral_map (by fun_prop) hm]
  simp_rw [h1]
  calc ∫⁻ x : Fin d → ℝ, f (WithLp.toLp 2 x + a) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
      = ∫⁻ y, f (WithLp.toLp 2 y)
          ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map fun x i ↦ x i + a i) := by
        rw [lintegral_map hfm (by fun_prop)]
        rfl
    _ = _ := by
        rw [pi_gaussianReal_map_add_eq_withDensity,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfm]
        rfl

open scoped MatrixOrder in
/-- A normal law with a positive definite covariance matrix is the image of the standard Gaussian
measure under an invertible linear map `T`; the map `S` is the inverse of `T`. -/
theorem exists_multivariateGaussian_eq_map {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    ∃ T S : Vec d →L[ℝ] Vec d, (∀ x, T (S x) = x) ∧ (∀ x, S (T x) = x) ∧
      multivariateGaussian 0 Sig = (stdGaussian (Vec d)).map T := by
  have h1 : IsUnit (CFC.sqrt Sig) := (CFC.isUnit_sqrt_iff Sig hSig.posSemidef.nonneg).2 hSig.isUnit
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sig),
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sig)⁻¹, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), map_one,
      one_apply_eq_self]
  · rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), map_one,
      one_apply_eq_self]
  · simp [multivariateGaussian]

/-- **The Cameron-Martin formula** for the measure `N(0, Sig)`: there is a linear map `P`, the inverse
of `Sig`, such that the shift by `a` has the density `exp(⟪P a, w⟫ - ⟪P a, a⟫/2)`. -/
theorem exists_lintegral_multivariateGaussian_add {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosDef) :
    ∃ P : Vec d →L[ℝ] Vec d, ∀ (a : Vec d) (f : Vec d → ℝ≥0∞), Measurable f →
      ∫⁻ w, f (w + a) ∂(multivariateGaussian 0 Sig) =
        ∫⁻ w, ENNReal.ofReal (Real.exp (⟪P a, w⟫ - ⟪P a, a⟫ / 2)) * f w
          ∂(multivariateGaussian 0 Sig) := by
  obtain ⟨T, S, hTS, hST, hT⟩ := exists_multivariateGaussian_eq_map hSig
  refine ⟨S.adjoint ∘L S, fun a f hf ↦ ?_⟩
  have hTm : Measurable T := T.continuous.measurable
  rw [hT, lintegral_map (by fun_prop) hTm, lintegral_map (by fun_prop) hTm]
  have h1 := lintegral_stdGaussian_add (S a) (f := fun z ↦ f (T z)) (by fun_prop)
  simp only [map_add, hTS] at h1
  rw [h1]
  refine lintegral_congr fun z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hST,
    real_inner_self_eq_norm_sq]

/-- If `W₁` and `W₂` are independent with the law `N(0, Sig)` and `s + t = 1`, then the pair
`(√s W₁ - √t W₂, √t W₁ + √s W₂)` has the same law as `(W₁, W₂)`. -/
theorem measurePreserving_rotation (Sig : Matrix (Fin d) (Fin d) ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) :
    MeasurePreserving (fun p : Vec d × Vec d ↦ (√s • p.1 - √t • p.2, √t • p.1 + √s • p.2))
      ((multivariateGaussian 0 Sig).prod (multivariateGaussian 0 Sig))
      ((multivariateGaussian 0 Sig).prod (multivariateGaussian 0 Sig)) := by
  have h1 : √s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hcos : Real.cos (-Real.arccos √s) = √s := by
    rw [Real.cos_neg, Real.cos_arccos (by linarith [Real.sqrt_nonneg s]) h1]
  have hsin : Real.sin (-Real.arccos √s) = -√t := by
    rw [Real.sin_neg, Real.sin_arccos, Real.sq_sqrt hs, ← hst, add_sub_cancel_left]
  have h2 : (fun p : Vec d × Vec d ↦ (√s • p.1 - √t • p.2, √t • p.1 + √s • p.2)) =
      ContinuousLinearMap.rotation (-Real.arccos √s) := by
    funext p
    rw [ContinuousLinearMap.rotation_apply, hcos, hsin, neg_smul, neg_neg, sub_eq_add_neg]
  rw [h2]
  exact ⟨(ContinuousLinearMap.rotation _).continuous.measurable,
    IsGaussian.map_rotation_eq_self integral_id_multivariateGaussian' _⟩

/-! ### The scheme without drift -/

/-- If `W` and `W'` are independent with the law `N(0, Sig)`, then `s W + t W'` has the law of
`√(s² + t²) W`. -/
theorem map_smul_conv_map_smul_multivariateGaussian {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosSemidef) (s t : ℝ) :
    ((multivariateGaussian 0 Sig).map fun w : Vec d ↦ s • w) ∗
      ((multivariateGaussian 0 Sig).map fun w : Vec d ↦ t • w) =
      (multivariateGaussian 0 Sig).map fun w : Vec d ↦ √(s ^ 2 + t ^ 2) • w := by
  have hp (r : ℝ) : IsProbabilityMeasure ((multivariateGaussian 0 Sig).map fun w : Vec d ↦ r • w) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hq : ∀ (r : ℝ) (v : Vec d), charFun ((multivariateGaussian 0 Sig).map fun w ↦ r • w) v =
      Complex.exp (((-(r ^ 2 * (v.ofLp ⬝ᵥ Sig.mulVec v.ofLp) / 2) : ℝ) : ℂ)) := fun r v ↦ by
    rw [charFun_map_smul, charFun_multivariateGaussian hSig]
    congr 1
    simp only [inner_zero_right, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  refine Measure.ext_of_charFun (funext fun v ↦ ?_)
  rw [charFun_conv, hq, hq, hq, ← Complex.exp_add, ← Complex.ofReal_add,
    Real.sq_sqrt (by positivity)]
  congr 2
  ring

/-- Without drift, the law of the scheme after `n` steps from `x` is the law of `x + √(n h) W`,
where `W` has the law `N(0, Sig)`. -/
theorem eulerKernel_zero_pow_apply {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef) {h : ℝ}
    (hh : 0 ≤ h) (n : ℕ) (x : Vec d) :
    (eulerKernel 0 Sig h ^ n) x = (multivariateGaussian 0 Sig).map fun w ↦ x + √(n * h) • w := by
  induction n generalizing x with
  | zero =>
    rw [eulerKernel_pow_zero_apply]
    simp
  | succ n ih =>
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have h1 : √((n + 1 : ℕ) * h) = √(√h ^ 2 + √(n * h) ^ 2) := by
      rw [Real.sq_sqrt hh, Real.sq_sqrt (by positivity)]
      congr 1
      push_cast
      ring
    have h2 : Measurable fun u : Vec d ↦ f (x + u) := by fun_prop
    rw [lintegral_eulerKernel_pow_succ' _ _ _ _ _ hf, h1]
    simp_rw [ih]
    calc ∫⁻ y, ∫⁻ z, f z ∂((multivariateGaussian 0 Sig).map fun w ↦ y + √(n * h) • w)
          ∂(eulerKernel 0 Sig h x)
        = ∫⁻ y, ∫⁻ w, f (y + √(n * h) • w) ∂(multivariateGaussian 0 Sig)
            ∂(eulerKernel 0 Sig h x) :=
          lintegral_congr fun y ↦ lintegral_map hf (by fun_prop)
      _ = ∫⁻ v, ∫⁻ w, f (x + (√h • v + √(n * h) • w)) ∂(multivariateGaussian 0 Sig)
            ∂(multivariateGaussian 0 Sig) := by
          rw [lintegral_eulerKernel measurable_zero _ _ _
            (Measurable.lintegral_prod_right' (f := fun p : Vec d × Vec d ↦
              f (p.1 + √(n * h) • p.2)) (by fun_prop))]
          simp [add_assoc]
      _ = ∫⁻ u, f (x + u) ∂(((multivariateGaussian 0 Sig).map fun w : Vec d ↦ √h • w) ∗
            ((multivariateGaussian 0 Sig).map fun w : Vec d ↦ √(n * h) • w)) := by
          rw [Measure.lintegral_conv h2, lintegral_map _ (by fun_prop)]
          · exact lintegral_congr fun v ↦ by rw [lintegral_map (by fun_prop) (by fun_prop)]
          · exact Measurable.lintegral_prod_right' (f := fun p : Vec d × Vec d ↦
              f (x + (p.1 + p.2))) (by fun_prop)
      _ = _ := by
          rw [map_smul_conv_map_smul_multivariateGaussian hSig, lintegral_map h2 (by fun_prop),
            lintegral_map hf (by fun_prop)]

/-! ### The first moment of the logarithmic density -/

section FirstMoment

variable {Sig : Matrix (Fin d) (Fin d) ℝ} {A : Set (Vec d)}

/-- The values of `W` for which the scheme without drift, started from `x`, is in `A` at the time
`t`; its position is `x + √t W`. -/
private def hit (A : Set (Vec d)) (t : ℝ) (x : Vec d) : Set (Vec d) := {w | x + √t • w ∈ A}

private theorem measurableSet_hit (hA : MeasurableSet A) (t : ℝ) (x : Vec d) :
    MeasurableSet (hit A t x) :=
  (by fun_prop : Measurable fun w : Vec d ↦ x + √t • w) hA

private theorem integrable_inner_gaussian (v : Vec d) :
    Integrable (fun w : Vec d ↦ ⟪v, w⟫) (multivariateGaussian 0 Sig) :=
  IsGaussian.integrable_id.const_inner v

private theorem integral_inner_gaussian (v : Vec d) :
    ∫ w : Vec d, ⟪v, w⟫ ∂(multivariateGaussian 0 Sig) = 0 := by
  have h1 := integral_inner (𝕜 := ℝ) (f := fun w : Vec d ↦ w)
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 Sig)) v
  rw [h1, integral_id_multivariateGaussian, inner_zero_right]

/-- Let `W₁` and `W₂` be independent with the law `N(0, Sig)`. Then
`𝔼[(a + ⟪v, W₁⟫) 1_A(x + √h W₁ + √(n h) W₂)]` is the sum of `a ℙ(x + √((n+1) h) W₁ ∈ A)` and of
`(n+1)^(-1/2) 𝔼[⟪v, W₁⟫ 1_A(x + √((n+1) h) W₁)]`. For the proof we rotate the pair `(W₁, W₂)`. -/
private theorem integral_affine_mul_hit (hA : MeasurableSet A) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (a : ℝ) (x v : Vec d) :
    ∫ w, (a + ⟪v, w⟫) * (multivariateGaussian 0 Sig).real (hit A (n * h) (x + √h • w))
        ∂(multivariateGaussian 0 Sig) =
      a * (multivariateGaussian 0 Sig).real (hit A ((n + 1 : ℕ) * h) x) +
        (√((n + 1 : ℕ) : ℝ))⁻¹ * ∫ w in hit A ((n + 1 : ℕ) * h) x, ⟪v, w⟫
          ∂(multivariateGaussian 0 Sig) := by
  set γ := multivariateGaussian (0 : Vec d) Sig with hγ
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  set t : ℝ := n / ((n : ℝ) + 1) with ht
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hst : s + t = 1 := by rw [hs, ht]; field_simp; ring
  have hρ := measurePreserving_rotation Sig hs0 ht0 hst
  rw [← hγ] at hρ
  -- the coefficients after the rotation
  have c1 : √h * √s + √(n * h) * √t = √((n + 1 : ℕ) * h) := by
    have h1 : √h * √s = √(h / (n + 1)) := by
      rw [← Real.sqrt_mul hh, hs]
      congr 1
      ring
    have h2 : √(n * h) * √t = n * √(h / (n + 1)) := by
      rw [← Real.sqrt_mul (by positivity), ht,
        show (n : ℝ) * h * (n / (n + 1)) = (n : ℝ) ^ 2 * (h / (n + 1)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h3 : √((n + 1 : ℕ) * h) = (n + 1) * √(h / (n + 1)) := by
      rw [show ((n + 1 : ℕ) : ℝ) * h = ((n : ℝ) + 1) ^ 2 * (h / (n + 1)) by
        push_cast; field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h1, h2, h3]
    ring
  have c2 : √(n * h) * √s = √h * √t := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hh, hs, ht]
    congr 1
    ring
  have hvec : ∀ p : Vec d × Vec d, x + √h • (√s • p.1 - √t • p.2) +
      √(n * h) • (√t • p.1 + √s • p.2) = x + √((n + 1 : ℕ) * h) • p.1 := fun p ↦ by
    simp only [smul_sub, smul_add, smul_smul]
    rw [← c1, add_smul, c2]
    abel
  -- the function of the pair
  set E : Set (Vec d × Vec d) := {p | x + √h • p.1 + √(n * h) • p.2 ∈ A} with hE
  have hEm : MeasurableSet E :=
    (by fun_prop : Measurable fun p : Vec d × Vec d ↦ x + √h • p.1 + √(n * h) • p.2) hA
  set g : Vec d × Vec d → ℝ := E.indicator fun p ↦ a + ⟪v, p.1⟫ with hg
  have hgm : Measurable g := Measurable.indicator (by fun_prop) hEm
  have hi : Integrable (fun w : Vec d ↦ ⟪v, w⟫) γ := integrable_inner_gaussian v
  have hgi : Integrable g (γ.prod γ) :=
    (((integrable_const a).add hi).comp_fst γ).indicator hEm
  have h1 : ∫ p, g p ∂(γ.prod γ) =
      ∫ w, (a + ⟪v, w⟫) * γ.real (hit A (n * h) (x + √h • w)) ∂γ := by
    rw [integral_prod _ hgi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have h2 : (fun w' ↦ g (w, w')) =
        (hit A (n * h) (x + √h • w)).indicator fun _ ↦ a + ⟪v, w⟫ := by
      funext w'
      rfl
    simp only [h2]
    rw [integral_indicator_const _ (measurableSet_hit hA _ _), smul_eq_mul, mul_comm]
  have hB := measurableSet_hit hA ((n + 1 : ℕ) * h) x
  set B : Set (Vec d) := hit A ((n + 1 : ℕ) * h) x with hBdef
  have h2 : ∀ p : Vec d × Vec d, g (√s • p.1 - √t • p.2, √t • p.1 + √s • p.2) =
      (B.indicator (fun w ↦ a + √s * ⟪v, w⟫) p.1) * 1 +
        (B.indicator (fun _ ↦ -√t) p.1) * ⟪v, p.2⟫ := fun p ↦ by
    have h3 : (√s • p.1 - √t • p.2, √t • p.1 + √s • p.2) ∈ E ↔ p.1 ∈ B := by
      simp only [hE, hBdef, hit, Set.mem_ofPred_eq, hvec p]
    by_cases hp : p.1 ∈ B
    · rw [hg, Set.indicator_of_mem (h3.2 hp), Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      simp only [inner_sub_right, real_inner_smul_right]
      ring
    · rw [hg, Set.indicator_of_notMem fun h ↦ hp (h3.1 h), Set.indicator_of_notMem hp,
        Set.indicator_of_notMem hp]
      ring
  have i1 : Integrable (B.indicator fun w : Vec d ↦ a + √s * ⟪v, w⟫) γ :=
    ((integrable_const a).add (hi.const_mul _)).indicator hB
  have i2 : Integrable (B.indicator fun _ : Vec d ↦ -√t) γ := (integrable_const _).indicator hB
  rw [← h1, ← hρ.map_eq, integral_map hρ.measurable.aemeasurable hgm.aestronglyMeasurable]
  simp only [h2]
  rw [integral_add (i1.mul_prod (integrable_const (1 : ℝ))) (i2.mul_prod hi),
    integral_prod_mul (f := B.indicator fun w : Vec d ↦ a + √s * ⟪v, w⟫) (g := fun _ ↦ (1 : ℝ)),
    integral_prod_mul (f := B.indicator fun _ : Vec d ↦ -√t) (g := fun w ↦ ⟪v, w⟫),
    integral_inner_gaussian v, mul_zero, add_zero, integral_indicator hB,
    integral_add (integrable_const a).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul]
  have h3 : √s = (√((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [hs, one_div, Real.sqrt_inv]
    push_cast
    rfl
  rw [h3]
  simp [mul_comm]

end FirstMoment

/-! ### The lower bound for the scheme with drift -/

section LowerBound

variable {Sig : Matrix (Fin d) (Fin d) ℝ} {A : Set (Vec d)} {P : Vec d →L[ℝ] Vec d}
  {b : Vec d → Vec d}

/-- The integrand of the error term for a step from `p.1` with `m` steps remaining, where `p.2` is the
value of `W`. -/
private noncomputable def errIntegrand (P : Vec d →L[ℝ] Vec d) (b : Vec d → Vec d)
    (A : Set (Vec d)) (h : ℝ) (m : ℕ) : Vec d × Vec d → ℝ≥0∞ :=
  {p | p.1 + √(m * h) • p.2 ∈ A}.indicator fun p ↦ ENNReal.ofReal
    (√h * (√(m : ℝ))⁻¹ * (‖P (b p.1)‖ * ‖p.2‖) + h * (‖P (b p.1)‖ * ‖b p.1‖))

/-- The error term for a step from `y` with `m` steps remaining. -/
private noncomputable def err (Sig : Matrix (Fin d) (Fin d) ℝ) (P : Vec d →L[ℝ] Vec d)
    (b : Vec d → Vec d) (A : Set (Vec d)) (h : ℝ) (m : ℕ) (y : Vec d) : ℝ≥0∞ :=
  ∫⁻ w, errIntegrand P b A h m (y, w) ∂(multivariateGaussian 0 Sig)

private theorem measurable_errIntegrand (hb : Measurable b) (hA : MeasurableSet A) (h : ℝ)
    (m : ℕ) : Measurable (errIntegrand P b A h m) := by
  refine Measurable.indicator (by fun_prop) ?_
  exact (by fun_prop : Measurable fun p : Vec d × Vec d ↦ p.1 + √(m * h) • p.2) hA

private theorem measurable_err (hb : Measurable b) (hA : MeasurableSet A) (h : ℝ) (m : ℕ) :
    Measurable (err Sig P b A h m) :=
  (measurable_errIntegrand hb hA h m).lintegral_prod_right'

/-- One step. The factor `1 + c + ⟪√h P b(x), w⟫ - h ⟪P b(x), b(x)⟫ / 2` contains the logarithm of the
density of the step. -/
private theorem ofReal_mul_hit_le (hA : MeasurableSet A) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (c : ℝ)
    (x : Vec d) :
    ENNReal.ofReal ((1 + c) * (multivariateGaussian 0 Sig).real (hit A ((n + 1 : ℕ) * h) x)) ≤
      ∫⁻ w, ENNReal.ofReal ((1 + (c + (⟪√h • P (b x), w⟫ - h * ⟪P (b x), b x⟫ / 2))) *
        (multivariateGaussian 0 Sig).real (hit A (n * h) (x + √h • w)))
          ∂(multivariateGaussian 0 Sig) + err Sig P b A h (n + 1) x := by
  set γ := multivariateGaussian (0 : Vec d) Sig with hγ
  set v := √h • P (b x) with hv
  set a : ℝ := 1 + c - h * ⟪P (b x), b x⟫ / 2 with ha
  set q := γ.real (hit A ((n + 1 : ℕ) * h) x) with hq
  set r : ℝ := (√((n + 1 : ℕ) : ℝ))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hB := measurableSet_hit hA ((n + 1 : ℕ) * h) x
  have hi : Integrable (fun w : Vec d ↦ ⟪v, w⟫) γ := integrable_inner_gaussian v
  have hin : Integrable (fun w : Vec d ↦ ‖w‖) γ := IsGaussian.integrable_id.norm
  have h1 := integral_affine_mul_hit (Sig := Sig) hA hh n a x v
  rw [← hγ, ← hq, ← hr] at h1
  -- the integrand is integrable
  have hqm : Measurable fun w : Vec d ↦ γ.real (hit A (n * h) (x + √h • w)) := by
    have h2 : Measurable fun w : Vec d ↦ γ (hit A (n * h) (x + √h • w)) :=
      measurable_measure_prodMk_left
        ((by fun_prop : Measurable fun p : Vec d × Vec d ↦ x + √h • p.1 + √(n * h) • p.2) hA)
    exact h2.ennreal_toReal
  have i1 : Integrable (fun w ↦ (a + ⟪v, w⟫) * γ.real (hit A (n * h) (x + √h • w))) γ := by
    refine ((integrable_const a).add hi).mul_bdd (c := 1) hqm.aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  -- the error term
  set g : Vec d → ℝ := fun w ↦ √h * r * (‖P (b x)‖ * ‖w‖) + h * (‖P (b x)‖ * ‖b x‖) with hg
  have hg0 : ∀ w, 0 ≤ g w := fun w ↦ by positivity
  have i2 : Integrable g γ := ((hin.const_mul _).const_mul _).add (integrable_const _)
  have h2 : err Sig P b A h (n + 1) x =
      ENNReal.ofReal (∫ w in hit A ((n + 1 : ℕ) * h) x, g w ∂γ) := by
    rw [ofReal_integral_eq_lintegral_ofReal i2.integrableOn (ae_of_all _ hg0),
      ← lintegral_indicator hB]
    rfl
  have h3 : -(r * ∫ w in hit A ((n + 1 : ℕ) * h) x, ⟪v, w⟫ ∂γ) + h * ⟪P (b x), b x⟫ / 2 * q ≤
      ∫ w in hit A ((n + 1 : ℕ) * h) x, g w ∂γ := by
    have h4 : h * ⟪P (b x), b x⟫ / 2 * q =
        ∫ _ in hit A ((n + 1 : ℕ) * h) x, h * ⟪P (b x), b x⟫ / 2 ∂γ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h4, ← integral_const_mul, ← integral_neg,
      ← integral_add (f := fun w : Vec d ↦ -(r * ⟪v, w⟫)) (hi.const_mul r).neg.integrableOn
        (integrable_const _).integrableOn]
    refine integral_mono ((hi.const_mul r).neg.integrableOn.add (integrable_const _).integrableOn)
      i2.integrableOn fun w ↦ ?_
    have h5 : -⟪v, w⟫ ≤ √h * (‖P (b x)‖ * ‖w‖) := by
      refine ((neg_le_abs _).trans (abs_real_inner_le_norm v w)).trans (le_of_eq ?_)
      rw [hv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h), mul_assoc]
    have h6 : ⟪P (b x), b x⟫ / 2 ≤ ‖P (b x)‖ * ‖b x‖ := by
      have h7 := real_inner_le_norm (P (b x)) (b x)
      have h8 : 0 ≤ ‖P (b x)‖ * ‖b x‖ := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 hr0
    have h8 := mul_le_mul_of_nonneg_left h6 hh
    simp only [hg]
    linarith
  have h4 : ENNReal.ofReal (∫ w, (a + ⟪v, w⟫) * γ.real (hit A (n * h) (x + √h • w)) ∂γ) ≤
      ∫⁻ w, ENNReal.ofReal ((1 + (c + (⟪v, w⟫ - h * ⟪P (b x), b x⟫ / 2))) *
        γ.real (hit A (n * h) (x + √h • w))) ∂γ := by
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun w ↦ ?_
    rw [ha]
    congr 2
    ring
  rw [h2]
  refine le_trans ?_ ((ENNReal.ofReal_add_le).trans (add_le_add h4 le_rfl))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h1, ha]
  linarith

/-- The lower bound for `n` steps: `(1 + c) P₀ ≤ e^c P + R` for every real number `c`, where `P₀` and
`P` are the probabilities that the schemes without and with drift, started from `x`, are in `A` after
`n` steps, and `R` is the sum of the error terms. -/
private theorem ofReal_mul_hit_le_pow (hb : Measurable b)
    (hP : ∀ (a : Vec d) (f : Vec d → ℝ≥0∞), Measurable f →
      ∫⁻ w, f (w + a) ∂(multivariateGaussian 0 Sig) =
        ∫⁻ w, ENNReal.ofReal (Real.exp (⟪P a, w⟫ - ⟪P a, a⟫ / 2)) * f w
          ∂(multivariateGaussian 0 Sig))
    (hA : MeasurableSet A) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (x : Vec d) (c : ℝ) :
    ENNReal.ofReal ((1 + c) * (multivariateGaussian 0 Sig).real (hit A (n * h) x)) ≤
      ENNReal.ofReal (Real.exp c) * (eulerKernel b Sig h ^ n) x A +
        ∑ k ∈ Finset.range n, ∫⁻ y, err Sig P b A h (n - k) y ∂((eulerKernel 0 Sig h ^ k) x) := by
  induction n generalizing x c with
  | zero =>
    refine le_add_right ?_
    rw [eulerKernel_pow_zero_apply, Measure.dirac_apply' _ hA]
    have h1 : hit A ((0 : ℕ) * h) x = {_w | x ∈ A} := by
      ext w
      simp [hit]
    rw [h1]
    by_cases hx : x ∈ A
    · simp only [hx, Set.ofPred_true, probReal_univ, mul_one, Set.indicator_of_mem, Pi.one_apply]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp c])
    · simp [hx]
  | succ n ih =>
    set γ := multivariateGaussian (0 : Vec d) Sig with hγ
    have hKm : Measurable fun y ↦ (eulerKernel b Sig h ^ n) y A := Kernel.measurable_coe _ hA
    have hem : ∀ m, Measurable (err Sig P b A h m) := measurable_err hb hA h
    have hsm : ∀ k, Measurable fun y ↦
        ∫⁻ z, err Sig P b A h (n - k) z ∂((eulerKernel 0 Sig h ^ k) y) := fun k ↦
      (hem (n - k)).lintegral_kernel
    refine (ofReal_mul_hit_le (P := P) (b := b) hA hh n c x).trans ?_
    rw [← hγ]
    -- the density of the first step, times the probability after `n` further steps
    set F : Vec d → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp
      (⟪P (√h • b x), w⟫ - ⟪P (√h • b x), √h • b x⟫ / 2)) *
        (eulerKernel b Sig h ^ n) (x + √h • w) A with hF
    have hf : Measurable fun w : Vec d ↦ (eulerKernel b Sig h ^ n) (x + √h • w) A :=
      hKm.comp (by fun_prop)
    have hFm : Measurable F := Measurable.mul (by fun_prop) hf
    have h0 : ⟪√h • P (b x), √h • b x⟫ = h * ⟪P (b x), b x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hh]
    -- the induction hypothesis for the position after the first step
    have h1 : ∫⁻ w, ENNReal.ofReal ((1 + (c + (⟪√h • P (b x), w⟫ - h * ⟪P (b x), b x⟫ / 2))) *
        γ.real (hit A (n * h) (x + √h • w))) ∂γ ≤
        ∫⁻ w, (ENNReal.ofReal (Real.exp c) * F w + ∑ k ∈ Finset.range n,
          ∫⁻ z, err Sig P b A h (n - k) z ∂((eulerKernel 0 Sig h ^ k) (x + √h • w))) ∂γ := by
      refine lintegral_mono fun w ↦ (ih _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
      rw [hF, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, map_smul, h0]
    -- the Cameron-Martin formula
    have h2 : ∫⁻ w, F w ∂γ = (eulerKernel b Sig h ^ (n + 1)) x A := by
      rw [hF, ← hP _ (fun w ↦ (eulerKernel b Sig h ^ n) (x + √h • w) A) hf,
        eulerKernel_pow_succ_apply' _ _ _ _ _ hA, lintegral_eulerKernel hb _ _ _ hKm]
      refine lintegral_congr fun w ↦ ?_
      congr 1
      rw [smul_add, smul_smul, Real.mul_self_sqrt hh]
      congr 1
      abel
    have h3 : ∀ k, ∫⁻ w, ∫⁻ z, err Sig P b A h (n - k) z ∂((eulerKernel 0 Sig h ^ k) (x + √h • w))
        ∂γ = ∫⁻ z, err Sig P b A h (n + 1 - (k + 1)) z ∂((eulerKernel 0 Sig h ^ (k + 1)) x) :=
      fun k ↦ by
      rw [lintegral_eulerKernel_pow_succ' _ _ _ _ _ (hem _),
        lintegral_eulerKernel measurable_zero _ _ _ (by simpa using hsm k)]
      simp only [Pi.zero_apply, smul_zero, add_zero, Nat.add_sub_add_right, hγ]
    refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
    rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm, h2,
      lintegral_finsetSum (f := fun k (w : Vec d) ↦
        ∫⁻ z, err Sig P b A h (n - k) z ∂((eulerKernel 0 Sig h ^ k) (x + √h • w))) _
        fun k _ ↦ (hsm k).comp (by fun_prop), Finset.sum_range_succ', add_assoc]
    simp only [h3]
    rw [eulerKernel_pow_zero_apply, lintegral_dirac' _ (hem _), Nat.sub_zero]

/-! ### The error terms -/

/-- The error term of the step at the time `k h`, if `k + m` steps have the total length `1`. By the
rotation of the pair `(W₁, W₂)` it is a product. -/
private theorem lintegral_err_le (hSig : Sig.PosSemidef) (hb : Measurable b)
    (hb1 : ∀ y, ‖b y‖ ≤ 1 + 2 * ‖y‖) {h : ℝ} (hh : 0 ≤ h) {k m : ℕ}
    (hkm : ((k + m : ℕ) : ℝ) * h = 1) (hA : MeasurableSet A) {ρ : ℝ} (hρA : ∀ y ∈ A, ‖y‖ ≤ ρ)
    {R : ℝ} {x : Vec d} (hx : ‖x‖ ≤ R) :
    ∫⁻ y, err Sig P b A h m y ∂((eulerKernel 0 Sig h ^ k) x) ≤
      multivariateGaussian 0 Sig (hit A 1 x) * (ENNReal.ofReal
        ((√h * (√(m : ℝ))⁻¹ + h) * (‖P‖ * (2 + 4 * (ρ + R)) ^ 2)) *
          ∫⁻ w, ENNReal.ofReal ((1 + ‖w‖) ^ 2) ∂(multivariateGaussian 0 Sig)) := by
  set γ := multivariateGaussian (0 : Vec d) Sig with hγ
  set s : ℝ := k * h with hs
  set t : ℝ := m * h with ht
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hst : s + t = 1 := by
    rw [hs, ht, ← hkm]
    push_cast
    ring
  have hs1 : √s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have ht1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hrot := measurePreserving_rotation Sig hs0 ht0 hst
  rw [← hγ] at hrot
  have hB := measurableSet_hit hA 1 x
  set c : ℝ := √h * (√(m : ℝ))⁻¹ + h with hc
  set L : ℝ := 2 + 4 * (ρ + R) with hL
  have hm1 : Measurable fun p : Vec d × Vec d ↦ errIntegrand P b A h m (x + √s • p.1, p.2) :=
    (measurable_errIntegrand hb hA h m).comp (by fun_prop)
  -- the integrand after the rotation
  have key : ∀ p : Vec d × Vec d, errIntegrand P b A h m
      (x + √s • (√s • p.1 - √t • p.2), √t • p.1 + √s • p.2) ≤
        (hit A 1 x).indicator 1 p.1 *
          (ENNReal.ofReal (c * (‖P‖ * L ^ 2)) * ENNReal.ofReal ((1 + ‖p.2‖) ^ 2)) := by
    intro p
    have hvec : x + √s • (√s • p.1 - √t • p.2) + √t • (√t • p.1 + √s • p.2) = x + p.1 := by
      have h1 : x + √s • (√s • p.1 - √t • p.2) + √t • (√t • p.1 + √s • p.2) =
          x + (√s * √s + √t * √t) • p.1 := by module
      rw [h1, Real.mul_self_sqrt hs0, Real.mul_self_sqrt ht0, hst, one_smul]
    by_cases hp : x + p.1 ∈ A
    · have hp1 : p.1 ∈ hit A 1 x := by
        change x + √1 • p.1 ∈ A
        rwa [Real.sqrt_one, one_smul]
      rw [errIntegrand, Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, ← ht, hvec]; exact hp),
        Set.indicator_of_mem hp1, Pi.one_apply, one_mul, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρA _ hp)
      have hR0 : 0 ≤ R := (norm_nonneg _).trans hx
      have h2 : ‖p.1‖ ≤ ρ + R := by
        calc ‖p.1‖ = ‖(x + p.1) - x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x + p.1‖ + ‖x‖ := norm_sub_le _ _
          _ ≤ ρ + R := add_le_add (hρA _ hp) hx
      have hsm : ∀ (r : ℝ) (v : Vec d), 0 ≤ r → r ≤ 1 → ‖r • v‖ ≤ ‖v‖ := fun r v h0 h1 ↦ by
        rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg v) h1
      have h3 : ‖√t • p.1 + √s • p.2‖ ≤ (ρ + R) + ‖p.2‖ :=
        (norm_add_le _ _).trans (add_le_add ((hsm _ _ (Real.sqrt_nonneg t) ht1).trans h2)
          (hsm _ _ (Real.sqrt_nonneg s) hs1))
      have h4 : ‖x + √s • (√s • p.1 - √t • p.2)‖ ≤ R + ((ρ + R) + ‖p.2‖) := by
        refine (norm_add_le _ _).trans (add_le_add hx ((hsm _ _ (Real.sqrt_nonneg s) hs1).trans ?_))
        exact (norm_sub_le _ _).trans (add_le_add ((hsm _ _ (Real.sqrt_nonneg s) hs1).trans h2)
          (hsm _ _ (Real.sqrt_nonneg t) ht1))
      set y : Vec d := x + √s • (√s • p.1 - √t • p.2) with hy
      set w : Vec d := √t • p.1 + √s • p.2 with hw
      have hq := norm_nonneg p.2
      have hL0 : 0 ≤ L := by positivity
      have h5 : ‖b y‖ ≤ L * (1 + ‖p.2‖) := by
        refine (hb1 y).trans ?_
        rw [hL]
        nlinarith [mul_nonneg (add_nonneg hρ0 hR0) hq]
      have h6 : ‖w‖ ≤ L * (1 + ‖p.2‖) := by
        refine h3.trans ?_
        rw [hL]
        nlinarith [mul_nonneg (add_nonneg hρ0 hR0) hq]
      have h7 : ‖P (b y)‖ ≤ ‖P‖ * (L * (1 + ‖p.2‖)) := (P.le_opNorm _).trans (by gcongr)
      calc √h * (√(m : ℝ))⁻¹ * (‖P (b y)‖ * ‖w‖) + h * (‖P (b y)‖ * ‖b y‖)
          ≤ √h * (√(m : ℝ))⁻¹ * (‖P‖ * (L * (1 + ‖p.2‖)) * (L * (1 + ‖p.2‖))) +
              h * (‖P‖ * (L * (1 + ‖p.2‖)) * (L * (1 + ‖p.2‖))) := by gcongr
        _ = c * (‖P‖ * L ^ 2) * (1 + ‖p.2‖) ^ 2 := by
            rw [hc]
            ring
    · rw [errIntegrand, Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, ← ht, hvec]; exact hp)]
      exact zero_le
  calc ∫⁻ y, err Sig P b A h m y ∂((eulerKernel 0 Sig h ^ k) x)
      = ∫⁻ p, errIntegrand P b A h m (x + √s • p.1, p.2) ∂(γ.prod γ) := by
        rw [eulerKernel_zero_pow_apply hSig hh, lintegral_map (measurable_err hb hA h m)
          (by fun_prop), lintegral_prod _ hm1.aemeasurable]
        rfl
    _ = ∫⁻ p : Vec d × Vec d, errIntegrand P b A h m
          (x + √s • (√s • p.1 - √t • p.2), √t • p.1 + √s • p.2) ∂(γ.prod γ) :=
        (hrot.lintegral_comp hm1).symm
    _ ≤ ∫⁻ p : Vec d × Vec d, (hit A 1 x).indicator 1 p.1 *
          (ENNReal.ofReal (c * (‖P‖ * L ^ 2)) * ENNReal.ofReal ((1 + ‖p.2‖) ^ 2)) ∂(γ.prod γ) :=
        lintegral_mono key
    _ = _ := by
        rw [lintegral_prod_mul (f := (hit A 1 x).indicator 1) (g := fun w : Vec d ↦
          ENNReal.ofReal (c * (‖P‖ * L ^ 2)) * ENNReal.ofReal ((1 + ‖w‖) ^ 2))
          (measurable_one.indicator hB).aemeasurable (Measurable.aemeasurable (by fun_prop)),
          lintegral_indicator_one hB, lintegral_const_mul _ (by fun_prop)]

/-- `∑_{1 ≤ m ≤ n} m^(-1/2) ≤ 2 √n`. -/
private theorem sum_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (√((n - k : ℕ) : ℝ))⁻¹ ≤ 2 * √(n : ℝ) := by
  have h1 : ∑ k ∈ Finset.range n, (√((n - k : ℕ) : ℝ))⁻¹ =
      ∑ k ∈ Finset.range n, (√((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← Finset.sum_range_reflect (fun k ↦ (√((k + 1 : ℕ) : ℝ))⁻¹) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h2 := Finset.mem_range.1 hk
    rw [show n - 1 - k + 1 = n - k by omega]
  rw [h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have h4 : √((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    have h5 : (√((n + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * √((n + 1 : ℕ) : ℝ) - 2 * √(n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith [sq_nonneg (√((n + 1 : ℕ) : ℝ) - √(n : ℝ))]
    linarith

/-- The sum of the error terms is at most a multiple of the probability that the scheme without drift
is in `A` at the time `1`. -/
private theorem sum_lintegral_err_le (hSig : Sig.PosSemidef) (hb : Measurable b)
    (hb1 : ∀ y, ‖b y‖ ≤ 1 + 2 * ‖y‖) {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : (n : ℝ) * h = 1)
    (hA : MeasurableSet A) {ρ : ℝ} (hρA : ∀ y ∈ A, ‖y‖ ≤ ρ) {R : ℝ} {x : Vec d} (hx : ‖x‖ ≤ R) :
    ∑ k ∈ Finset.range n, ∫⁻ y, err Sig P b A h (n - k) y ∂((eulerKernel 0 Sig h ^ k) x) ≤
      ENNReal.ofReal (3 * (‖P‖ * (2 + 4 * (ρ + R)) ^ 2) *
        ∫ w : Vec d, (1 + ‖w‖) ^ 2 ∂(multivariateGaussian 0 Sig)) *
          multivariateGaussian 0 Sig (hit A 1 x) := by
  set γ := multivariateGaussian (0 : Vec d) Sig with hγ
  set K : ℝ := ‖P‖ * (2 + 4 * (ρ + R)) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hi : Integrable (fun w : Vec d ↦ (1 + ‖w‖) ^ 2) γ :=
    ((memLp_const (1 : ℝ)).add (IsGaussian.memLp_two_id (μ := γ)).norm).integrable_sq
  have hE : ∫⁻ w, ENNReal.ofReal ((1 + ‖w‖) ^ 2) ∂γ = ENNReal.ofReal (∫ w, (1 + ‖w‖) ^ 2 ∂γ) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w ↦ by positivity)).symm
  have h1 : ∑ k ∈ Finset.range n, (√h * (√((n - k : ℕ) : ℝ))⁻¹ + h) * K ≤ 3 * K := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hn]
    gcongr
    have h2 : √h * √(n : ℝ) = 1 := by
      rw [← Real.sqrt_mul hh, mul_comm, hn, Real.sqrt_one]
    calc √h * ∑ k ∈ Finset.range n, (√((n - k : ℕ) : ℝ))⁻¹ + 1
        ≤ √h * (2 * √(n : ℝ)) + 1 := by
          gcongr
          exact sum_inv_sqrt_le n
      _ = 3 := by linarith
  calc ∑ k ∈ Finset.range n, ∫⁻ y, err Sig P b A h (n - k) y ∂((eulerKernel 0 Sig h ^ k) x)
      ≤ ∑ k ∈ Finset.range n, γ (hit A 1 x) * (ENNReal.ofReal
          ((√h * (√((n - k : ℕ) : ℝ))⁻¹ + h) * K) * ENNReal.ofReal (∫ w, (1 + ‖w‖) ^ 2 ∂γ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← hE]
        refine lintegral_err_le hSig hb hb1 hh ?_ hA hρA hx
        rw [Nat.add_sub_cancel' (Finset.mem_range.1 hk).le, hn]
    _ = γ (hit A 1 x) * (ENNReal.ofReal (∑ k ∈ Finset.range n,
          (√h * (√((n - k : ℕ) : ℝ))⁻¹ + h) * K) * ENNReal.ofReal (∫ w, (1 + ‖w‖) ^ 2 ∂γ)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          fun k _ ↦ by positivity]
    _ ≤ γ (hit A 1 x) * (ENNReal.ofReal (3 * K) * ENNReal.ofReal (∫ w, (1 + ‖w‖) ^ 2 ∂γ)) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

end LowerBound

/-! ### The minorisation condition -/

/-- **The minorisation condition** for the Euler scheme of the limiting equation. Consider `N + 1`
steps of the size `1/(N+1)`. For every `R` there are `κ > 0` and a probability measure `ν`, which do
not depend on `N`, such that the law of the scheme started from `x` is at least `κ ν` for all `x` with
`‖x‖² ≤ R`. -/
theorem exists_eulerKernel_minorisation {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (R : ℝ) :
    ∃ (κ : ℝ) (ν : Measure (Vec d)), 0 < κ ∧ IsProbabilityMeasure ν ∧
      ∀ (N : ℕ) (x : Vec d), ‖x‖ ^ 2 ≤ R → ∀ A, MeasurableSet A →
        ENNReal.ofReal κ * ν A ≤
          (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x A := by
  obtain ⟨P, hP⟩ := exists_lintegral_multivariateGaussian_add hSig
  set γ := multivariateGaussian (0 : Vec d) Sig with hγ
  -- a ball `U` with positive probability
  obtain ⟨ρ, hρ⟩ := exists_pos_ball (μ := γ) (0 : Vec d) (IsProbabilityMeasure.ne_zero _)
  set U : Set (Vec d) := Metric.ball 0 (ρ : ℝ) with hU
  have hUm : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hUρ : ∀ y ∈ U, ‖y‖ ≤ ρ := fun y hy ↦ (mem_ball_zero_iff.1 hy).le
  set C : ℝ := 3 * (‖P‖ * (2 + 4 * (ρ + √R)) ^ 2) * ∫ w : Vec d, (1 + ‖w‖) ^ 2 ∂γ with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun w ↦ by positivity)
  set c₀ : ℝ := Real.exp (-(‖P‖ * √R * ρ) - ‖P‖ * √R * √R) with hc₀
  refine ⟨Real.exp (-C) * c₀ * (γ U).toReal, cond γ U,
    mul_pos (by positivity) (ENNReal.toReal_pos hρ.ne' (measure_ne_top _ _)),
    cond_isProbabilityMeasure hρ.ne', fun N x hx A hA ↦ ?_⟩
  have hx' : ‖x‖ ≤ √R := Real.le_sqrt_of_sq_le hx
  have hh : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hNh : ((N + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)) = 1 := by
    push_cast
    field_simp
  -- we consider the subset `A ∩ U` of the ball
  set B : Set (Vec d) := U ∩ A with hB
  have hBm : MeasurableSet B := hUm.inter hA
  have hBρ : ∀ y ∈ B, ‖y‖ ≤ ρ := fun y hy ↦ hUρ y hy.1
  -- the comparison with the scheme without drift
  have h1 : γ (hit B 1 x) ≤ ENNReal.ofReal (Real.exp C) *
      (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B := by
    have h2 := ofReal_mul_hit_le_pow (measurable_limitDrift α) hP hBm hh (N + 1) x C
    have h3 := sum_lintegral_err_le (P := P) hSig.posSemidef (measurable_limitDrift α)
      (norm_limitDrift_le hα hα1.le) hh hNh hBm hBρ hx'
    rw [← hγ, ← hC] at h3
    rw [hNh, ← hγ, add_mul, one_mul, ENNReal.ofReal_add measureReal_nonneg
      (mul_nonneg hC0 measureReal_nonneg), ENNReal.ofReal_mul hC0, ofReal_measureReal] at h2
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (h2.trans (add_le_add le_rfl h3))
  -- the comparison of the laws `N(x, Sig)` and `N(0, Sig)` on the ball
  have h4 : ENNReal.ofReal c₀ * γ B ≤ γ (hit B 1 x) := by
    have h5 : hit B 1 x = {w | w + x ∈ B} := by
      ext w
      simp [hit, add_comm]
    calc ENNReal.ofReal c₀ * γ B = ∫⁻ w, B.indicator (fun _ ↦ ENNReal.ofReal c₀) w ∂γ := by
          rw [lintegral_indicator_const hBm]
      _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (⟪P x, w⟫ - ⟪P x, x⟫ / 2)) * B.indicator 1 w ∂γ := by
          refine lintegral_mono fun w ↦ ?_
          by_cases hw : w ∈ B
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Pi.one_apply, mul_one, hc₀]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h6 : ‖P x‖ ≤ ‖P‖ * √R := (P.le_opNorm x).trans (by gcongr)
            have h7 : -(‖P‖ * √R * ρ) ≤ ⟪P x, w⟫ :=
              neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans (by
                gcongr
                exact hBρ w hw))
            have h8 : ⟪P x, x⟫ ≤ ‖P‖ * √R * √R :=
              (real_inner_le_norm _ _).trans (by gcongr)
            have h9 : 0 ≤ ‖P‖ * √R * √R := by positivity
            linarith
          · rw [Set.indicator_of_notMem hw]
            exact zero_le
      _ = ∫⁻ w, B.indicator 1 (w + x) ∂γ := (hP x _ (measurable_one.indicator hBm)).symm
      _ = γ (hit B 1 x) := by
          rw [h5]
          exact lintegral_indicator_one (measurable_add_const x hBm)
  have h5 : γ U ≠ 0 := hρ.ne'
  calc ENNReal.ofReal (Real.exp (-C) * c₀ * (γ U).toReal) * cond γ U A
      = ENNReal.ofReal (Real.exp (-C)) * (ENNReal.ofReal c₀ * γ B) := by
        rw [cond_apply hUm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc, ← mul_assoc (γ U),
          ENNReal.mul_inv_cancel h5 (measure_ne_top _ _), one_mul, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (-C)) * (ENNReal.ofReal (Real.exp C) *
          (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B) :=
        mul_le_mul' le_rfl (h4.trans h1)
    _ = (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
    _ ≤ _ := measure_mono Set.inter_subset_right

end RWSD
