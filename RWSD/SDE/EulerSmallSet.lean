module

public import RWSD.SDE.EulerMoments
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.Integration

/-! # The Euler scheme: small sets

Let `F(x) = -x/2 + H(x)` be the drift of the limiting equation. We consider the Euler scheme with
`N + 1` steps of the size `h = 1/(N+1)`, which corresponds to the time `1`. The main result
`exists_eulerKernel_small` states that the laws of the scheme started from two points of a bounded
set overlap, uniformly in `N`: there is `κ > 0` such that `P(x, A) + P(y, Aᶜ) ≥ κ` for all
measurable sets `A`. Equivalently, `|P(x, A) - P(y, A)| ≤ 1 - κ` for all `A`.

The scheme is compared with the scheme without drift, whose law after `N + 1` steps from `x` is
`N(x, Sig)`; see `eulerKernel_zero_pow_apply`. The steps of the proof are as follows.

* The Cameron-Martin formula `lintegral_stdGaussian_add` for the standard Gaussian measure, and its
  consequence `lintegral_rpow_stdGaussian_le`, which is obtained from the Cauchy-Schwarz inequality.
* The comparison `lintegral_rpow_eulerKernel_zero_le` of one step with and without drift, and by
  induction the comparison `eulerKernel_zero_pow_le` of `n` steps. In a ball of radius `ρ` the drift
  is bounded, and the probability that the scheme without drift leaves the ball is at most
  `(‖x‖² + n h tr(Sig)) / ρ²`.
* The overlap `exists_le_stdGaussian_add_preimage` of the shifts of the standard Gaussian measure by
  vectors of a bounded set. -/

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

/-- Let `Z` be a standard Gaussian vector and `g ≥ 0`. By the Cameron-Martin formula and the
Cauchy-Schwarz inequality, `𝔼[g(Z)^(1/2)] ≤ (exp(‖a‖²) 𝔼[g(Z + a)])^(1/2)`. -/
theorem lintegral_rpow_stdGaussian_le (a : Vec d) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ^ (1 / 2 : ℝ) ∂(stdGaussian (Vec d)) ≤
      (ENNReal.ofReal (Real.exp (‖a‖ ^ 2)) * ∫⁻ z, g (z + a) ∂(stdGaussian (Vec d))) ^
        (1 / 2 : ℝ) := by
  set L : Vec d → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (⟪a, z⟫ - ‖a‖ ^ 2 / 2)) with hL
  set L' : Vec d → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-(⟪a, z⟫ - ‖a‖ ^ 2 / 2))) with hL'
  have hLm : Measurable L := by fun_prop
  have hLm' : Measurable L' := by fun_prop
  have h1 : ∀ z, L z * L' z = 1 := fun z ↦ by
    rw [hL, hL', ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  have h2 : ∫⁻ z, L' z ∂(stdGaussian (Vec d)) = ENNReal.ofReal (Real.exp (‖a‖ ^ 2)) := by
    have h3 : ∀ z, L' z = ENNReal.ofReal (Real.exp (‖a‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (⟪-a, z⟫ - ‖-a‖ ^ 2 / 2)) * 1) := fun z ↦ by
      simp only [hL', mul_one]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_neg_left, norm_neg]
      congr 2
      ring
    simp_rw [h3]
    rw [lintegral_const_mul _ (by fun_prop),
      ← lintegral_stdGaussian_add (-a) (f := fun _ ↦ 1) measurable_const]
    simp
  calc ∫⁻ z, g z ^ (1 / 2 : ℝ) ∂(stdGaussian (Vec d))
      = ∫⁻ z, L' z ^ (1 / 2 : ℝ) * (L z * g z) ^ (1 / 2 : ℝ) ∂(stdGaussian (Vec d)) := by
        refine lintegral_congr fun z ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, mul_comm (L' z), h1,
          one_mul]
    _ ≤ (∫⁻ z, L' z ∂(stdGaussian (Vec d))) ^ (1 / 2 : ℝ) *
          (∫⁻ z, L z * g z ∂(stdGaussian (Vec d))) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_norm_pow_le hLm'.aemeasurable (hLm.mul hg).aemeasurable
          (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by
        rw [h2, ← lintegral_stdGaussian_add a hg, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- The shifts of the standard Gaussian measure by two vectors of norm at most `M` overlap: there is
`m > 0`, which depends only on `M` and `d`, such that `ℙ(Z + a ∈ B) + ℙ(Z + b ∉ B) ≥ m` for all
measurable sets `B`. -/
theorem exists_le_stdGaussian_add_preimage (M : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ a b : Vec d, ‖a‖ ≤ M → ‖b‖ ≤ M → ∀ B : Set (Vec d), MeasurableSet B →
      ENNReal.ofReal m ≤ stdGaussian (Vec d) {z | z + a ∈ B} +
        stdGaussian (Vec d) {z | z + b ∈ Bᶜ} := by
  obtain ⟨r, hr⟩ := exists_pos_ball (μ := stdGaussian (Vec d)) (0 : Vec d)
    (IsProbabilityMeasure.ne_zero _)
  set U : Set (Vec d) := Metric.ball 0 (r : ℝ) with hU
  set c : ℝ := Real.exp (-(M * r) - M ^ 2 / 2) with hc
  have hUm : MeasurableSet U := Metric.isOpen_ball.measurableSet
  -- on the ball `U` the density of the shifted measure is at least `c`
  have key : ∀ a : Vec d, ‖a‖ ≤ M → ∀ B : Set (Vec d), MeasurableSet B →
      ENNReal.ofReal c * stdGaussian (Vec d) (U ∩ B) ≤ stdGaussian (Vec d) {z | z + a ∈ B} := by
    intro a ha B hB
    have hM : 0 ≤ M := (norm_nonneg a).trans ha
    calc ENNReal.ofReal c * stdGaussian (Vec d) (U ∩ B)
        = ∫⁻ z, (U ∩ B).indicator (fun _ ↦ ENNReal.ofReal c) z ∂(stdGaussian (Vec d)) := by
          rw [lintegral_indicator_const (hUm.inter hB)]
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, z⟫ - ‖a‖ ^ 2 / 2)) * B.indicator 1 z
            ∂(stdGaussian (Vec d)) := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ U ∩ B
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.2, Pi.one_apply, mul_one, hc]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h1 : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz.1).le
            have h2 : -(‖a‖ * ‖z‖) ≤ ⟪a, z⟫ := neg_le_of_abs_le (abs_real_inner_le_norm a z)
            have h3 : ‖a‖ * ‖z‖ ≤ M * r := by gcongr
            have h4 : ‖a‖ ^ 2 ≤ M ^ 2 := by gcongr
            linarith
          · rw [Set.indicator_of_notMem hz]
            exact zero_le
      _ = ∫⁻ z, B.indicator 1 (z + a) ∂(stdGaussian (Vec d)) :=
          (lintegral_stdGaussian_add a (measurable_one.indicator hB)).symm
      _ = stdGaussian (Vec d) {z | z + a ∈ B} :=
          lintegral_indicator_one (measurable_add_const a hB)
  refine ⟨c * (stdGaussian (Vec d) U).toReal,
    mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hr.ne' (measure_ne_top _ _)),
    fun a b ha hb B hB ↦ ?_⟩
  calc ENNReal.ofReal (c * (stdGaussian (Vec d) U).toReal)
      = ENNReal.ofReal c * stdGaussian (Vec d) U := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal c * stdGaussian (Vec d) (U ∩ B) +
          ENNReal.ofReal c * stdGaussian (Vec d) (U ∩ Bᶜ) := by
        rw [← mul_add, ← Set.sdiff_eq, measure_inter_add_sdiff _ hB]
    _ ≤ _ := add_le_add (key a ha B hB) (key b hb Bᶜ hB.compl)

open scoped MatrixOrder in
/-- A normal law with a positive definite covariance matrix is the image of the standard Gaussian
measure under an invertible linear map `T`; the map `S` is the inverse of `T`. -/
theorem exists_multivariateGaussian_eq_map {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    ∃ T S : Vec d →L[ℝ] Vec d, (∀ x, T (S x) = x) ∧
      multivariateGaussian 0 Sig = (stdGaussian (Vec d)).map T := by
  have h1 : IsUnit (CFC.sqrt Sig) := (CFC.isUnit_sqrt_iff Sig hSig.posSemidef.nonneg).2 hSig.isUnit
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sig),
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sig)⁻¹, fun x ↦ ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), map_one,
      one_apply_eq_self]
  · simp [multivariateGaussian]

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

/-! ### Comparison of the schemes with and without drift -/

/-- Comparison of one step. Let `Y₀` and `Y` be the positions after one step from `x` without drift
and with the drift `b`. Then `𝔼[g(Y₀)^(1/2)] ≤ (exp(h ‖S b(x)‖²) 𝔼[g(Y)])^(1/2)` for `g ≥ 0`, where
`S` is the inverse of a linear map that maps the standard Gaussian measure to `N(0, Sig)`. -/
theorem lintegral_rpow_eulerKernel_zero_le {b : Vec d → Vec d} (hb : Measurable b)
    {Sig : Matrix (Fin d) (Fin d) ℝ} {T S : Vec d →L[ℝ] Vec d} (hTS : ∀ x, T (S x) = x)
    (hT : multivariateGaussian 0 Sig = (stdGaussian (Vec d)).map T) {h : ℝ} (hh : 0 ≤ h) (x : Vec d)
    {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ^ (1 / 2 : ℝ) ∂(eulerKernel 0 Sig h x) ≤
      (ENNReal.ofReal (Real.exp (h * ‖S (b x)‖ ^ 2)) * ∫⁻ y, g y ∂(eulerKernel b Sig h x)) ^
        (1 / 2 : ℝ) := by
  have h1 := lintegral_rpow_stdGaussian_le (√h • S (b x)) (g := fun z ↦ g (x + √h • T z))
    (by fun_prop)
  have h2 : ‖√h • S (b x)‖ ^ 2 = h * ‖S (b x)‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hh]
  have h3 : ∀ z, x + √h • T (z + √h • S (b x)) = x + h • b x + √h • T z := fun z ↦ by
    rw [map_add, map_smul, hTS, smul_add, smul_smul, Real.mul_self_sqrt hh]
    abel
  rw [h2] at h1
  simp_rw [h3] at h1
  rw [lintegral_eulerKernel measurable_zero _ _ _ (by fun_prop), lintegral_eulerKernel hb _ _ _ hg,
    hT, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  simpa using h1

/-- Comparison of `n` steps. Suppose that `‖S b(x)‖² ≤ C` for `‖x‖ ≤ ρ`. Let `P₀` and `P` be the
probabilities that the scheme without drift and the scheme with the drift `b`, started from `x`, are
in the set `A` after `n` steps. Then
`P₀ ≤ (exp(n h C) P)^(1/2) + (‖x‖² + n h tr(Sig)) / ρ²`. The last term is an upper bound for the
probability that the scheme without drift leaves the ball of radius `ρ`. -/
theorem eulerKernel_zero_pow_le {b : Vec d → Vec d} (hb : Measurable b)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef) {T S : Vec d →L[ℝ] Vec d}
    (hTS : ∀ x, T (S x) = x) (hT : multivariateGaussian 0 Sig = (stdGaussian (Vec d)).map T)
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : ∀ x, ‖x‖ ≤ ρ → ‖S (b x)‖ ^ 2 ≤ C) {h : ℝ} (hh : 0 ≤ h)
    {A : Set (Vec d)} (hA : MeasurableSet A) (n : ℕ) (x : Vec d) :
    (eulerKernel 0 Sig h ^ n) x A ≤
      (ENNReal.ofReal (Real.exp (n * h * C)) * (eulerKernel b Sig h ^ n) x A) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal ((‖x‖ ^ 2 + n * h * Sig.trace) / ρ ^ 2) := by
  have hT0 : 0 ≤ Sig.trace := hSig.trace_nonneg
  induction n generalizing x with
  | zero =>
    refine le_trans (le_of_eq ?_) (le_add_right le_rfl)
    rw [eulerKernel_pow_zero_apply, eulerKernel_pow_zero_apply, Measure.dirac_apply' _ hA]
    by_cases hx : x ∈ A <;> simp [hx]
  | succ n ih =>
    have := isMarkovKernel_eulerKernel_pow (b := 0) measurable_zero Sig h (n + 1)
    rcases lt_or_ge ρ ‖x‖ with hx | hx
    · refine le_trans (prob_le_one.trans ?_) (le_add_left le_rfl)
      rw [ENNReal.one_le_ofReal, le_div_iff₀ (by positivity), one_mul]
      have h1 : ρ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * h * Sig.trace := by positivity
      linarith
    · have hK : Measurable fun y ↦ ENNReal.ofReal (Real.exp (n * h * C)) *
          (eulerKernel b Sig h ^ n) y A := (Kernel.measurable_coe _ hA).const_mul _
      have h1 : ∀ y : Vec d, ENNReal.ofReal ((‖y‖ ^ 2 + n * h * Sig.trace) / ρ ^ 2) =
          ENNReal.ofReal (1 / ρ ^ 2) * (ENNReal.ofReal (‖y‖ ^ 2) +
            ENNReal.ofReal (n * h * Sig.trace)) := fun y ↦ by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      have := isMarkovKernel_eulerKernel (b := 0) measurable_zero Sig h
      calc (eulerKernel 0 Sig h ^ (n + 1)) x A
          = ∫⁻ y, (eulerKernel 0 Sig h ^ n) y A ∂(eulerKernel 0 Sig h x) :=
            eulerKernel_pow_succ_apply' _ _ _ _ _ hA
        _ ≤ ∫⁻ y, ((ENNReal.ofReal (Real.exp (n * h * C)) *
              (eulerKernel b Sig h ^ n) y A) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal ((‖y‖ ^ 2 + n * h * Sig.trace) / ρ ^ 2)) ∂(eulerKernel 0 Sig h x) :=
            lintegral_mono fun y ↦ ih y
        _ = ∫⁻ y, (ENNReal.ofReal (Real.exp (n * h * C)) *
              (eulerKernel b Sig h ^ n) y A) ^ (1 / 2 : ℝ) ∂(eulerKernel 0 Sig h x) +
              ENNReal.ofReal ((‖x‖ ^ 2 + (n + 1 : ℕ) * h * Sig.trace) / ρ ^ 2) := by
            rw [lintegral_add_left (hK.pow_const _)]
            congr 1
            simp_rw [h1]
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
              lintegral_norm_sq_eulerKernel measurable_zero hSig hh, lintegral_const, measure_univ,
              mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            push_cast
            simp only [Pi.zero_apply, smul_zero, add_zero]
            ring
        _ ≤ (ENNReal.ofReal (Real.exp ((n + 1 : ℕ) * h * C)) *
              (eulerKernel b Sig h ^ (n + 1)) x A) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal ((‖x‖ ^ 2 + (n + 1 : ℕ) * h * Sig.trace) / ρ ^ 2) := by
            gcongr
            refine (lintegral_rpow_eulerKernel_zero_le hb hTS hT hh x hK).trans
              (ENNReal.rpow_le_rpow ?_ (by norm_num))
            rw [lintegral_const_mul _ (Kernel.measurable_coe _ hA),
              ← eulerKernel_pow_succ_apply' _ _ _ _ _ hA, ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            gcongr
            push_cast
            have h2 : h * ‖S (b x)‖ ^ 2 ≤ h * C := by gcongr; exact hC x hx
            linarith

/-! ### Small sets -/

/-- If `m ≤ ((e^C p)^(1/2) + m/4) + ((e^C q)^(1/2) + m/4)`, then `e^(-C) (m/4)² ≤ p + q`. -/
private theorem ofReal_exp_neg_mul_sq_le {m C : ℝ} (hm : 0 < m) {p q : ℝ≥0∞}
    (h : ENNReal.ofReal m ≤ (ENNReal.ofReal (Real.exp C) * p) ^ (1 / 2 : ℝ) +
      ENNReal.ofReal (m / 4) + ((ENNReal.ofReal (Real.exp C) * q) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (m / 4))) :
    ENNReal.ofReal (Real.exp (-C) * (m / 4) ^ 2) ≤ p + q := by
  have hm4 : 0 ≤ m / 4 := by positivity
  set u : ℝ≥0∞ := (ENNReal.ofReal (Real.exp C) * (p + q)) ^ (1 / 2 : ℝ) with hu
  have h1 : (ENNReal.ofReal (Real.exp C) * p) ^ (1 / 2 : ℝ) ≤ u :=
    ENNReal.rpow_le_rpow (by gcongr; exact le_self_add) (by norm_num)
  have h2 : (ENNReal.ofReal (Real.exp C) * q) ^ (1 / 2 : ℝ) ≤ u :=
    ENNReal.rpow_le_rpow (by gcongr; exact le_add_self) (by norm_num)
  have h3 : ENNReal.ofReal (m / 4) ≤ u := by
    by_contra hlt
    rw [not_le] at hlt
    refine absurd h (not_le.2 ?_)
    calc _ ≤ u + ENNReal.ofReal (m / 4) + (u + ENNReal.ofReal (m / 4)) := by gcongr
      _ < ENNReal.ofReal (m / 4) + ENNReal.ofReal (m / 4) +
            (ENNReal.ofReal (m / 4) + ENNReal.ofReal (m / 4)) := by
          have h4 : u + ENNReal.ofReal (m / 4) < ENNReal.ofReal (m / 4) + ENNReal.ofReal (m / 4) :=
            ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
          exact ENNReal.add_lt_add h4 h4
      _ = ENNReal.ofReal m := by
          rw [← ENNReal.ofReal_add hm4 hm4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have h4 : ENNReal.ofReal ((m / 4) ^ 2) ≤ ENNReal.ofReal (Real.exp C) * (p + q) := by
    calc ENNReal.ofReal ((m / 4) ^ 2) = ENNReal.ofReal (m / 4) ^ 2 := ENNReal.ofReal_pow hm4 2
      _ ≤ u ^ 2 := by gcongr
      _ = ENNReal.ofReal (Real.exp C) * (p + q) := by
          rw [hu, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  calc ENNReal.ofReal (Real.exp (-C) * (m / 4) ^ 2)
      = ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal ((m / 4) ^ 2) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (-C)) * (ENNReal.ofReal (Real.exp C) * (p + q)) := by gcongr
    _ = p + q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

/-- **Small sets** for the Euler scheme of the limiting equation. Consider `N + 1` steps of the size
`1/(N+1)`. The laws of the scheme started from two points `x`, `y` with `‖x‖² ≤ R` and `‖y‖² ≤ R`
overlap: there is `κ > 0`, which does not depend on `N`, such that `P(x, A) + P(y, Aᶜ) ≥ κ` for all
measurable sets `A`. -/
theorem exists_eulerKernel_small {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (R : ℝ) :
    ∃ κ > 0, ∀ (N : ℕ) (x y : Vec d), ‖x‖ ^ 2 ≤ R → ‖y‖ ^ 2 ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal κ ≤ (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x A +
        (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) y Aᶜ := by
  obtain ⟨T, S, hTS, hT⟩ := exists_multivariateGaussian_eq_map hSig
  have hT0 : 0 ≤ Sig.trace := hSig.posSemidef.trace_nonneg
  obtain ⟨m, hm, hmain⟩ := exists_le_stdGaussian_add_preimage (d := d) (‖S‖ * √R)
  -- the scheme without drift leaves the ball of radius `ρ` with probability at most `m / 4`
  set ρ : ℝ := √(4 * (|R| + Sig.trace + 1) / m) with hρ
  have hρ2 : ρ ^ 2 = 4 * (|R| + Sig.trace + 1) / m := Real.sq_sqrt (by positivity)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  -- the drift is bounded in this ball
  set C : ℝ := (‖S‖ * (1 + 2 * ρ)) ^ 2 with hC
  have hCb : ∀ x : Vec d, ‖x‖ ≤ ρ → ‖S (limitDrift α x)‖ ^ 2 ≤ C := fun x hx ↦ by
    have h1 : ‖S (limitDrift α x)‖ ≤ ‖S‖ * (1 + 2 * ρ) :=
      (S.le_opNorm _).trans (by
        gcongr
        exact (norm_limitDrift_le hα hα1.le x).trans (by gcongr))
    rw [hC]
    gcongr
  refine ⟨Real.exp (-C) * (m / 4) ^ 2, by positivity, fun N x y hx hy A hA ↦ ?_⟩
  have hh : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hNh : ((N + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)) = 1 := by
    push_cast
    field_simp
  -- the law of the scheme without drift
  have h1 : ∀ x : Vec d, ∀ B, MeasurableSet B →
      (eulerKernel 0 Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B =
        stdGaussian (Vec d) {z | z + S x ∈ T ⁻¹' B} := fun x B hB ↦ by
    rw [eulerKernel_zero_pow_apply hSig.posSemidef hh, hNh, hT, Real.sqrt_one,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hB]
    congr 1
    ext z
    simp [hTS, add_comm]
  have h2 : ∀ x : Vec d, ‖x‖ ^ 2 ≤ R → ‖S x‖ ≤ ‖S‖ * √R := fun x hx ↦
    (S.le_opNorm x).trans (by gcongr; exact Real.le_sqrt_of_sq_le hx)
  -- the comparison with the scheme without drift
  have h3 : ∀ x : Vec d, ‖x‖ ^ 2 ≤ R → ∀ B, MeasurableSet B →
      (eulerKernel 0 Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B ≤ (ENNReal.ofReal (Real.exp C) *
        (eulerKernel (limitDrift α) Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x B) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (m / 4) := fun x hx B hB ↦ by
    have h4 := eulerKernel_zero_pow_le (measurable_limitDrift α) hSig.posSemidef hTS hT hρ0 hCb hh
      hB (N + 1) x
    rw [hNh, one_mul, one_mul] at h4
    refine h4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity), hρ2]
    have h5 : m / 4 * (4 * (|R| + Sig.trace + 1) / m) = |R| + Sig.trace + 1 := by field_simp
    rw [h5]
    linarith [le_abs_self R]
  refine ofReal_exp_neg_mul_sq_le hm ?_
  calc ENNReal.ofReal m ≤ stdGaussian (Vec d) {z | z + S x ∈ T ⁻¹' A} +
        stdGaussian (Vec d) {z | z + S y ∈ (T ⁻¹' A)ᶜ} :=
        hmain _ _ (h2 x hx) (h2 y hy) _ (T.continuous.measurable hA)
    _ = (eulerKernel 0 Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) x A +
          (eulerKernel 0 Sig (1 / ((N : ℝ) + 1)) ^ (N + 1)) y Aᶜ := by
        rw [h1 x A hA, h1 y Aᶜ hA.compl, Set.preimage_compl]
    _ ≤ _ := add_le_add (h3 x hx A hA) (h3 y hy Aᶜ hA.compl)

end RWSD
