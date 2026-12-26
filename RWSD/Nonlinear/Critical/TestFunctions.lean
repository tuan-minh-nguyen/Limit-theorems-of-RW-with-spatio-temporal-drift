module

public import RWSD.Nonlinear.Critical.Moments
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The generator of the limiting equation

For a function `f` of class `C²` let

`ℒ f(x) = ⟨∇f(x), -x/2 + H(x)⟩ + (1/2) tr(Sig ∇²f(x))`.

This is the operator of the manuscript; it is called `generator α Sig f`. We consider functions with
values in a real normed space, so that `f` may be a real-valued function or a complex exponential.

A *test function* is a bounded function of class `C²` whose derivatives up to the order two are
bounded and whose second derivative is uniformly continuous. Functions of class `C²` with compact
support and the functions `x ↦ exp(i⟨x, ξ⟩)` are test functions. For a test function we prove
Taylor's formula with a uniform estimate of the remainder, and the estimate
`‖ℒ f(x)‖ ≤ C (1 + ‖x‖)`. -/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Test functions -/

/-- A bounded function of class `C²` whose first and second derivatives are bounded and whose second
derivative is uniformly continuous. -/
structure IsTestFunction (f : Vec d → F) : Prop where
  contDiff : ContDiff ℝ 2 f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C
  bounded_fderiv : ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C
  bounded_fderiv_fderiv : ∃ C, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C
  uniformContinuous : UniformContinuous (fderiv ℝ (fderiv ℝ f))

/-- The operator `ℒ f(x) = ⟨∇f(x), -x/2 + H(x)⟩ + (1/2) tr(Sig ∇²f(x))`. -/
noncomputable def generator (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (f : Vec d → F) (x : Vec d) :
    F :=
  fderiv ℝ f x (limitDrift α x) + (1 / 2 : ℝ) • ∑ a, ∑ b, Sig a b •
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)

theorem continuous_fderiv_fderiv {f : Vec d → F} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero

theorem differentiable_fderiv {f : Vec d → F} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

private theorem bounded_and_uniformContinuous_fderiv {g : Vec d → F}
    (h : Continuous (fderiv ℝ g)) (hc : HasCompactSupport g) :
    (∃ C, ∀ x, ‖fderiv ℝ g x‖ ≤ C) ∧ UniformContinuous (fderiv ℝ g) :=
  ⟨h.bounded_above_of_compact_support (hc.fderiv ℝ),
    (hc.fderiv ℝ).uniformContinuous_of_continuous h⟩

/-- Functions of class `C²` with compact support are test functions. -/
theorem isTestFunction_of_contDiff {f : Vec d → F} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : IsTestFunction f where
  contDiff := hf
  bounded := hf.continuous.bounded_above_of_compact_support hc
  bounded_fderiv :=
    (bounded_and_uniformContinuous_fderiv (hf.continuous_fderiv two_ne_zero) hc).1
  bounded_fderiv_fderiv :=
    (bounded_and_uniformContinuous_fderiv (continuous_fderiv_fderiv hf) (hc.fderiv ℝ)).1
  uniformContinuous :=
    (bounded_and_uniformContinuous_fderiv (continuous_fderiv_fderiv hf) (hc.fderiv ℝ)).2

namespace IsTestFunction

variable {f : Vec d → F}

/-- A common bound for a test function and its first two derivatives. -/
theorem exists_bound (hf : IsTestFunction f) : ∃ C, 0 ≤ C ∧ (∀ x, ‖f x‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := hf.bounded
  obtain ⟨C₁, h₁⟩ := hf.bounded_fderiv
  obtain ⟨C₂, h₂⟩ := hf.bounded_fderiv_fderiv
  refine ⟨max C₀ (max C₁ C₂), (norm_nonneg _).trans ((h₀ 0).trans (le_max_left _ _)),
    fun x ↦ (h₀ x).trans (le_max_left _ _),
    fun x ↦ (h₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x ↦ (h₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- `‖f(y) - f(x)‖ ≤ C ‖y - x‖`, where `C` is a bound for the first derivative. -/
theorem norm_sub_le (hf : IsTestFunction f) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x y : Vec d) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ ↦ (hf.contDiff.differentiable two_ne_zero) z) (fun z _ ↦ hC z) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)

end IsTestFunction

/-! ### Taylor's formula -/

/-- Taylor's formula of the order two. If `‖f''(x + θ y) - f''(x)‖ ≤ ω` for all `θ ∈ [0, 1]`, then
the remainder is at most `ω ‖y‖²`. -/
theorem norm_taylor_sub_le {f : Vec d → F} (hf : ContDiff ℝ 2 f) (x y : Vec d) {ω : ℝ}
    (hω : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + θ • y) - fderiv ℝ (fderiv ℝ f) x‖ ≤ ω) :
    ‖f (x + y) - f x - fderiv ℝ f x y - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x y y‖ ≤
      ω * ‖y‖ ^ 2 := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf2 : Differentiable ℝ (fderiv ℝ f) := differentiable_fderiv hf
  have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ ↦ x + θ • y) y θ := fun θ ↦ by
    simpa using ((hasDerivAt_id θ).smul_const y).const_add x
  have hω0 : 0 ≤ ω := (norm_nonneg (fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • y) -
    fderiv ℝ (fderiv ℝ f) x)).trans (hω 0 ⟨le_rfl, zero_le_one⟩)
  -- the first derivative along the segment
  set k : ℝ → F := fun θ ↦ fderiv ℝ f (x + θ • y) y - fderiv ℝ f x y -
    θ • fderiv ℝ (fderiv ℝ f) x y y with hk
  have hk' : ∀ θ : ℝ, HasDerivAt k
      (fderiv ℝ (fderiv ℝ f) (x + θ • y) y y - fderiv ℝ (fderiv ℝ f) x y y) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ f (x + θ • y))
        (fderiv ℝ (fderiv ℝ f) (x + θ • y) y) θ :=
      (hf2 (x + θ • y)).hasFDerivAt.comp_hasDerivAt θ (hline θ)
    have h2 : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ f (x + θ • y) y)
        (fderiv ℝ (fderiv ℝ f) (x + θ • y) y y) θ := by
      simpa using h1.clm_apply (hasDerivAt_const θ y)
    have h3 : HasDerivAt (fun θ : ℝ ↦ θ • fderiv ℝ (fderiv ℝ f) x y y)
        (fderiv ℝ (fderiv ℝ f) x y y) θ := by
      simpa using (hasDerivAt_id θ).smul_const (fderiv ℝ (fderiv ℝ f) x y y)
    exact (h2.sub_const _).sub h3
  have hk0 : k 0 = 0 := by simp [hk]
  have hkb : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖k θ‖ ≤ ω * ‖y‖ ^ 2 := by
    intro θ hθ
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun θ _ ↦ (hk' θ).hasDerivWithinAt) (C := ω * ‖y‖ ^ 2) (fun θ hθ ↦ ?_) θ hθ
    · rw [hk0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_of_le_one_right (by positivity) hθ.2)
    · have h2 : fderiv ℝ (fderiv ℝ f) (x + θ • y) y y - fderiv ℝ (fderiv ℝ f) x y y =
          (fderiv ℝ (fderiv ℝ f) (x + θ • y) - fderiv ℝ (fderiv ℝ f) x) y y := rfl
      rw [h2]
      refine (ContinuousLinearMap.le_opNorm₂ _ y y).trans ?_
      rw [mul_assoc, ← sq]
      gcongr
      exact hω θ ⟨hθ.1, hθ.2.le⟩
  -- the function itself
  set g : ℝ → F := fun θ ↦ f (x + θ • y) - θ • fderiv ℝ f x y -
    (θ ^ 2 / 2) • fderiv ℝ (fderiv ℝ f) x y y with hg
  have hg' : ∀ θ : ℝ, HasDerivAt g (k θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ ↦ f (x + θ • y)) (fderiv ℝ f (x + θ • y) y) θ :=
      (hf1 (x + θ • y)).hasFDerivAt.comp_hasDerivAt θ (hline θ)
    have h2 : HasDerivAt (fun θ : ℝ ↦ θ • fderiv ℝ f x y) (fderiv ℝ f x y) θ := by
      simpa using (hasDerivAt_id θ).smul_const (fderiv ℝ f x y)
    have h3 : HasDerivAt (fun θ : ℝ ↦ (θ ^ 2 / 2) • fderiv ℝ (fderiv ℝ f) x y y)
        (θ • fderiv ℝ (fderiv ℝ f) x y y) θ := by
      refine (((hasDerivAt_pow 2 θ).div_const 2).smul_const _).congr_deriv ?_
      congr 1
      simp
    exact (h1.sub h2).sub h3
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun θ _ ↦ (hg' θ).hasDerivWithinAt) fun θ hθ ↦ hkb θ ⟨hθ.1, hθ.2.le⟩
  refine le_trans (le_of_eq ?_) h1
  congr 1
  simp only [hg, one_smul, zero_smul, add_zero, one_pow, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div]
  abel

/-- Taylor's formula for a test function: for every `ε > 0` there is `η > 0` such that the remainder
is at most `ε ‖y‖² + 2 C ‖y‖² 1{‖y‖ > η}`, where `C` is a bound for the second derivative. -/
theorem IsTestFunction.exists_norm_taylor_sub_le {f : Vec d → F} (hf : IsTestFunction f) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ x y : Vec d,
    ‖f (x + y) - f x - fderiv ℝ f x y - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x y y‖ ≤
      ε * ‖y‖ ^ 2 + 2 * C * {y : Vec d | η < ‖y‖}.indicator (fun y ↦ ‖y‖ ^ 2) y := by
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)).trans (hC 0)
  obtain ⟨δ, hδ, h1⟩ := (Metric.uniformContinuous_iff (α := Vec d)
    (β := Vec d →L[ℝ] Vec d →L[ℝ] F)).1 hf.uniformContinuous ε hε
  have h1' : ∀ a b : Vec d, dist a b < δ →
      ‖fderiv ℝ (fderiv ℝ f) a - fderiv ℝ (fderiv ℝ f) b‖ < ε := fun a b hab ↦
    (dist_eq_norm (fderiv ℝ (fderiv ℝ f) a) (fderiv ℝ (fderiv ℝ f) b)).symm.trans_lt (h1 hab)
  refine ⟨δ / 2, by positivity, fun x y ↦ ?_⟩
  by_cases hy : δ / 2 < ‖y‖
  · rw [Set.indicator_of_mem (show y ∈ {y : Vec d | δ / 2 < ‖y‖} from hy)]
    have h2 := norm_taylor_sub_le hf.contDiff x y (ω := 2 * C) fun θ _ ↦ by
      refine (_root_.norm_sub_le (fderiv ℝ (fderiv ℝ f) (x + θ • y))
        (fderiv ℝ (fderiv ℝ f) x)).trans ?_
      linarith [hC (x + θ • y), hC x]
    have h3 : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
    linarith
  · rw [Set.indicator_of_notMem (show y ∉ {y : Vec d | δ / 2 < ‖y‖} from hy), mul_zero, add_zero]
    refine norm_taylor_sub_le hf.contDiff x y fun θ hθ ↦ ?_
    refine (h1' _ _ ?_).le
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    calc θ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr; exact hθ.2
      _ < δ := by linarith [not_lt.1 hy]

/-! ### Properties of the generator -/

/-- A bilinear form is determined by its values on the unit vectors. -/
theorem clm_apply_apply_eq_sum (B : Vec d →L[ℝ] Vec d →L[ℝ] F) (y z : Vec d) :
    B y z = ∑ a, ∑ b, (y a * z b) •
      B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  have h1 : ∀ v : Vec d, v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := fun v ↦ by
    have h2 := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h2
    exact h2.symm
  conv_lhs => rw [h1 y, h1 z]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm]

namespace IsTestFunction

variable {f : Vec d → F} {α : ℝ} (Sig : Matrix (Fin d) (Fin d) ℝ)

theorem continuous_generator (hf : IsTestFunction f) (hα : 0 < α) :
    Continuous (generator α Sig f) := by
  have h1 := hf.contDiff.continuous_fderiv two_ne_zero
  have h2 := continuous_fderiv_fderiv hf.contDiff
  refine (h1.clm_apply (DiffusionScheme.continuous_limitDrift hα)).add
    (Continuous.const_smul (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_) _)
  exact ((h2.clm_apply continuous_const).clm_apply continuous_const).const_smul _

/-- `‖ℒ f(x)‖ ≤ C (1 + ‖x‖)`. -/
theorem exists_norm_generator_le (hf : IsTestFunction f) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖generator α Sig f x‖ ≤ C * (1 + ‖x‖) := by
  obtain ⟨C, hC0, -, hC1, hC2⟩ := hf.exists_bound
  set S := ∑ a, ∑ b, |Sig a b| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨2 * C + S * C, by positivity, fun x ↦ ?_⟩
  have h1 : ‖fderiv ℝ f x (limitDrift α x)‖ ≤ C * (2 * (1 + ‖x‖)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    · exact hC1 x
    · linarith [DiffusionScheme.norm_limitDrift_le hα hα1.le x]
  have h2 : ‖∑ a, ∑ b, Sig a b • fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1)‖ ≤ S * C := by
    rw [hS, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    simp only [PiLp.norm_single, norm_one, mul_one]
    exact hC2 x
  calc ‖generator α Sig f x‖ ≤ C * (2 * (1 + ‖x‖)) + 1 / 2 * (S * C) := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
    _ ≤ (2 * C + S * C) * (1 + ‖x‖) := by
        have h3 : 0 ≤ S * C := by positivity
        have h4 : 0 ≤ S * C * ‖x‖ := by positivity
        linarith

end IsTestFunction

omit [NormedSpace ℝ F] in
/-- A continuous function with `‖g(x)‖ ≤ C (1 + ‖x‖)` satisfies
`‖g(x + y) - g(x)‖ ≤ ε (1 + ‖x‖)² + C_ε ‖y‖²` for every `ε > 0`. -/
theorem exists_norm_add_sub_le_of_linear_growth {g : Vec d → F} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x y, ‖g (x + y) - g x‖ ≤ ε * (1 + ‖x‖) ^ 2 + K * ‖y‖ ^ 2 := by
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 0)
    simpa using h1
  set R := 3 * C / ε with hR
  have hR0 : 0 ≤ R := by positivity
  -- uniform continuity on a ball
  have h1 := (isCompact_closedBall (0 : Vec d) (R + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  set δ' := min δ 1 with hδ'
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  refine ⟨C ^ 2 / (ε * δ' ^ 2) + C / δ', by positivity, fun x y ↦ ?_⟩
  have h3 : ‖g (x + y) - g x‖ ≤ 2 * C * (1 + ‖x‖) + C * ‖y‖ := by
    have h4 := _root_.norm_sub_le (g (x + y)) (g x)
    have h5 := hC (x + y)
    have h6 : C * (1 + ‖x + y‖) ≤ C * (1 + (‖x‖ + ‖y‖)) := by gcongr; exact norm_add_le x y
    linarith [hC x]
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hK : 0 ≤ C ^ 2 / (ε * δ' ^ 2) + C / δ' := by positivity
  rcases le_or_gt δ' ‖y‖ with hy | hy
  · -- large increments
    have h4 : 1 ≤ ‖y‖ / δ' := (one_le_div hδ0).2 hy
    have h5 : 2 * C * (1 + ‖x‖) ≤ ε * (1 + ‖x‖) ^ 2 + C ^ 2 / ε := by
      have h6 : 0 ≤ (ε * (1 + ‖x‖) - C) ^ 2 / ε := by positivity
      have h7 : (ε * (1 + ‖x‖) - C) ^ 2 / ε =
          ε * (1 + ‖x‖) ^ 2 + C ^ 2 / ε - 2 * C * (1 + ‖x‖) := by
        field_simp
        ring
      linarith
    have h6 : C ^ 2 / ε ≤ C ^ 2 / (ε * δ' ^ 2) * ‖y‖ ^ 2 := by
      calc C ^ 2 / ε = C ^ 2 / ε * 1 ^ 2 := by ring
        _ ≤ C ^ 2 / ε * (‖y‖ / δ') ^ 2 := by gcongr
        _ = _ := by field_simp
    have h7 : C * ‖y‖ ≤ C / δ' * ‖y‖ ^ 2 := by
      calc C * ‖y‖ = C * ‖y‖ * 1 := by ring
        _ ≤ C * ‖y‖ * (‖y‖ / δ') := by gcongr
        _ = _ := by field_simp
    calc ‖g (x + y) - g x‖ ≤ 2 * C * (1 + ‖x‖) + C * ‖y‖ := h3
      _ ≤ _ := by linarith
  · have hy1 : ‖y‖ < 1 := hy.trans_le (min_le_right _ _)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rcases le_or_gt ‖x‖ R with hx | hx
    · have h4 : ‖g (x + y) - g x‖ < ε := by
        rw [← dist_eq_norm]
        refine h2 (x + y) ?_ x ?_ ?_
        · rw [mem_closedBall_zero_iff]
          linarith [norm_add_le x y]
        · rw [mem_closedBall_zero_iff]
          linarith
        · rw [dist_eq_norm, add_sub_cancel_left]
          exact hy.trans_le (min_le_left _ _)
      calc ‖g (x + y) - g x‖ ≤ ε * 1 ^ 2 := by linarith
        _ ≤ ε * (1 + ‖x‖) ^ 2 := by gcongr
    · have h4 : 3 * C ≤ ε * (1 + ‖x‖) := by
        have h5 : 3 * C = ε * R := by rw [hR]; field_simp
        rw [h5]
        gcongr
        linarith
      calc ‖g (x + y) - g x‖ ≤ 2 * C * (1 + ‖x‖) + C * ‖y‖ := h3
        _ ≤ 2 * C * (1 + ‖x‖) + C * (1 + ‖x‖) := by gcongr; linarith
        _ = 3 * C * (1 + ‖x‖) := by ring
        _ ≤ ε * (1 + ‖x‖) * (1 + ‖x‖) := by gcongr
        _ = ε * (1 + ‖x‖) ^ 2 := by ring

end RWSD
