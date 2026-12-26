module

public import RWSD.SDE.DriftEstimate
public import RWSD.SDE.StationaryGenerator
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The stationary density in dimension one

In dimension one every stationary distribution of the limiting equation of Theorem 1.1(b) with a
finite second moment has the density `p = q / ∫ q` with

`q(x) = exp(-(x²/2 - 2/(α+1) |x|^(α+1)) / Sig)`.

This is `IsStationaryDistribution.map_eq_withDensity`. The proof has three steps.

* Let `ρ` be the law of the coordinate under such a stationary distribution, and let
  `F(x) = -x/2 + |x|^(α-1) x` be the drift. Then `∫ (F ψ + (Sig/2) ψ') dρ = 0` for every
  continuously differentiable function `ψ` with compact support; see
  `IsStationaryDistribution.integral_scalarDrift_mul_add_eq_zero`.
* The function `q` satisfies `(Sig/2) q' = F q`, and it is integrable because `α + 1 < 2`.
* If `g` is continuous with compact support and `∫ g q dx = 0`, then the function
  `ψ(x) = 2 / (Sig q(x)) ∫_{-∞}^x g q` has compact support and satisfies `(Sig/2) ψ' + F ψ = g`.
  Therefore `∫ g dρ = 0`. It follows that `ρ` is a multiple of `q(x) dx`; see
  `eq_withDensity_of_integral_drift_eq_zero`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RWSD

variable {α s : ℝ}

/-! ### The drift in dimension one -/

/-- The drift `F(x) = -x/2 + |x|^(α-1) x` of the limiting equation in dimension one. -/
noncomputable def scalarDrift (α x : ℝ) : ℝ := -(1 / 2) * x + |x| ^ (α - 1) * x

private theorem norm_eq_abs_apply_zero (x : Vec 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The coordinate of the drift `limitDrift α x` in dimension one is `F(x_0)`. -/
theorem limitDrift_apply_zero (α : ℝ) (x : Vec 1) : limitDrift α x 0 = scalarDrift α (x 0) := by
  simp [limitDrift, driftField, scalarDrift, norm_eq_abs_apply_zero]

theorem continuous_scalarDrift (hα : 0 < α) : Continuous (scalarDrift α) := by
  have h1 : scalarDrift α = fun x ↦
      limitDrift α (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    funext x
    simp [limitDrift_apply_zero]
  have h2 : Continuous fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    continuous_id.smul continuous_const
  rw [h1]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
    ((euler_aux_continuous_limitDrift hα).comp h2)

/-- The drift has at most linear growth: `|F(x)| ≤ 1 + 2 |x|`. -/
theorem abs_scalarDrift_le (hα : 0 < α) (hα1 : α < 1) (x : ℝ) :
    |scalarDrift α x| ≤ 1 + 2 * |x| := by
  have h1 := euler_aux_norm_limitDrift_le hα hα1 (EuclideanSpace.single (0 : Fin 1) x)
  have h2 := PiLp.norm_apply_le (limitDrift α (EuclideanSpace.single (0 : Fin 1) x)) 0
  rw [limitDrift_apply_zero] at h2
  rw [PiLp.norm_single] at h1
  simpa using h2.trans h1

/-! ### The stationary equation -/

private theorem sqrtMatrix_apply_mul_self {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) :
    sqrtMatrix Sig 0 0 * sqrtMatrix Sig 0 0 = Sig 0 0 := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  have h1 : sqrtMatrix Sig * sqrtMatrix Sig = Sig :=
    CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg
  have h2 := congrFun (congrFun h1 0) 0
  rwa [Matrix.mul_apply, Fin.sum_univ_one] at h2

/-- The coordinate of a one-dimensional Brownian motion at the time `h` has the law `N(0, h)`. -/
private theorem IsBrownianMotion.map_apply_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Vec 1} (hB : IsBrownianMotion P ℱ B)
    (h : ℝ≥0) : P.map (fun ω ↦ B h ω 0) = gaussianReal 0 h := by
  have hBm : Measurable fun ω ↦ B h ω - B 0 ω :=
    ((hB.measurable h).mono (ℱ.le h) le_rfl).sub ((hB.measurable 0).mono (ℱ.le 0) le_rfl)
  have h1 : (fun ω ↦ B h ω 0) =ᵐ[P] fun ω ↦ (B h ω - B 0 ω) 0 := by
    filter_upwards [hB.ae_zero] with ω hω
    simp [hω]
  have hS : ((h : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul h.2
  have h2 := (measurePreserving_eval_multivariateGaussian (μ := (0 : Vec 1)) hS (i := 0)).map_eq
  have h3 := hB.map_sub 0 h zero_le
  rw [NNReal.coe_zero, sub_zero] at h3
  have h4 := Measure.map_map (μ := P) (g := fun x : Vec 1 ↦ x 0) (by fun_prop) hBm
  rw [Measure.map_congr h1]
  refine h4.symm.trans ?_
  rw [h3, h2]
  simp

/-- The coordinate of a solution in dimension one satisfies
`x_h = x_0 + ∫_0^h F(x_u) du + σ b_h`. -/
private theorem apply_zero_eq_of_eq (hα : 0 < α) {x b : ℝ≥0 → Vec 1} (hx : Continuous x)
    {σ : Matrix (Fin 1) (Fin 1) ℝ} {h : ℝ≥0}
    (heq : x h = x 0 + (∫ u in (0 : ℝ)..h, limitDrift α (x u.toNNReal)) + mulVec σ (b h)) :
    x h 0 = x 0 0 + (∫ u in (0 : ℝ)..h, scalarDrift α (x u.toNNReal 0)) + σ 0 0 * b h 0 := by
  have hc : Continuous fun u : ℝ ↦ limitDrift α (x u.toNNReal) :=
    (euler_aux_continuous_limitDrift hα).comp (hx.comp continuous_real_toNNReal)
  have h1 : ∫ u in (0 : ℝ)..h, scalarDrift α (x u.toNNReal 0) =
      (∫ u in (0 : ℝ)..h, limitDrift α (x u.toNNReal)) 0 := by
    simp only [← limitDrift_apply_zero]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) 0 h)
  have h2 := congrArg (fun y : Vec 1 ↦ y 0) heq
  simp only [PiLp.add_apply, mulVec_apply, Fin.sum_univ_one] at h2
  rw [h2, h1]

/-- If `π` has a finite second moment, then `∫ F² dρ < ∞` for the law `ρ` of the coordinate. -/
private theorem integrable_scalarDrift_sq (hα : 0 < α) (hα1 : α < 1) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) π) :
    Integrable (fun x ↦ scalarDrift α x ^ 2) (π.map fun x ↦ x 0) := by
  have he : Measurable fun x : Vec 1 ↦ x 0 := by fun_prop
  have h3 : Continuous fun x ↦ scalarDrift α x ^ 2 := (continuous_scalarDrift hα).pow 2
  rw [integrable_map_measure h3.aestronglyMeasurable he.aemeasurable]
  refine ((integrable_const (2 : ℝ)).add (h2.const_mul 8)).mono'
    (h3.measurable.comp he).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h4 := abs_scalarDrift_le hα hα1 (x 0)
  rw [← norm_eq_abs_apply_zero] at h4
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h5 : |scalarDrift α (x 0)| ^ 2 ≤ (1 + 2 * ‖x‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (1 - 2 * ‖x‖)]

/-- **The stationary equation in dimension one.** Let `π` be a stationary distribution of the
limiting equation with a finite second moment, and let `ρ` be the law of the coordinate under `π`.
Then `∫ (F ψ + (Sig/2) ψ') dρ = 0` for every continuously differentiable function `ψ` with compact
support. -/
theorem IsStationaryDistribution.integral_scalarDrift_mul_add_eq_zero (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (hπ : IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) π) {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : Continuous ψ') (hc : HasCompactSupport ψ) :
    ∫ x, (scalarDrift α x * ψ x + Sig 0 0 / 2 * ψ' x) ∂(π.map fun x ↦ x 0) = 0 := by
  obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, h, hlaw⟩ := hπ
  have hXm (t : ℝ≥0) : Measurable (X t) := (h.measurable t).mono (ℱ.le t) le_rfl
  have hBm (t : ℝ≥0) : Measurable (B t) := (h.brownian.measurable t).mono (ℱ.le t) le_rfl
  have he : Measurable fun x : Vec 1 ↦ x 0 := by fun_prop
  have hs0 : 0 < Sig 0 0 := hSig.diag_pos
  -- a version `ξ` of the coordinate process such that all paths are continuous
  obtain ⟨A, hA, hAm, hAc⟩ := h.ae_continuous.exists_measurable_mem
  set ξ : ℝ → Ω → ℝ := fun u ↦ A.indicator fun ω ↦ X u.toNNReal ω 0 with hξ
  have hξA (u : ℝ) {ω : Ω} (hω : ω ∈ A) : ξ u ω = X u.toNNReal ω 0 :=
    Set.indicator_of_mem hω _
  have hξc (ω : Ω) : Continuous fun u ↦ ξ u ω := by
    by_cases hω : ω ∈ A
    · simp only [hξA _ hω]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        ((hAc ω hω).comp continuous_real_toNNReal)
    · simp only [hξ, Set.indicator_of_notMem hω]
      exact continuous_const
  have hξm (u : ℝ) : Measurable (ξ u) := (he.comp (hXm _)).indicator hAm
  have hξX (u : ℝ) : ξ u =ᵐ[P] fun ω ↦ X u.toNNReal ω 0 := by
    filter_upwards [hA] with ω hω using hξA u hω
  have hξl (u : ℝ) : P.map (ξ u) = π.map fun x ↦ x 0 := by
    rw [Measure.map_congr (hξX u), ← hlaw u.toNNReal, Measure.map_map he (hXm _)]
    rfl
  -- the noise `σ B_t` has the law `N(0, t Sig)` and is independent of `ξ_0`
  have hN (t : ℝ≥0) : P.map (fun ω ↦ sqrtMatrix Sig 0 0 * B t ω 0) =
      gaussianReal 0 (t * (Sig 0 0).toNNReal) := by
    have h3 := Measure.map_map (μ := P) (measurable_const_mul (sqrtMatrix Sig 0 0))
      (he.comp (hBm t))
    refine h3.symm.trans ?_
    have h4 : P.map ((fun x : Vec 1 ↦ x 0) ∘ B t) = gaussianReal 0 t :=
      h.brownian.map_apply_zero t
    rw [h4, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [← sqrtMatrix_apply_mul_self hSig, sq, mul_comm, mul_self_nonneg]
  have hind (t : ℝ≥0) : IndepFun (ξ 0) (fun ω ↦ sqrtMatrix Sig 0 0 * B t ω 0) P := by
    have h3 : IndepFun (X 0) (fun ω ↦ B t ω - B 0 ω) P :=
      IndepFun.symm (indep_of_indep_of_le_right (h.brownian.indep_sub 0 t zero_le)
        (h.measurable 0).comap_le)
    refine (h3.comp he (he.const_mul (sqrtMatrix Sig 0 0))).congr ?_ ?_
    · have h5 := (hξX 0).symm
      rw [Real.toNNReal_zero] at h5
      exact h5
    · filter_upwards [h.brownian.ae_zero] with ω hω
      simp [hω]
  have h3 := integral_drift_mul_add_eq_zero (P := P) (continuous_scalarDrift hα)
    (integrable_scalarDrift_sq hα hα1 h2) hξc hξm hξl
    (fun t ↦ (he.comp (hBm t)).const_mul (sqrtMatrix Sig 0 0)) hN hind (fun t ↦ by
      filter_upwards [hA, h.ae_eq] with ω hω heq
      have h4 := apply_zero_eq_of_eq hα (b := fun t ↦ B t ω) (hAc ω hω) (heq t)
      simp only [hξA _ hω, Real.toNNReal_coe, Real.toNNReal_zero]
      exact h4) hψ hψ' hc
  rwa [Real.coe_toNNReal _ hs0.le] at h3

/-! ### The density -/

/-- The function `q(x) = exp(-s⁻¹ (x²/2 - 2/(α+1) |x|^(α+1)))`. The stationary density is a multiple
of this function. -/
noncomputable def stationaryWeight (s α x : ℝ) : ℝ :=
  Real.exp (-(s⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1))))

theorem stationaryWeight_pos (s α x : ℝ) : 0 < stationaryWeight s α x := Real.exp_pos _

/-- The function `q` satisfies the differential equation `(s/2) q' = F q`. -/
theorem hasDerivAt_stationaryWeight (hα : 0 < α) (s x : ℝ) :
    HasDerivAt (stationaryWeight s α) (2 / s * scalarDrift α x * stationaryWeight s α x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1))
      (x - 2 * |x| ^ (α - 1) * x) x := by
    have h2 := (((hasDerivAt_pow 2 x).div_const 2).sub
      ((hasDerivAt_abs_rpow x (p := α + 1) (by linarith)).const_mul (2 / (α + 1))))
    refine h2.congr_deriv ?_
    have h3 : α + 1 ≠ 0 := by linarith
    rw [show α + 1 - 2 = α - 1 by ring, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ h3]
    simp
  have h4 : HasDerivAt (fun y : ℝ ↦ -(s⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1))))
      (-(s⁻¹ * (x - 2 * |x| ^ (α - 1) * x))) x := (h1.const_mul s⁻¹).neg
  refine h4.exp.congr_deriv ?_
  rw [stationaryWeight, scalarDrift]
  ring

/-- If `0 < α < 1`, then `2/(α+1) |x|^(α+1) ≤ x²/4 + C` for all `x` with a constant `C`. -/
private theorem exists_rpow_le (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ x : ℝ, 2 / (α + 1) * |x| ^ (α + 1) ≤ x ^ 2 / 4 + C := by
  have h1 := tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((h1.eventually (ge_mem_nhds (show 0 < (α + 1) / 8 by positivity))).and (eventually_gt_atTop 0))
  have hR0 : 0 < R := (hR R le_rfl).2
  refine ⟨2 / (α + 1) * R ^ (α + 1), fun x ↦ ?_⟩
  have h2 : 0 ≤ 2 / (α + 1) * R ^ (α + 1) := by positivity
  rcases le_total |x| R with hx | hx
  · have h3 : 2 / (α + 1) * |x| ^ (α + 1) ≤ 2 / (α + 1) * R ^ (α + 1) := by gcongr
    nlinarith [sq_nonneg x]
  · have hx0 : 0 < |x| := hR0.trans_le hx
    have h3 : |x| ^ (α + 1) = |x| ^ (-(1 - α)) * x ^ 2 := by
      rw [← sq_abs, ← Real.rpow_natCast |x| 2, ← Real.rpow_add hx0]
      congr 1
      push_cast
      ring
    have h4 : 2 / (α + 1) * |x| ^ (α + 1) ≤ 2 / (α + 1) * ((α + 1) / 8 * x ^ 2) := by
      rw [h3]
      gcongr
      exact (hR _ hx).1
    have h5 : 2 / (α + 1) * ((α + 1) / 8 * x ^ 2) = x ^ 2 / 4 := by
      field_simp
      ring
    linarith

/-- The function `q` is integrable, because `α + 1 < 2`. -/
theorem integrable_stationaryWeight (hs : 0 < s) (hα : 0 < α) (hα1 : α < 1) :
    Integrable (stationaryWeight s α) := by
  obtain ⟨C, hC⟩ := exists_rpow_le hα hα1
  have h1 : Continuous (stationaryWeight s α) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_stationaryWeight hα s x).continuousAt
  refine ((integrable_exp_neg_mul_sq (show 0 < s⁻¹ / 4 by positivity)).const_mul
    (Real.exp (s⁻¹ * C))).mono' h1.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (stationaryWeight_pos s α x).le, stationaryWeight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.2 hs.le)
  linarith

/-! ### Uniqueness of the solution of the stationary equation -/

section Uniqueness

variable {ρ : Measure ℝ} {F q : ℝ → ℝ}

/-- Let `q > 0` solve `(s/2) q' = F q`. If `g` is a continuous function with compact support and
`∫ g q dx = 0`, then the equation `(s/2) ψ' + F ψ = g` has a continuously differentiable solution
`ψ` with compact support, namely `ψ(x) = 2 / (s q(x)) ∫_{-∞}^x g q`. -/
private theorem exists_solution_of_integral_mul_eq_zero (hs : 0 < s) (hF : Continuous F)
    (hq0 : ∀ x, 0 < q x) (hq : ∀ x, HasDerivAt q (2 / s * F x * q x) x) {g : ℝ → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (h0 : ∫ x, g x * q x = 0) :
    ∃ ψ ψ' : ℝ → ℝ, (∀ x, HasDerivAt ψ (ψ' x) x) ∧ Continuous ψ' ∧ HasCompactSupport ψ ∧
      ∀ x, F x * ψ x + s / 2 * ψ' x = g x := by
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun x ↦ (hq x).continuousAt
  have hgq : Continuous fun x ↦ g x * q x := hg.mul hqc
  obtain ⟨R, hR, hgR⟩ := hgc.exists_pos_le_norm
  set G : ℝ → ℝ := fun x ↦ ∫ v in (-R)..x, g v * q v with hG
  have hGd (x : ℝ) : HasDerivAt G (g x * q x) x :=
    (hgq.integral_hasStrictDerivAt (-R) x).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hGd x).continuousAt
  have hψc : Continuous fun x ↦ 2 / s * (G x / q x) :=
    (hGc.div hqc fun x ↦ (hq0 x).ne').const_mul _
  refine ⟨fun x ↦ 2 / s * (G x / q x), fun x ↦ 2 / s * (g x - F x * (2 / s * (G x / q x))),
    fun x ↦ ?_, (hg.sub (hF.mul hψc)).const_mul _, ?_, fun x ↦ ?_⟩
  · refine (((hGd x).div (hq x) (hq0 x).ne').const_mul (2 / s)).congr_deriv ?_
    have := (hq0 x).ne'
    field_simp
  · refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ ?_
    have hGx : G x = 0 := by
      rcases le_total (-R) x with h1 | h1
      · have h2 : R < x := lt_of_not_ge fun h ↦ hx ⟨h1, h⟩
        rw [← h0]
        refine intervalIntegral.integral_eq_integral_of_support_subset fun v hv ↦ ?_
        have h3 : ‖v‖ < R := lt_of_not_ge fun h ↦ hv (by simp [hgR v h])
        have h4 := abs_lt.1 h3
        exact ⟨h4.1, (h4.2.trans h2).le⟩
      · refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun v hv ↦ ?_).trans (by simp)
        rw [Set.uIcc_of_ge h1] at hv
        have h3 : R ≤ ‖v‖ := by
          rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hv.2])]
          linarith [hv.2]
        simp [hgR v h3]
    simp [hGx]
  · field_simp
    ring

/-- Let `q > 0` be an integrable solution of `(s/2) q' = F q`, and let `ρ` be a probability measure
such that `∫ (F ψ + (s/2) ψ') dρ = 0` for every continuously differentiable function `ψ` with
compact support. Then `ρ` has the density `q / ∫ q` with respect to the Lebesgue measure. -/
theorem eq_withDensity_of_integral_drift_eq_zero [IsProbabilityMeasure ρ] (hs : 0 < s)
    (hF : Continuous F) (hq0 : ∀ x, 0 < q x) (hq : ∀ x, HasDerivAt q (2 / s * F x * q x) x)
    (hqi : Integrable q) (hρ : ∀ ψ ψ' : ℝ → ℝ, (∀ x, HasDerivAt ψ (ψ' x) x) → Continuous ψ' →
      HasCompactSupport ψ → ∫ x, (F x * ψ x + s / 2 * ψ' x) ∂ρ = 0) :
    ρ = volume.withDensity fun x ↦ ENNReal.ofReal ((∫ y, q y)⁻¹ * q x) := by
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun x ↦ (hq x).continuousAt
  -- the integral of `g` with respect to `ρ` vanishes if `∫ g q dx = 0`
  have h1 {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
      (h0 : ∫ x, g x * q x = 0) : ∫ x, g x ∂ρ = 0 := by
    obtain ⟨ψ, ψ', h2, h3, h4, h5⟩ :=
      exists_solution_of_integral_mul_eq_zero hs hF hq0 hq hg hgc h0
    simpa only [h5] using hρ ψ ψ' h2 h3 h4
  -- a fixed nonnegative function `χ` with compact support and `∫ χ q dx > 0`
  set χ : ℝ → ℝ := fun x ↦ max 0 (1 - |x|) with hχ
  have hχc : Continuous χ := by fun_prop
  have hχs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx ↦ ?_
    have h2 : 1 < |x| := lt_of_not_ge fun h ↦ hx (abs_le.1 h)
    exact max_eq_left (by linarith)
  have hint {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable fun x ↦ g x * q x := (hg.mul hqc).integrable_of_hasCompactSupport hgc.mul_right
  have hintρ {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) : Integrable g ρ :=
    hg.integrable_of_hasCompactSupport hgc
  set I : ℝ := ∫ x, χ x * q x with hI
  have hI0 : 0 < I := (hχc.mul hqc).integral_pos_of_hasCompactSupport_nonneg_nonzero hχs.mul_right
    (fun x ↦ mul_nonneg (le_max_left _ _) (hq0 x).le) (x := 0) (by simp [hχ, (hq0 0).ne'])
  set c : ℝ := (∫ x, χ x ∂ρ) / I with hc
  have hc0 : 0 ≤ c := div_nonneg (integral_nonneg fun _ ↦ le_max_left _ _) hI0.le
  have h2 {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      ∫ x, g x ∂ρ = c * ∫ x, g x * q x := by
    set a : ℝ := (∫ x, g x * q x) / I with ha
    have h3 := h1 (g := fun x ↦ g x - a * χ x) (hg.sub (hχc.const_mul a))
      (hgc.sub (hχs.mul_left (f := fun _ ↦ a))) (by
        have h4 (x : ℝ) : (g x - a * χ x) * q x = g x * q x - a * (χ x * q x) := by ring
        simp_rw [h4]
        rw [integral_sub (hint hg hgc) ((hint hχc hχs).const_mul a), integral_const_mul, ← hI, ha,
          div_mul_cancel₀ _ hI0.ne', sub_self])
    rw [integral_sub (hintρ hg hgc) ((hintρ hχc hχs).const_mul a), integral_const_mul,
      sub_eq_zero] at h3
    rw [h3, ha, hc]
    ring
  -- hence `ρ` has the density `c q`
  have hfin : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (c * q x)) :=
    isFiniteMeasure_withDensity_ofReal (hqi.const_mul c).2
  have h3 : ρ = volume.withDensity fun x ↦ ENNReal.ofReal (c * q x) := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have h4 : ∫ x, g x ∂ρ = c * ∫ x, g x * q x := h2 (map_continuous g) g.hasCompactSupport
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), h4,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (mul_nonneg hc0 (hq0 x).le), smul_eq_mul]
    ring
  -- the constant `c` is determined by the total mass
  have h4 : c * ∫ y, q y = 1 := by
    have h5 := measure_univ (μ := ρ)
    rw [h3, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hqi.const_mul c)
        (ae_of_all _ fun x ↦ mul_nonneg hc0 (hq0 x).le), integral_const_mul] at h5
    exact ENNReal.ofReal_eq_one.1 h5
  rwa [eq_inv_of_mul_eq_one_left h4] at h3

end Uniqueness

/-! ### The main result -/

/-- **The stationary density in dimension one.** Let `π` be a stationary distribution of the
equation `dX_t = (-X_t/2 + |X_t|^(α-1) X_t) dt + Sig^(1/2) dB_t` in dimension one with a finite
second moment. Then the function `q(x) = exp(-(x²/2 - 2/(α+1) |x|^(α+1)) / Sig)` is integrable, and
the coordinate has the density `q / ∫ q` under `π`. -/
theorem IsStationaryDistribution.map_eq_withDensity {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (hπ : IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) π) :
    Integrable (fun y : ℝ ↦
      Real.exp (-((Sig 0 0)⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1))))) ∧
    π.map (fun x ↦ x 0) = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((∫ y : ℝ, Real.exp (-((Sig 0 0)⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1)))))⁻¹ *
        Real.exp (-((Sig 0 0)⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1))))) := by
  have hs : 0 < Sig 0 0 := hSig.diag_pos
  have hq : Integrable (stationaryWeight (Sig 0 0) α) := integrable_stationaryWeight hs hα hα1
  have hρ : IsProbabilityMeasure (π.map fun x : Vec 1 ↦ x 0) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact ⟨hq, eq_withDensity_of_integral_drift_eq_zero hs (continuous_scalarDrift hα)
    (stationaryWeight_pos (Sig 0 0) α) (hasDerivAt_stationaryWeight hα (Sig 0 0)) hq
    fun _ _ hψ hψ' hc ↦ hπ.integral_scalarDrift_mul_add_eq_zero hα hα1 hSig h2 hψ hψ' hc⟩

end RWSD
