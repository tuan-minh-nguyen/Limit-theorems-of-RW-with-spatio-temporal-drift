module

public import RWSD.Nonlinear.Critical.PathSpace
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Process.Filtration

/-! # The canonical process on the path space

On the space `C(ℝ≥0, ℝ^d)` we consider the canonical process `Y_t(w) = w(t)` and its filtration
`pathFiltration d`. This file contains two general facts that are used to pass to the limit in the
martingale problem.

* `condExp_eq_zero_of_forall_finset`: if `𝔼[φ(Y_{s_1}, …, Y_{s_k}) N] = 0` for all bounded
  continuous functions `φ` and all times `s_i ≤ s`, then the conditional expectation of `N` given
  `Y_u`, `u ≤ s`, vanishes.
* `tendsto_integral_of_lintegral_sq_le`: if the probability measures `μ_k` converge weakly to `Q`,
  and if `Λ` is a continuous function whose second moments with respect to `μ_k` are bounded, then
  `∫ Λ dμ_k → ∫ Λ dQ`. -/

@[expose] public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### The filtration -/

theorem stronglyMeasurable_eval (t : ℝ≥0) :
    StronglyMeasurable fun w : C(ℝ≥0, Vec d) ↦ w t :=
  (continuous_eval_const t).stronglyMeasurable

/-- The filtration `σ(Y_u, u ≤ s)` of the canonical process `Y_t(w) = w(t)` on the path space. -/
noncomputable def pathFiltration (d : ℕ) :
    Filtration ℝ≥0 (instMeasurableSpacePath : MeasurableSpace C(ℝ≥0, Vec d)) :=
  Filtration.natural (fun (t : ℝ≥0) (w : C(ℝ≥0, Vec d)) ↦ w t) stronglyMeasurable_eval

theorem pathFiltration_eq_comap (s : ℝ≥0) : pathFiltration d s =
    MeasurableSpace.comap (fun (w : C(ℝ≥0, Vec d)) (u : Set.Iic s) ↦ w u) inferInstance :=
  Filtration.natural_eq_comap _ _ _

theorem measurable_eval_pathFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pathFiltration d t] fun w : C(ℝ≥0, Vec d) ↦ w s := by
  rw [pathFiltration_eq_comap]
  have h1 : Measurable fun x : Set.Iic t → Vec d ↦ x ⟨s, hst⟩ := measurable_pi_apply _
  exact h1.comp (comap_measurable _)

/-- For a continuous function `g` the random variable `∫_0^t g(Y_u) du` is determined by the path up
to the time `t`. -/
theorem stronglyMeasurable_integral_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec d → E} (hg : Continuous g) (t : ℝ≥0) :
    StronglyMeasurable[pathFiltration d t]
      fun w : C(ℝ≥0, Vec d) ↦ ∫ u in (0 : ℝ)..t, g (w u.toNNReal) := by
  let := pathFiltration d t
  have h1 : (fun w : C(ℝ≥0, Vec d) ↦ ∫ u in (0 : ℝ)..t, g (w u.toNNReal)) =
      fun w ↦ ∫ u, g (w (min u.toNNReal t)) ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    funext w
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  rw [h1]
  have h2 : StronglyMeasurable (Function.uncurry
      fun (u : ℝ) (w : C(ℝ≥0, Vec d)) ↦ g (w (min u.toNNReal t))) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun w ↦ ?_) fun u ↦ ?_
    · exact hg.comp (w.continuous.comp (continuous_real_toNNReal.min continuous_const))
    · exact hg.comp_stronglyMeasurable
        (measurable_eval_pathFiltration (min_le_right _ _)).stronglyMeasurable
  exact StronglyMeasurable.integral_prod_left h2

/-! ### Conditional expectations given the past -/

/-- Two finite measures `ν₁`, `ν₂` on a product space agree if the integrals of bounded continuous
functions of finitely many coordinates agree. -/
private theorem ext_of_forall_finset {ι : Type*} {ν₁ ν₂ : Measure (ι → Vec d)} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (h : ∀ (J : Finset ι) (φ : (J → Vec d) →ᵇ ℝ),
      ∫ x, φ (J.restrict x) ∂ν₁ = ∫ x, φ (J.restrict x) ∂ν₂) : ν₁ = ν₂ := by
  have hm : ∀ J : Finset ι, Measurable (J.restrict : (ι → Vec d) → (J → Vec d)) := fun J ↦
    J.measurable_restrict
  have hν : IsProjectiveLimit ν₁ fun J : Finset ι ↦ ν₂.map J.restrict := by
    intro J
    have h1 : IsFiniteMeasure (ν₁.map J.restrict) := Measure.isFiniteMeasure_map _ _
    have h2 : IsFiniteMeasure (ν₂.map J.restrict) := Measure.isFiniteMeasure_map _ _
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    rw [integral_map (hm J).aemeasurable φ.continuous.aestronglyMeasurable,
      integral_map (hm J).aemeasurable φ.continuous.aestronglyMeasurable]
    exact h J φ
  exact hν.unique fun J ↦ rfl

/-- If `𝔼[φ(Y_{s_1}, …, Y_{s_k}) N] = 0` for all bounded continuous functions `φ` and all times
`s_i ≤ s`, then `𝔼[N; A] = 0` for all events `A ∈ σ(Y_u, u ≤ s)`. -/
theorem setIntegral_eq_zero_of_forall_finset {Q : Measure C(ℝ≥0, Vec d)}
    {N : C(ℝ≥0, Vec d) → ℝ} (hN : Integrable N Q) {s : ℝ≥0}
    (h : ∀ (J : Finset (Set.Iic s)) (φ : (J → Vec d) →ᵇ ℝ),
      ∫ w, φ (fun u ↦ w u) * N w ∂Q = 0)
    {A : Set C(ℝ≥0, Vec d)} (hA : MeasurableSet[pathFiltration d s] A) : ∫ w in A, N w ∂Q = 0 := by
  set r : C(ℝ≥0, Vec d) → (Set.Iic s → Vec d) := fun w u ↦ w u with hr
  have hrm : Measurable r := measurable_pi_lambda _ fun u ↦ (stronglyMeasurable_eval _).measurable
  -- the positive and the negative part of `N` as densities
  have hNm : AEMeasurable N Q := hN.aestronglyMeasurable.aemeasurable
  have hfin : ∀ {M : C(ℝ≥0, Vec d) → ℝ}, Integrable M Q →
      IsFiniteMeasure ((Q.withDensity fun w ↦ ENNReal.ofReal (M w)).map r) := fun hM ↦ by
    have := isFiniteMeasure_withDensity_ofReal hM.2
    exact Measure.isFiniteMeasure_map _ _
  have h1 := hfin hN
  have h2 := hfin hN.neg
  have hcomp : ∀ {M : C(ℝ≥0, Vec d) → ℝ}, AEMeasurable M Q →
      ∀ g : (Set.Iic s → Vec d) → ℝ, Measurable g →
      ∫ x, g x ∂((Q.withDensity fun w ↦ ENNReal.ofReal (M w)).map r) =
        ∫ w, max (M w) 0 * g (r w) ∂Q := by
    intro M hM g hg
    rw [integral_map hrm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hM.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  have hsplit : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
    rw [← posPart_def, ← negPart_def, posPart_sub_negPart]
  have hpos : Integrable (fun w ↦ max (N w) 0) Q := hN.pos_part
  have hneg : Integrable (fun w ↦ max (-N w) 0) Q := hN.neg_part
  have hν : (Q.withDensity fun w ↦ ENNReal.ofReal (N w)).map r =
      (Q.withDensity fun w ↦ ENNReal.ofReal ((-N) w)).map r := by
    refine ext_of_forall_finset fun J φ ↦ ?_
    have hφ : Measurable fun x : Set.Iic s → Vec d ↦ φ (J.restrict x) :=
      φ.continuous.measurable.comp J.measurable_restrict
    rw [hcomp hNm _ hφ, hcomp hNm.neg _ hφ, ← sub_eq_zero]
    have hb : ∀ w : C(ℝ≥0, Vec d), ‖φ (J.restrict (r w))‖ ≤ ‖φ‖ := fun w ↦ φ.norm_coe_le_norm _
    have hφm : AEStronglyMeasurable (fun w ↦ φ (J.restrict (r w))) Q :=
      (hφ.comp hrm).aestronglyMeasurable
    have i1 : Integrable (fun w ↦ max (N w) 0 * φ (J.restrict (r w))) Q :=
      hpos.mul_bdd hφm (ae_of_all _ hb)
    have i2 : Integrable (fun w ↦ max ((-N) w) 0 * φ (J.restrict (r w))) Q :=
      hneg.mul_bdd hφm (ae_of_all _ hb)
    rw [← integral_sub i1 i2]
    refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans (h J φ)
    simp only [Pi.neg_apply]
    rw [← sub_mul, hsplit, mul_comm]
    rfl
  -- the event `A` is the preimage of a measurable set
  rw [pathFiltration_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hind : Measurable (B.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hB
  have h3 := hcomp hNm _ hind
  have h4 := hcomp hNm.neg _ hind
  rw [hν, h4] at h3
  have hrB : MeasurableSet (r ⁻¹' B) := hrm hB
  have e1 : ∀ (M : C(ℝ≥0, Vec d) → ℝ) (w), max (M w) 0 * B.indicator (fun _ ↦ (1 : ℝ)) (r w) =
      (r ⁻¹' B).indicator (fun w ↦ max (M w) 0) w := by
    intro M w
    by_cases hw : r w ∈ B
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ r ⁻¹' B from hw), mul_one]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ r ⁻¹' B from hw), mul_zero]
  simp only [e1, integral_indicator hrB] at h3
  simp only [Pi.neg_apply] at h3
  calc ∫ w in r ⁻¹' B, N w ∂Q = ∫ w in r ⁻¹' B, (max (N w) 0 - max (-N w) 0) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        exact (hsplit (N w)).symm
    _ = 0 := by
        rw [integral_sub hpos.integrableOn hneg.integrableOn, ← h3, sub_self]

/-- If `𝔼[φ(Y_{s_1}, …, Y_{s_k}) N] = 0` for all bounded continuous functions `φ` and all times
`s_i ≤ s`, then `𝔼[N | σ(Y_u, u ≤ s)] = 0`. Here `N` is a complex-valued random variable. -/
theorem condExp_eq_zero_of_forall_finset {Q : Measure C(ℝ≥0, Vec d)} [IsProbabilityMeasure Q]
    {N : C(ℝ≥0, Vec d) → ℂ} (hN : Integrable N Q) {s : ℝ≥0}
    (h : ∀ (J : Finset (Set.Iic s)) (φ : (J → Vec d) →ᵇ ℝ),
      ∫ w, φ (fun u ↦ w u) • N w ∂Q = 0) : Q[N | pathFiltration d s] =ᵐ[Q] 0 := by
  have hφi : ∀ (J : Finset (Set.Iic s)) (φ : (J → Vec d) →ᵇ ℝ),
      Integrable (fun w : C(ℝ≥0, Vec d) ↦ φ (fun u ↦ w u) • N w) Q := by
    intro J φ
    have h1 : Continuous fun w : C(ℝ≥0, Vec d) ↦ φ (fun u ↦ w u) :=
      φ.continuous.comp (continuous_pi fun u ↦ continuous_eval_const (F := C(ℝ≥0, Vec d)) _)
    exact hN.bdd_smul ‖φ‖ h1.aestronglyMeasurable (ae_of_all _ fun w ↦ φ.norm_coe_le_norm _)
  have hre : ∀ A, MeasurableSet[pathFiltration d s] A → ∫ w in A, (N w).re ∂Q = 0 := fun A hA ↦ by
    refine setIntegral_eq_zero_of_forall_finset hN.re (fun J φ ↦ ?_) hA
    have h1 := integral_re (hφi J φ)
    rw [h J φ] at h1
    simpa using h1
  have him : ∀ A, MeasurableSet[pathFiltration d s] A → ∫ w in A, (N w).im ∂Q = 0 := fun A hA ↦ by
    refine setIntegral_eq_zero_of_forall_finset hN.im (fun J φ ↦ ?_) hA
    have h1 := integral_im (hφi J φ)
    rw [h J φ] at h1
    simpa using h1
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration d).le s) hN
    (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero).symm
  have h1 := setIntegral_re_add_im (𝕜 := ℂ) (hN.integrableOn (s := A))
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1
  rw [← h1, hre A hA, him A hA]
  simp

/-! ### Weak convergence and unbounded functions -/

/-- The function `Λ`, cut off at the level `R`. -/
private noncomputable def cutoff {E : Type*} (Λ : E → ℂ) (R : ℝ) (x : E) : ℂ :=
  (R / max R ‖Λ x‖) • Λ x

private theorem continuous_cutoff {E : Type*} [TopologicalSpace E] {Λ : E → ℂ} (hΛ : Continuous Λ)
    {R : ℝ} (hR : 0 < R) : Continuous (cutoff Λ R) :=
  (continuous_const.div (continuous_const.max hΛ.norm) fun _ ↦
    (lt_max_of_lt_left hR).ne').smul hΛ

private theorem norm_cutoff_le {E : Type*} (Λ : E → ℂ) {R : ℝ} (hR : 0 < R) (x : E) :
    ‖cutoff Λ R x‖ ≤ R := by
  have h1 : 0 < max R ‖Λ x‖ := lt_max_of_lt_left hR
  rw [cutoff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h1]
  gcongr
  exact le_max_right _ _

private theorem norm_sub_cutoff_le {E : Type*} (Λ : E → ℂ) {R : ℝ} (hR : 0 < R) (x : E) :
    ‖Λ x - cutoff Λ R x‖ ≤ ‖Λ x‖ ^ 2 / R := by
  rcases le_total ‖Λ x‖ R with h1 | h1
  · rw [cutoff, max_eq_left h1, div_self hR.ne', one_smul, sub_self, norm_zero]
    positivity
  · have h2 : 0 < ‖Λ x‖ := hR.trans_le h1
    have h3 : Λ x - cutoff Λ R x = (1 - R / ‖Λ x‖) • Λ x := by
      rw [cutoff, max_eq_right h1, sub_smul, one_smul]
    have h4 : R / ‖Λ x‖ ≤ 1 := (div_le_one h2).2 h1
    have h5 : 0 ≤ R / ‖Λ x‖ := by positivity
    rw [h3, norm_smul, Real.norm_of_nonneg (by linarith), le_div_iff₀ hR]
    calc (1 - R / ‖Λ x‖) * ‖Λ x‖ * R ≤ 1 * ‖Λ x‖ * ‖Λ x‖ := by
          gcongr
          linarith
      _ = ‖Λ x‖ ^ 2 := by ring

/-- A continuous function whose second moment is at most `K` is square integrable. -/
theorem memLp_two_of_lintegral_sq_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} {Λ : E → ℂ} (hΛ : Continuous Λ) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∫⁻ x, ENNReal.ofReal (‖Λ x‖ ^ 2) ∂ν ≤ ENNReal.ofReal K) :
    MemLp Λ 2 ν ∧ ∫ x, ‖Λ x‖ ^ 2 ∂ν ≤ K := by
  have hm : AEStronglyMeasurable (fun x ↦ ‖Λ x‖ ^ 2) ν := (hΛ.norm.pow 2).aestronglyMeasurable
  have h1 : Integrable (fun x ↦ ‖Λ x‖ ^ 2) ν := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
    exact hK.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hΛ.aestronglyMeasurable).2 h1, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hm]
  exact ENNReal.toReal_le_of_le_ofReal hK0 hK

private theorem norm_integral_sub_cutoff_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {Λ : E → ℂ}
    (hΛ : Continuous Λ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ x, ENNReal.ofReal (‖Λ x‖ ^ 2) ∂ν ≤ ENNReal.ofReal K) {R : ℝ} (hR : 0 < R) :
    ‖∫ x, Λ x ∂ν - ∫ x, cutoff Λ R x ∂ν‖ ≤ K / R := by
  obtain ⟨h1, h2⟩ := memLp_two_of_lintegral_sq_le hΛ hK0 hK
  have h3 : Integrable (cutoff Λ R) ν :=
    Integrable.of_bound (continuous_cutoff hΛ hR).aestronglyMeasurable R
      (ae_of_all _ (norm_cutoff_le Λ hR))
  have h4 := h1.integrable_norm_pow two_ne_zero
  rw [← integral_sub (h1.integrable one_le_two) h3]
  calc ‖∫ x, (Λ x - cutoff Λ R x) ∂ν‖ ≤ ∫ x, ‖Λ x‖ ^ 2 / R ∂ν :=
        norm_integral_le_of_norm_le (h4.div_const R) (ae_of_all _ (norm_sub_cutoff_le Λ hR))
    _ = (∫ x, ‖Λ x‖ ^ 2 ∂ν) / R := integral_div _ _
    _ ≤ K / R := by gcongr

/-- If the probability measures `μ_k` converge weakly to `Q`, and if `g ≥ 0` is a continuous
function with `∫ g dμ_k ≤ K` for all `k`, then `∫ g dQ ≤ K`. -/
theorem lintegral_ofReal_le_of_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 Q)) {g : E → ℝ} (hg : Continuous g)
    (hg0 : 0 ≤ g) {K : ℝ≥0∞} (hK : ∀ k, ∫⁻ x, ENNReal.ofReal (g x) ∂(μ k : Measure E) ≤ K) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂(Q : Measure E) ≤ K := by
  have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (Q : Measure E)) (μs := fun k ↦ (μ k : Measure E)) hg hg0
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG
  exact h1.trans (liminf_le_of_frequently_le' (Eventually.of_forall hK).frequently)

/-- Suppose that the probability measures `μ_k` converge weakly to `Q`, and that `Λ` is a continuous
function such that `∫ ‖Λ‖² dμ_k ≤ K` for all `k`. Then `Λ` is square integrable with respect to `Q`,
and `∫ Λ dμ_k → ∫ Λ dQ`. -/
theorem tendsto_integral_of_lintegral_sq_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 Q)) {Λ : E → ℂ} (hΛ : Continuous Λ) {K : ℝ}
    (hK0 : 0 ≤ K)
    (hK : ∀ k, ∫⁻ x, ENNReal.ofReal (‖Λ x‖ ^ 2) ∂(μ k : Measure E) ≤ ENNReal.ofReal K) :
    MemLp Λ 2 (Q : Measure E) ∧ ∫ x, ‖Λ x‖ ^ 2 ∂(Q : Measure E) ≤ K ∧
      Tendsto (fun k ↦ ∫ x, Λ x ∂(μ k : Measure E)) atTop (𝓝 (∫ x, Λ x ∂(Q : Measure E))) := by
  have hQ : ∫⁻ x, ENNReal.ofReal (‖Λ x‖ ^ 2) ∂(Q : Measure E) ≤ ENNReal.ofReal K :=
    lintegral_ofReal_le_of_tendsto hμ (hΛ.norm.pow 2) (fun _ ↦ sq_nonneg _) hK
  obtain ⟨h1, h2⟩ := memLp_two_of_lintegral_sq_le hΛ hK0 hQ
  refine ⟨h1, h2, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R := 3 * K / ε + 1 with hR
  have hR0 : 0 < R := by positivity
  have hKR : K / R < ε / 3 := by
    rw [div_lt_iff₀ hR0, hR]
    have h3 : ε / 3 * (3 * K / ε + 1) = K + ε / 3 := by field_simp
    rw [h3]
    linarith
  have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup (cutoff Λ R) (continuous_cutoff hΛ hR0) R
      (norm_cutoff_le Λ hR0))
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h3
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 h3 (ε / 3) (by positivity)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have h4 := hk₀ k hk
  have h5 := norm_integral_sub_cutoff_le hΛ hK0 (hK k) hR0
  have h6 := norm_integral_sub_cutoff_le hΛ hK0 hQ hR0
  rw [dist_eq_norm] at h4 ⊢
  calc ‖∫ x, Λ x ∂(μ k : Measure E) - ∫ x, Λ x ∂(Q : Measure E)‖
      = ‖(∫ x, Λ x ∂(μ k : Measure E) - ∫ x, cutoff Λ R x ∂(μ k : Measure E)) +
          (∫ x, cutoff Λ R x ∂(μ k : Measure E) - ∫ x, cutoff Λ R x ∂(Q : Measure E)) -
          (∫ x, Λ x ∂(Q : Measure E) - ∫ x, cutoff Λ R x ∂(Q : Measure E))‖ := by
        congr 1
        abel
    _ ≤ K / R + ‖∫ x, cutoff Λ R x ∂(μ k : Measure E) - ∫ x, cutoff Λ R x ∂(Q : Measure E)‖ +
          K / R := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add h5 le_rfl)) h6)
    _ < ε := by linarith

end RWSD
