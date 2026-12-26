module

public import RWSD.SDE.Transition
public import Mathlib.Probability.Independence.Integration

/-! # Weak solutions with an arbitrary initial law

If the equation `dX_t = b(X_t) dt + σ dB_t` has a weak solution for every initial law with a finite
second moment, then it has a weak solution for every initial law. The proof is a change of measure
with a density that is a function of the initial value.

Let `ν` be a probability measure on `ℝ^d`, let `w(x) = (1 + ‖x‖²)⁻¹` and `a = ∫ w dν`. The
probability measure `ν' = (w / a) ν` has a finite second moment. If `(X, B)` is a weak solution
under `P'` with the initial law `ν'`, then `ρ = a (1 + ‖X_0‖²)` is a probability density with
respect to `P'`. It is measurable with respect to `ℱ_0`, and therefore `(X, B)` is also a weak
solution under `ρ P'`; its initial law is `ν`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RWSD

variable {Ω : Type*} {d : ℕ}

/-! ### Change of measure -/

/-- If the `σ`-algebras `m₁` and `m₂` are independent under `P` and the density `ρ` is measurable
with respect to `m₂`, then `(ρP)(A ∩ C) = P(A) (ρP)(C)` for `A ∈ m₁` and `C ∈ m₂`. -/
theorem withDensity_inter_eq_mul_of_indep {m₁ m₂ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h : Indep m₁ m₂ P) {ρ : Ω → ℝ≥0∞} (hρ : Measurable[m₂] ρ)
    {A C : Set Ω} (hA : MeasurableSet[m₁] A) (hC : MeasurableSet[m₂] C) :
    P.withDensity ρ (A ∩ C) = P A * P.withDensity ρ C := by
  have hA' := h₁ _ hA
  have hC' := h₂ _ hC
  calc P.withDensity ρ (A ∩ C) = ∫⁻ ω, (A ∩ C).indicator (fun ω ↦ 1 * ρ ω) ω ∂P := by
        rw [lintegral_indicator (hA'.inter hC'), withDensity_apply _ (hA'.inter hC')]
        simp_rw [one_mul]
    _ = ∫⁻ ω, A.indicator (fun _ ↦ 1) ω * C.indicator ρ ω ∂P :=
        lintegral_congr fun ω ↦ Set.inter_indicator_mul _ _ ω
    _ = (∫⁻ ω, A.indicator (fun _ ↦ 1) ω ∂P) * ∫⁻ ω, C.indicator ρ ω ∂P :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h₁ h₂ h
          (measurable_const.indicator hA) (hρ.indicator hC)
    _ = P A * P.withDensity ρ C := by
        rw [lintegral_indicator_const hA', one_mul, lintegral_indicator hC',
          withDensity_apply _ hC']

/-- The image of the measure `(g ∘ f) P` under `f` has the density `g` with respect to the image of
`P`. -/
theorem map_withDensity_comp {E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
    {P : Measure Ω} {f : Ω → E} (hf : Measurable f) {g : E → ℝ≥0∞} (hg : Measurable g) :
    (P.withDensity fun ω ↦ g (f ω)).map f = (P.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X B : ℝ≥0 → Ω → Vec d}
  {ρ : Ω → ℝ≥0∞}

/-- A Brownian motion remains a Brownian motion after a change of measure with a density that is
measurable with respect to `ℱ_0`. -/
theorem IsBrownianMotion.withDensity (h : IsBrownianMotion P ℱ B) (hρ : Measurable[ℱ 0] ρ)
    (hρ1 : ∫⁻ ω, ρ ω ∂P = 1) : IsBrownianMotion (P.withDensity ρ) ℱ B := by
  have hB : ∀ t, Measurable (B t) := fun t ↦ (h.measurable t).mono (ℱ.le t) le_rfl
  have hBs : ∀ s t, Measurable fun ω ↦ B t ω - B s ω := fun s t ↦ (hB t).sub (hB s)
  have huniv : P.withDensity ρ Set.univ = 1 := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, hρ1]
  have key : ∀ s t, s ≤ t → ∀ A C, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ B t ω - B s ω) inferInstance] A → MeasurableSet[ℱ s] C →
      P.withDensity ρ (A ∩ C) = P A * P.withDensity ρ C := fun s t hst A C hA hC ↦
    withDensity_inter_eq_mul_of_indep (hBs s t).comap_le (ℱ.le s) (h.indep_sub s t hst)
      (hρ.mono (ℱ.mono zero_le) le_rfl) hA hC
  have key' : ∀ s t, s ≤ t → ∀ A, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ B t ω - B s ω) inferInstance] A → P.withDensity ρ A = P A := fun s t hst A hA ↦ by
    simpa [huniv] using key s t hst A Set.univ hA .univ
  exact
    { measurable := h.measurable
      ae_continuous := (withDensity_absolutelyContinuous P ρ).ae_le h.ae_continuous
      ae_zero := (withDensity_absolutelyContinuous P ρ).ae_le h.ae_zero
      map_sub := fun s t hst ↦ by
        rw [← h.map_sub s t hst]
        ext S hS
        rw [Measure.map_apply (hBs s t) hS, Measure.map_apply (hBs s t) hS]
        exact key' s t hst _ ⟨S, hS, rfl⟩
      indep_sub := fun s t hst ↦ (Indep_iff _ _ _).2 fun A C hA hC ↦ by
        rw [key s t hst A C hA hC, key' s t hst A hA] }

/-- A weak solution remains a weak solution after a change of measure with a density that is
measurable with respect to `ℱ_0`. -/
theorem IsWeakSolution.withDensity {b : Vec d → Vec d} {σ : Matrix (Fin d) (Fin d) ℝ}
    (h : IsWeakSolution P ℱ b σ X B) (hρ : Measurable[ℱ 0] ρ) (hρ1 : ∫⁻ ω, ρ ω ∂P = 1) :
    IsWeakSolution (P.withDensity ρ) ℱ b σ X B where
  brownian := h.brownian.withDensity hρ hρ1
  measurable := h.measurable
  ae_continuous := (withDensity_absolutelyContinuous P ρ).ae_le h.ae_continuous
  ae_eq := (withDensity_absolutelyContinuous P ρ).ae_le h.ae_eq

/-- If there is a weak solution with the initial law `ν`, then there is also a weak solution with
the initial law `g ν` for every probability density `g` with respect to `ν`. -/
theorem HasWeakSolution.withDensity {b : Vec d → Vec d} {σ : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (Vec d)} (h : HasWeakSolution b σ ν) {g : Vec d → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∫⁻ x, g x ∂ν = 1) : HasWeakSolution b σ (ν.withDensity g) := by
  obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, hXB, h0⟩ := h
  have hX : Measurable (X 0) := (hXB.measurable 0).mono (ℱ.le 0) le_rfl
  have h1 : ∫⁻ ω, g (X 0 ω) ∂P = 1 := by rw [← hg1, ← h0, lintegral_map hg hX]
  refine ⟨Ω, mΩ, P.withDensity fun ω ↦ g (X 0 ω), ℱ, X, B, ⟨?_⟩,
    hXB.withDensity (hg.comp (hXB.measurable 0)) h1, ?_⟩
  · rw [withDensity_apply _ .univ, Measure.restrict_univ, h1]
  · rw [map_withDensity_comp hX hg, h0]

/-! ### Reduction to initial laws with a finite second moment -/

/-- Every probability measure `ν` on `ℝ^d` has a density with respect to a probability measure that
has a finite second moment. -/
theorem exists_integrable_sq_withDensity_eq (ν : Measure (Vec d)) [IsProbabilityMeasure ν] :
    ∃ (ν' : Measure (Vec d)) (g : Vec d → ℝ≥0∞), IsProbabilityMeasure ν' ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) ν' ∧ Measurable g ∧ ν'.withDensity g = ν := by
  set r : Vec d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + ‖x‖ ^ 2) with hr
  have hrm : Measurable r := by fun_prop
  have hr1 : ∀ x, 1 ≤ r x := fun x ↦ by
    rw [hr, ENNReal.one_le_ofReal]
    exact le_add_of_nonneg_right (by positivity)
  have hr0 : ∀ x, r x ≠ 0 := fun x ↦ (zero_lt_one.trans_le (hr1 x)).ne'
  have hrt : ∀ x, r x ≠ ∞ := fun x ↦ ENNReal.ofReal_ne_top
  set a : ℝ≥0∞ := ∫⁻ x, (r x)⁻¹ ∂ν with ha
  have ha1 : a ≤ 1 := by
    calc a ≤ ∫⁻ _, 1 ∂ν := lintegral_mono fun x ↦ ENNReal.inv_le_one.2 (hr1 x)
      _ = 1 := by simp
  have hat : a ≠ ∞ := (ha1.trans_lt ENNReal.one_lt_top).ne
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [ha, lintegral_eq_zero_iff hrm.fun_inv] at h
    obtain ⟨x, hx⟩ := h.exists
    exact ENNReal.inv_ne_zero.2 (hrt x) hx
  have hf : Measurable fun x ↦ a⁻¹ * (r x)⁻¹ := hrm.fun_inv.const_mul _
  refine ⟨ν.withDensity fun x ↦ a⁻¹ * (r x)⁻¹, fun x ↦ a * r x, ⟨?_⟩, ?_, hrm.const_mul _, ?_⟩
  · rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_const_mul _ hrm.fun_inv, ← ha,
      ENNReal.inv_mul_cancel ha0 hat]
  · rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x ↦ by positivity),
      lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
    have h1 : ∀ x : Vec d, a⁻¹ * (r x)⁻¹ * ENNReal.ofReal (‖x‖ ^ 2) ≤ a⁻¹ := fun x ↦ by
      have h2 : ENNReal.ofReal (‖x‖ ^ 2) ≤ r x :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
      calc a⁻¹ * (r x)⁻¹ * ENNReal.ofReal (‖x‖ ^ 2) ≤ a⁻¹ * (r x)⁻¹ * r x := by gcongr
        _ = a⁻¹ := by rw [mul_assoc, ENNReal.inv_mul_cancel (hr0 x) (hrt x), mul_one]
    refine ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 ha0) ((lintegral_mono h1).trans_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  · rw [← withDensity_mul _ hf (hrm.const_mul _)]
    convert withDensity_one using 2
    funext x
    calc a⁻¹ * (r x)⁻¹ * (a * r x) = (a⁻¹ * a) * ((r x)⁻¹ * r x) := by ring
      _ = 1 := by
        rw [ENNReal.inv_mul_cancel ha0 hat, ENNReal.inv_mul_cancel (hr0 x) (hrt x), mul_one]

/-- If the equation `dX_t = b(X_t) dt + σ dB_t` has a weak solution for every initial law with a
finite second moment, then it has a weak solution for every initial law. -/
theorem HasWeakSolution.of_integrable_sq {b : Vec d → Vec d} {σ : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν → Integrable (fun x ↦ ‖x‖ ^ 2) ν →
      HasWeakSolution b σ ν)
    (ν : Measure (Vec d)) [IsProbabilityMeasure ν] : HasWeakSolution b σ ν := by
  obtain ⟨ν', g, hν', h2, hg, hgν⟩ := exists_integrable_sq_withDensity_eq ν
  rw [← hgν]
  refine (h ν' hν' h2).withDensity hg ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, hgν, measure_univ]

end RWSD
