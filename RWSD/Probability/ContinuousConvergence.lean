module

public import RWSD.Probability.CharFunBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Images under a sequence of maps that converges continuously

Let `f_n` and `g` be continuous maps such that `f_n(x_n) → g(x)` whenever `n → ∞` and `x_n → x`.

* `isCompact_image_union_iUnion_image`: if `K` is compact, then the union of `g(K)` and of all
  `f_n(K)` is compact.
* `tendstoInDistribution_comp_of_tendsto`: if the random variables `W_k` converge in distribution
  to `W`, if their laws are tight, and if `n_k → ∞`, then `f_{n_k}(W_k)` converges in distribution
  to `g(W)`. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace RWSD

variable {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] {f : ℕ → S → D} {g : S → D}

theorem isCompact_image_union_iUnion_image (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun p : ℕ × S ↦ f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) {K : Set S}
    (hK : IsCompact K) : IsCompact (g '' K ∪ ⋃ n, f n '' K) := by
  -- the union is the image of a compact set, where `g` is the map with the index `∞`
  set Ψ : OnePoint ℕ × S → D := fun p ↦ p.1.elim (g p.2) fun n ↦ f n p.2 with hΨ
  have h1 : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨n, x⟩
    induction n using OnePoint.rec with
    | infty =>
      change Tendsto Ψ (𝓝 (OnePoint.infty, x)) (𝓝 (g x))
      rw [nhds_prod_eq, OnePoint.nhds_infty_eq, Filter.sup_prod, tendsto_sup]
      constructor
      · rw [Filter.prod_map_left, tendsto_map'_iff, coclosedCompact_eq_cocompact,
          cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact h x
      · rw [Filter.pure_prod, tendsto_map'_iff]
        exact hg.tendsto x
    | coe n =>
      change Tendsto Ψ (𝓝 ((n : OnePoint ℕ), x)) (𝓝 (f n x))
      rw [nhds_prod_eq, OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure, Filter.pure_prod,
        tendsto_map'_iff]
      exact (hf n).tendsto x
  have h2 : g '' K ∪ ⋃ n, f n '' K = Ψ '' univ ×ˢ K := by
    ext y
    simp only [mem_union, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨n, x, hx, rfl⟩)
      · exact ⟨OnePoint.infty, x, hx, rfl⟩
      · exact ⟨(n : OnePoint ℕ), x, hx, rfl⟩
    · rintro ⟨n, x, hx, rfl⟩
      induction n using OnePoint.rec with
      | infty => exact Or.inl ⟨x, hx, rfl⟩
      | coe n => exact Or.inr ⟨n, x, hx, rfl⟩
  rw [h2]
  exact (isCompact_univ.prod hK).image h1

variable [MeasurableSpace S] [BorelSpace S] [MeasurableSpace D] [BorelSpace D]
  {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

theorem tendstoInDistribution_comp_of_tendsto (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun p : ℕ × S ↦ f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) {W : ℕ → Ω → S}
    {W' : Ω' → S} (hW : TendstoInDistribution W atTop W' (fun _ ↦ P) P')
    (hT : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set S, IsCompact K ∧ ∀ᶠ k in atTop, P.map (W k) Kᶜ ≤ ε)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoInDistribution (fun k ω ↦ f (φ k) (W k ω)) atTop (fun ω ↦ g (W' ω)) (fun _ ↦ P) P' := by
  have h1 : ∀ k, AEMeasurable (fun ω ↦ f (φ k) (W k ω)) P := fun k ↦
    (hf _).measurable.comp_aemeasurable (hW.forall_aemeasurable k)
  have h2 : TendstoInDistribution (fun k ω ↦ g (W k ω)) atTop (fun ω ↦ g (W' ω)) (fun _ ↦ P) P' :=
    hW.continuous_comp hg
  refine ⟨h1, h2.aemeasurable_limit,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun Φ ↦ ?_⟩
  have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2.tendsto Φ
  have h4 : ∀ {Z : Ω → D}, AEMeasurable Z P → ∫ x, Φ x ∂(P.map Z) = ∫ ω, Φ (Z ω) ∂P := fun hZ ↦
    integral_map hZ Φ.continuous.measurable.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk, h4 (h1 _), h4 (h2.forall_aemeasurable _)] at h3 ⊢
  -- the integral of the difference tends to zero by bounded convergence in probability
  have h5 : ∀ {Z : Ω → D}, AEMeasurable Z P → Integrable (fun ω ↦ Φ (Z ω)) P := fun hZ ↦
    Integrable.of_bound (Φ.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable ‖Φ‖
      (ae_of_all _ fun ω ↦ Φ.norm_coe_le_norm _)
  have h6 : Tendsto (fun k ↦ ∫ ω, (Φ (f (φ k) (W k ω)) - Φ (g (W k ω))) ∂P) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine ScalarCLT.tendsto_integral_of_tendstoInMeasure (C := ‖Φ‖ + ‖Φ‖)
      (fun k ↦ ((h5 (h1 k)).sub (h5 (h2.forall_aemeasurable k))).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun ω ↦ (norm_sub_le _ _).trans
        (add_le_add (Φ.norm_coe_le_norm _) (Φ.norm_coe_le_norm _))) ?_
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨K, hK, hKη⟩ := hT η hη
    -- uniform convergence on the compact set `K`
    have h7 : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, |Φ (f n x) - Φ (g x)| < ε := by
      have h8 : ∀ᶠ p : ℕ × S in atTop ×ˢ 𝓝ˢ K, |Φ (f p.1 p.2) - Φ (g p.2)| < ε := by
        refine hK.mem_prod_nhdsSet_of_forall fun x _ ↦ ?_
        have h9 : Tendsto (fun p : ℕ × S ↦ Φ (f p.1 p.2) - Φ (g p.2)) (atTop ×ˢ 𝓝 x)
            (𝓝 (Φ (g x) - Φ (g x))) := ((Φ.continuous.tendsto _).comp (h x)).sub
          (((Φ.continuous.comp hg).tendsto x).comp tendsto_snd)
        rw [sub_self] at h9
        filter_upwards [h9.eventually (Metric.ball_mem_nhds 0 hε)] with p hp
        rwa [Real.dist_eq, sub_zero] at hp
      exact h8.curry.mono fun n hn x hx ↦ hn.self_of_nhdsSet x hx
    filter_upwards [hφ.eventually h7, hKη] with k hk hkη
    refine (measure_mono fun ω hω ↦ ?_).trans ((Measure.le_map_apply (hW.forall_aemeasurable k)
      Kᶜ).trans hkη)
    intro hωK
    rw [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω
    exact absurd (hk _ hωK) (not_lt.2 hω)
  rw [integral_zero] at h6
  have h7 := h6.add h3
  rw [zero_add] at h7
  refine h7.congr fun k ↦ ?_
  rw [integral_sub (h5 (h1 k)) (h5 (h2.forall_aemeasurable k)), sub_add_cancel]

end RWSD
