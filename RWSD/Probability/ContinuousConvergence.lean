module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Images under a sequence of maps that converges continuously

Let `f_n` and `g` be maps such that `f_n(x_n) → g(x)` whenever `n → ∞` and `x_n → x`.

* `isCompact_image_union_iUnion_image`: if the maps are continuous and `K` is compact, then the
  union of `g(K)` and of all `f_n(K)` is compact.
* `tendstoInDistribution_comp_of_ae_tendsto`, the continuous mapping theorem: if the random
  variables `W_k` converge in distribution to `W`, then `f_k(W_k)` converges in distribution to
  `g(W)`. Here it is sufficient that the condition holds for almost every value `x` of `W`. For a
  constant sequence `f_k = g` this is Theorem 2.7 in Billingsley, *Convergence of probability
  measures*, 1999. -/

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

/-- **The continuous mapping theorem** for a sequence of maps. Suppose that the random variables
`W_k` converge in distribution to `W`, and that for almost every value `x` of `W` we have
`f_k(x_k) → g(x)` whenever `k → ∞` and `x_k → x`. Then `f_k(W_k)` converges in distribution to
`g(W)`. -/
theorem tendstoInDistribution_comp_of_ae_tendsto [MeasurableSpace S] [OpensMeasurableSpace S]
    [HasOuterApproxClosed S] [MeasurableSpace D] [OpensMeasurableSpace D]
    {Ω Ω' : Type*} {m0 : MeasurableSpace Ω} {m0' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {W : ℕ → Ω → S}
    {W' : Ω' → S} (hW : TendstoInDistribution W atTop W' (fun _ ↦ P) P')
    (h : ∀ᵐ ω ∂P', Tendsto (fun p : ℕ × S ↦ f p.1 p.2) (atTop ×ˢ 𝓝 (W' ω)) (𝓝 (g (W' ω))))
    (hf : ∀ k, AEMeasurable (fun ω ↦ f k (W k ω)) P)
    (hg : AEMeasurable (fun ω ↦ g (W' ω)) P') :
    TendstoInDistribution (fun k ω ↦ f k (W k ω)) atTop (fun ω ↦ g (W' ω)) (fun _ ↦ P) P' := by
  refine ⟨hf, hg, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  simp only [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable (hf _) hF.measurableSet,
    Measure.map_apply_of_aemeasurable hg hF.measurableSet]
  -- the closed sets `A m` contain all `x` with `f_k(x) ∈ F` for some `k ≥ m`
  set A : ℕ → Set S := fun m ↦ closure (⋃ n ∈ Ici m, f n ⁻¹' F) with hA
  have hAc : ∀ m, IsClosed (A m) := fun m ↦ isClosed_closure
  have h1 : ∀ m, limsup (fun k ↦ P ((fun ω ↦ f k (W k ω)) ⁻¹' F)) atTop ≤ P' (W' ⁻¹' A m) := by
    intro m
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hW.tendsto (hAc m)
    simp only [ProbabilityMeasure.coe_mk, Measure.map_apply_of_aemeasurable
      (hW.forall_aemeasurable _) (hAc m).measurableSet, Measure.map_apply_of_aemeasurable
      hW.aemeasurable_limit (hAc m).measurableSet] at h2
    refine le_trans (limsup_le_limsup ?_) h2
    filter_upwards [eventually_ge_atTop m] with k hk
    exact measure_mono fun ω hω ↦ subset_closure (mem_iUnion₂.2 ⟨k, hk, hω⟩)
  have h3 : Tendsto (fun m ↦ P' (W' ⁻¹' A m)) atTop (𝓝 (P' (⋂ m, W' ⁻¹' A m))) := by
    refine tendsto_measure_iInter_atTop
      (fun m ↦ hW.aemeasurable_limit.nullMeasurable (hAc m).measurableSet) (fun a b hab ↦ ?_)
      ⟨0, measure_ne_top _ _⟩
    exact preimage_mono (closure_mono (biUnion_subset_biUnion_left (Ici_subset_Ici.2 hab)))
  refine (ge_of_tendsto' h3 h1).trans (measure_mono_ae ?_)
  -- if `x` is in `A m` for all `m`, then `g(x) ∈ F`
  filter_upwards [h] with ω hω hωA
  refine hF.mem_of_frequently_of_tendsto (fun hev ↦ ?_) hω
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hev
  obtain ⟨m, hm⟩ := eventually_atTop.1 hp
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hωA m) _ hq
  obtain ⟨n, hn, hny⟩ := mem_iUnion₂.1 hy'
  exact hpq (hm n hn) hy hny

end RWSD
