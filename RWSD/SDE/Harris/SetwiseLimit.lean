module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # Setwise limits of probability measures

A sequence of measures `μ n` converges setwise to a measure `π` if `μ n A → π A` for every
measurable set `A`. We show that a sequence of probability measures has a setwise limit, which is
again a probability measure, if the masses `μ n A` converge geometrically fast, uniformly over all
measurable sets `A`. We also prove Fatou's lemma for setwise convergent sequences of measures. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RWSD.Harris

variable {E : Type*} [MeasurableSpace E]

/-- The limits of the masses of measurable sets are countably additive if the convergence is
geometrically fast, uniformly over all measurable sets. -/
private theorem hasSum_of_forall_abs_measureReal_sub_le {μ : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ A, MeasurableSet A → ∀ n, |(μ n).real A - (μ (n + 1)).real A| ≤ C * q ^ n)
    {r : Set E → ℝ} (hr : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (r A)))
    {f : ℕ → Set E} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i ↦ r (f i)) (r (⋃ i, f i)) := by
  have hr0 : ∀ A, MeasurableSet A → 0 ≤ r A := fun A hA ↦
    ge_of_tendsto' (hr A hA) fun n ↦ measureReal_nonneg
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ hr0 _ (hf i)]
  have h1 : ∀ n N, |∑ i ∈ Finset.range N, (μ n).real (f i) - ∑ i ∈ Finset.range N, r (f i)| ≤
      C * q ^ n / (1 - q) := by
    intro n N
    have h2 : ∀ k, ∑ i ∈ Finset.range N, (μ k).real (f i) =
        (μ k).real (⋃ i ∈ Finset.range N, f i) := fun k ↦
      (measureReal_biUnion_finset (hd.set_pairwise _) fun i _ ↦ hf i).symm
    have h3 : Tendsto (fun k ↦ ∑ i ∈ Finset.range N, (μ k).real (f i)) atTop
        (𝓝 (∑ i ∈ Finset.range N, r (f i))) := tendsto_finsetSum _ fun i _ ↦ hr _ (hf i)
    refine dist_le_of_le_geometric_of_tendsto q C hq1 (fun k ↦ ?_) h3 n
    rw [h2, h2, Real.dist_eq]
    exact h _ (Finset.measurableSet_biUnion _ fun i _ ↦ hf i) k
  have h4 : Tendsto (fun n : ℕ ↦ C * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C).div_const (1 - q)
  have h5 : TendstoUniformly (fun n N ↦ ∑ i ∈ Finset.range N, (μ n).real (f i))
      (fun N ↦ ∑ i ∈ Finset.range N, r (f i)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h4.eventually_lt_const hε] with n hn N
    rw [dist_comm, Real.dist_eq]
    exact (h1 n N).trans_lt hn
  refine h5.tendsto_of_eventually_tendsto (L := fun n ↦ (μ n).real (⋃ i, f i))
    (Eventually.of_forall fun n ↦ ?_) (hr _ (MeasurableSet.iUnion hf))
  have h6 : ∑' i, μ n (f i) = μ n (⋃ i, f i) := (measure_iUnion hd hf).symm
  have h7 := (ENNReal.hasSum_toReal (h6.trans_ne (measure_ne_top _ _))).tendsto_sum_nat
  rwa [← ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top _ _, h6] at h7

/-- If the masses of measurable sets under a sequence of probability measures converge geometrically
fast, uniformly over all measurable sets, then the sequence converges setwise to a probability
measure. -/
theorem exists_isProbabilityMeasure_forall_tendsto {μ : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (μ n)] {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ A, MeasurableSet A → ∀ n, |(μ n).real A - (μ (n + 1)).real A| ≤ C * q ^ n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      ∀ A, MeasurableSet A → Tendsto (fun n ↦ μ n A) atTop (𝓝 (π A)) := by
  have hlim : ∀ A, MeasurableSet A →
      ∃ r : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 r) := fun A hA ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq1 fun n ↦ h A hA n)
  choose! r hr using hlim
  have hr0 : ∀ A, MeasurableSet A → 0 ≤ r A := fun A hA ↦
    ge_of_tendsto' (hr A hA) fun n ↦ measureReal_nonneg
  have hr1 : r ∅ = 0 := tendsto_nhds_unique (hr ∅ .empty) (by simp)
  let π : Measure E := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (r A))
    (by rw [hr1, ENNReal.ofReal_zero]) fun f hf hd ↦ by
      have h1 := hasSum_of_forall_abs_measureReal_sub_le hq0 hq1 h hr hf hd
      rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hr0 _ (hf i)) h1.summable]
  have hπ : ∀ A, MeasurableSet A → Tendsto (fun n ↦ μ n A) atTop (𝓝 (π A)) := by
    intro A hA
    have h1 : π A = ENNReal.ofReal (r A) := Measure.ofMeasurable_apply A hA
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (hr A hA)
    rw [h1]
    exact h2.congr fun n ↦ ofReal_measureReal
  exact ⟨π, ⟨tendsto_nhds_unique (hπ _ .univ) (by simp)⟩, hπ⟩

/-- **Fatou's lemma** for a setwise convergent sequence of measures: if `μ n A → π A` for every
measurable set `A`, then `∫ g dπ ≤ liminf ∫ g dμ n` for every measurable function `g ≥ 0`. -/
theorem lintegral_ofReal_le_liminf_of_forall_tendsto {μ : ℕ → Measure E} {π : Measure E}
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ μ n A) atTop (𝓝 (π A)))
    {g : E → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂π ≤
      atTop.liminf fun n ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂(μ n) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hg.aemeasurable]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), π {a | t < g a}
      = ∫⁻ t in Set.Ioi (0 : ℝ), atTop.liminf fun n ↦ μ n {a | t < g a} :=
        lintegral_congr fun t ↦ (h _ (measurableSet_lt measurable_const hg)).liminf_eq.symm
    _ ≤ atTop.liminf fun n ↦ ∫⁻ t in Set.Ioi (0 : ℝ), μ n {a | t < g a} :=
        lintegral_liminf_le fun n ↦ Antitone.measurable fun s t hst ↦
          measure_mono fun x hx ↦ lt_of_le_of_lt hst hx

end RWSD.Harris
