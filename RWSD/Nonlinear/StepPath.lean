module

public import RWSD.Nonlinear.PathConvergence
public import RWSD.Probability.ContinuousConvergence
public import RWSD.Probability.SkorokhodSpace

/-! # The step process in the Skorokhod space

This file contains Lemmas 2.4 and 2.7 of the manuscript for the processes `t ↦ G_{m(n,t)}` in the
Skorokhod space `D([0, T], ℝ^d)`:

* `DiffusionScheme.isTight_stepPath`: the laws of these processes are tight;
* `DiffusionScheme.tendstoInDistribution_stepPath`: if `G_n` converges in distribution to `ν` along
  the rows `n = φ k`, then the processes converge in distribution to the solution of the limiting
  equation with the initial law `ν`.

The results are transferred from the interpolated paths. The process `t ↦ G_{m(n,t)}` is the image
of the interpolated path under the map `stepOfPath T n`, which replaces a path `w` by the step
function with the values `w(t_j - t_n)`. These maps converge to the restriction of `w` to `[0, T]`,
uniformly on compact sets of paths. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ} {T : ℝ}

/-! ### Step functions and continuous functions -/

/-- To the left of `t > 0` the index `m(n, u)` is constant. -/
theorem exists_lastIndex_eq_left (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, ∃ a < t, ∀ u, 0 ≤ u → a < u → u < t → lastIndex n u = k := by
  obtain ⟨k, hk⟩ : ∃ k, lastIndex n t = k := ⟨_, rfl⟩
  have hkn : n ≤ k := hk ▸ le_lastIndex n ht.le
  have h1 : clock k - clock n ≤ t := hk ▸ clock_lastIndex_sub_le n ht.le
  have h2 : t < clock (k + 1) - clock n := hk ▸ lt_clock_lastIndex_succ_sub n ht.le
  rcases h1.lt_or_eq with h1 | h1
  · exact ⟨k, _, h1, fun u _ hu1 hu2 ↦ lastIndex_eq hkn hu1.le (hu2.trans h2)⟩
  · have hkn' : n < k := by
      refine hkn.lt_of_ne fun h ↦ ?_
      rw [← h, sub_self] at h1
      exact ht.ne h1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkn')
    refine ⟨j, clock j - clock n, ?_, fun u _ hu1 hu2 ↦
      lastIndex_eq (Nat.lt_succ_iff.1 hkn') hu1.le (by rwa [h1])⟩
    rw [← h1]
    linarith [clock_strictMono (Nat.lt_succ_self j)]

/-- The step function `t ↦ g(m(n, t))` on `[0, T]`. -/
@[expose] noncomputable def stepPath (T : ℝ) (n : ℕ) (g : ℕ → Vec d) :
    SkorokhodSpace T (Vec d) where
  toFun t := g (lastIndex n t)
  continuousWithinAt_Ici t := by
    have h1 : (t : ℝ) < clock (lastIndex n t + 1) - clock n := lt_clock_lastIndex_succ_sub n t.2.1
    refine (tendsto_const_nhds (x := g (lastIndex n t))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((continuous_subtype_val.tendsto t).eventually
      (Iio_mem_nhds h1)), self_mem_nhdsWithin] with u hu hut
    rw [lastIndex_eq (le_lastIndex n t.2.1) ((clock_lastIndex_sub_le n t.2.1).trans hut) hu]
  exists_tendsto_Iio t := by
    rcases t.2.1.eq_or_lt with ht | ht
    · refine ⟨g 0, ?_⟩
      have h1 : Iio t = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu ↦ ?_
        exact absurd (u.2.1.trans_lt hu) (not_lt.2 ht.ge)
      rw [h1, nhdsWithin_empty]
      exact tendsto_bot
    · obtain ⟨k, a, ha, hk⟩ := exists_lastIndex_eq_left n ht
      refine ⟨g k, (tendsto_const_nhds (x := g k)).congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds ((continuous_subtype_val.tendsto t).eventually
        (Ioi_mem_nhds ha)), self_mem_nhdsWithin] with u hu hut
      rw [hk u u.2.1 hu hut]

@[simp]
theorem stepPath_apply (n : ℕ) (g : ℕ → Vec d) (t : Icc (0 : ℝ) T) :
    stepPath T n g t = g (lastIndex n t) := rfl

/-- The restriction of a continuous path to `[0, T]`. -/
@[expose] noncomputable def restrictPath (T : ℝ) (w : C(ℝ≥0, Vec d)) :
    SkorokhodSpace T (Vec d) where
  toFun t := w (t : ℝ).toNNReal
  continuousWithinAt_Ici _ := by
    refine Continuous.continuousWithinAt ?_
    fun_prop
  exists_tendsto_Iio t := by
    refine ⟨w (t : ℝ).toNNReal, tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto ?_ t)⟩
    fun_prop

@[simp]
theorem restrictPath_apply (w : C(ℝ≥0, Vec d)) (t : Icc (0 : ℝ) T) :
    restrictPath T w t = w (t : ℝ).toNNReal := rfl

/-- The step function with the values `w(t_j - t_n)`. -/
@[expose] noncomputable def stepOfPath (T : ℝ) (n : ℕ) (w : C(ℝ≥0, Vec d)) :
    SkorokhodSpace T (Vec d) :=
  stepPath T n fun j ↦ w (clock j - clock n).toNNReal

/-- The time `t_{m(n,t)} - t_n` lies at most `1/(n+1)` before `t`. -/
theorem clock_lastIndex_mem_Icc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clock (lastIndex n t) - clock n ∈ Icc (max 0 (t - 1 / ((n : ℝ) + 1))) t := by
  have h1 := le_lastIndex n ht
  have h2 := lt_clock_lastIndex_succ_sub n ht
  rw [clock_succ] at h2
  have h3 : ((lastIndex n t : ℝ) + 1)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
    rw [one_div]
    have h4 : (n : ℝ) ≤ lastIndex n t := by exact_mod_cast h1
    gcongr
  exact ⟨max_le (sub_nonneg.2 (clock_mono h1)) (by linarith), clock_lastIndex_sub_le n ht⟩

/-- Paths that are close to `w` in `C([0, ∞), ℝ^d)` are uniformly close to `w` on `[0, T]`. -/
theorem eventually_forall_dist_lt (w : C(ℝ≥0, Vec d)) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w' in 𝓝 w, ∀ s : ℝ≥0, (s : ℝ) ≤ T → dist (w' s) (w s) < ε := by
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w)) (Icc 0 T.toNNReal) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with w' hw' s hs
  rw [dist_comm]
  exact hw' s ⟨zero_le, NNReal.le_toNNReal_of_coe_le hs⟩

theorem continuous_restrictPath : Continuous (restrictPath T : C(ℝ≥0, Vec d) → _) := by
  refine continuous_iff_continuousAt.2 fun w ↦ SkorokhodSpace.tendsto_of_forall fun ε hε ↦ ?_
  filter_upwards [eventually_forall_dist_lt w T hε] with w' hw' t
  refine (hw' _ ?_).le
  rw [Real.coe_toNNReal _ t.2.1]
  exact t.2.2

theorem continuous_stepOfPath (n : ℕ) : Continuous (stepOfPath T n : C(ℝ≥0, Vec d) → _) := by
  refine continuous_iff_continuousAt.2 fun w ↦ SkorokhodSpace.tendsto_of_forall fun ε hε ↦ ?_
  filter_upwards [eventually_forall_dist_lt w T hε] with w' hw' t
  have h1 := clock_lastIndex_mem_Icc n t.2.1
  refine (hw' _ ?_).le
  rw [Real.coe_toNNReal _ ((le_max_left _ _).trans h1.1)]
  exact h1.2.trans t.2.2

/-- If `n → ∞` and `w' → w`, then the step functions of `w'` converge to `w`. -/
theorem tendsto_stepOfPath (w : C(ℝ≥0, Vec d)) :
    Tendsto (fun p : ℕ × C(ℝ≥0, Vec d) ↦ stepOfPath T p.1 p.2) (atTop ×ˢ 𝓝 w)
      (𝓝 (restrictPath T w)) := by
  refine SkorokhodSpace.tendsto_of_forall fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T.toNNReal)).uniformContinuousOn_of_continuous
      w.continuous.continuousOn) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [h2.prod_mk (eventually_forall_dist_lt w T (half_pos hε))] with p ⟨hp1, hp2⟩ t
  have h3 := clock_lastIndex_mem_Icc p.1 t.2.1
  obtain ⟨s, hs⟩ : ∃ s, s = (clock (lastIndex p.1 t) - clock p.1).toNNReal := ⟨_, rfl⟩
  have hs' : (s : ℝ) = clock (lastIndex p.1 t) - clock p.1 := by
    rw [hs, Real.coe_toNNReal _ ((le_max_left _ _).trans h3.1)]
  have hsT : (s : ℝ) ≤ T := hs'.trans_le (h3.2.trans t.2.2)
  have h4 : dist (w s) (w (t : ℝ).toNNReal) < ε / 2 := by
    refine h1 s ⟨zero_le, NNReal.le_toNNReal_of_coe_le hsT⟩ _
      ⟨zero_le, Real.toNNReal_le_toNNReal t.2.2⟩ (lt_of_le_of_lt ?_ hp1)
    rw [NNReal.dist_eq, hs', Real.coe_toNNReal _ t.2.1, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h3.2)]
    linarith [(le_max_right _ _).trans h3.1]
  rw [stepOfPath, stepPath_apply, restrictPath_apply, ← hs]
  linarith [dist_triangle (p.2 s) (w s) (w (t : ℝ).toNNReal), hp2 s hsT]

/-- The step process is the image of the interpolated path. -/
theorem stepPath_eq_stepOfPath {Ω : Type*} (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    stepPath T n (fun j ↦ G n j ω) = stepOfPath T n (path G n ω) := by
  ext1 t
  have h1 := le_lastIndex n t.2.1
  rw [stepOfPath, stepPath_apply, stepPath_apply,
    path_clock G h1 (Real.coe_toNNReal _ (sub_nonneg.2 (clock_mono h1)))]

/-! ### Lemma 2.4 -/

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ}
  {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

theorem measurable_stepPath (h : DiffusionScheme P 𝓕 α Sig G U) (T : ℝ) (n : ℕ) :
    Measurable fun ω ↦ stepPath T n fun j ↦ G n j ω := by
  simp only [stepPath_eq_stepOfPath]
  exact (continuous_stepOfPath n).measurable.comp (h.measurable_path n)

/-- **Lemma 2.4** of the manuscript: the laws of the processes `t ↦ G_{m(n,t)}`, `n ≥ 1`, are tight
in `D([0, T], ℝ^d)`. -/
theorem isTight_stepPath [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) (T : ℝ) :
    IsTightMeasureSet {μ | ∃ n ≥ 1, μ = P.map fun ω ↦ stepPath T n fun j ↦ G n j ω} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (h.isTight_path hα hα1) ε hε
  -- the step functions of the paths in `K`, together with their limits, form a compact set
  have h1 := isCompact_image_union_iUnion_image (continuous_stepOfPath (T := T))
    continuous_restrictPath tendsto_stepOfPath hK
  refine ⟨_, h1.closure, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [Measure.map_apply (h.measurable_stepPath T n) isClosed_closure.measurableSet.compl]
  refine (measure_mono fun ω hω ↦ ?_).trans ((Measure.le_map_apply
    (h.measurable_path n).aemeasurable Kᶜ).trans (hKε _ ⟨n, hn, rfl⟩))
  intro hωK
  refine hω (subset_closure (Or.inr (mem_iUnion.2 ⟨n, path G n ω, hωK, ?_⟩)))
  exact (stepPath_eq_stepOfPath G n ω).symm

/-! ### Lemma 2.7 -/

end DiffusionScheme

/-- The path of a process with continuous paths, as a random element of `C([0, ∞), ℝ^d)`. -/
noncomputable def continuousPath {Ω : Type*} (Y : ℝ≥0 → Ω → Vec d) (ω : Ω) : C(ℝ≥0, Vec d) :=
  open scoped Classical in
  if h : Continuous fun t ↦ Y t ω then ⟨fun t ↦ Y t ω, h⟩ else 0

theorem continuousPath_apply {Ω : Type*} {Y : ℝ≥0 → Ω → Vec d} {ω : Ω}
    (h : Continuous fun t ↦ Y t ω) (t : ℝ≥0) : continuousPath Y ω t = Y t ω := by
  rw [continuousPath, dif_pos h, ContinuousMap.coe_mk]

theorem aemeasurable_continuousPath {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → Vec d} (hY : ∀ t, Measurable (Y t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) : AEMeasurable (continuousPath Y) P := by
  -- the path is the limit of its piecewise linear approximations
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n ω ↦ approxPath n fun t ↦ Y t ω)
    (fun n ↦ ((measurable_approxPath n).comp (measurable_pi_lambda _ hY)).aemeasurable) ?_
  filter_upwards [hc] with ω hω
  have h1 : (fun t ↦ Y t ω) = ⇑(continuousPath Y ω) := funext fun t ↦
    (continuousPath_apply hω t).symm
  simp only [h1]
  exact tendsto_approxPath _

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ}
  {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- The interpolated paths converge in distribution in `C([0, ∞), ℝ^d)` to the solution `Y` of
`dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`. -/
theorem tendstoInDistribution_path [NeZero d] [IsProbabilityMeasure P] (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosDef) (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    {Ω' : Type*} {m0' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝒢 : Filtration ℝ≥0 m0'} {Y B : ℝ≥0 → Ω' → Vec d}
    (hY : IsWeakSolution P' 𝒢 (limitDrift α) (sqrtMatrix Sig) Y B) (hY0 : P'.map (Y 0) = ν) :
    TendstoInDistribution (fun k ↦ path G (φ k)) atTop (continuousPath Y) (fun _ ↦ P) P' := by
  obtain ⟨Q, hsol, h0, hQ⟩ := h.exists_tendsto_pathLaw hα hα1 hSig hφ hν
  have hQ1 : IsProbabilityMeasure (Q : Measure C(ℝ≥0, Vec d)) := inferInstance
  have hYm : ∀ t, Measurable (Y t) := fun t ↦ (hY.measurable t).mono (𝒢.le t) le_rfl
  have h1 := aemeasurable_continuousPath hYm hY.ae_continuous
  have h2 : IsProbabilityMeasure (P'.map (continuousPath Y)) := Measure.isProbabilityMeasure_map h1
  -- the law of the path of `Y` is `Q`
  have h3 : P'.map (continuousPath Y) = (Q : Measure C(ℝ≥0, Vec d)) := by
    refine ext_of_map_coe_eq ?_
    have h4 : Measurable fun (w : C(ℝ≥0, Vec d)) (t : ℝ≥0) ↦ w t :=
      measurable_pi_lambda _ fun t ↦ (continuous_eval_const t).measurable
    rw [AEMeasurable.map_map_of_aemeasurable h4.aemeasurable h1,
      ← hY.map_eq_of_limitDrift hα hα1 hSig hsol (hY0.trans h0.symm)]
    refine Measure.map_congr ?_
    filter_upwards [hY.ae_continuous] with ω hω
    exact funext fun t ↦ continuousPath_apply hω t
  refine ⟨fun k ↦ (h.measurable_path _).aemeasurable, h1, ?_⟩
  have h4 : (⟨P'.map (continuousPath Y), h2⟩ : ProbabilityMeasure C(ℝ≥0, Vec d)) = Q :=
    Subtype.ext h3
  rw [h4]
  exact hQ

/-- **Lemma 2.7** of the manuscript. Suppose that `G_n` converges in distribution to `ν` along the
rows `n = φ k`, and let `Y` be a weak solution of `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t`
with `Y_0 ∼ ν`. Then the processes `t ↦ G_{m(n,t)}` with `n = φ k` converge in distribution to `Y`
in the Skorokhod space `D([0, T], ℝ^d)`. Here `Z` is the restriction of `Y` to `[0, T]`, which is
continuous almost surely. -/
theorem tendstoInDistribution_stepPath [NeZero d] [IsProbabilityMeasure P] (hα : 0 < α)
    (hα1 : α < 1) (hSig : Sig.PosDef) (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    {Ω' : Type*} {m0' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝒢 : Filtration ℝ≥0 m0'} {Y B : ℝ≥0 → Ω' → Vec d}
    (hY : IsWeakSolution P' 𝒢 (limitDrift α) (sqrtMatrix Sig) Y B) (hY0 : P'.map (Y 0) = ν)
    {T : ℝ} {Z : Ω' → SkorokhodSpace T (Vec d)}
    (hZ : ∀ᵐ ω ∂P', ∀ t : Icc (0 : ℝ) T, Z ω t = Y (t : ℝ).toNNReal ω) :
    TendstoInDistribution (fun k ω ↦ stepPath T (φ k) fun j ↦ G (φ k) j ω) atTop Z (fun _ ↦ P)
      P' := by
  have h1 := h.tendstoInDistribution_path hα hα1 hSig hφ hν hY hY0
  -- the continuous mapping theorem for the maps `stepOfPath T (φ k)`
  have h2 := tendstoInDistribution_comp_of_ae_tendsto (f := fun k ↦ stepOfPath T (φ k))
    (g := restrictPath T) h1
    (ae_of_all _ fun ω ↦ (tendsto_stepOfPath (continuousPath Y ω)).comp
      ((hφ.comp tendsto_fst).prodMk tendsto_snd))
    (fun k ↦ (continuous_stepOfPath (φ k)).measurable.comp_aemeasurable (h1.forall_aemeasurable k))
    (continuous_restrictPath.measurable.comp_aemeasurable h1.aemeasurable_limit)
  refine h2.congr (fun k ↦ ae_of_all _ fun ω ↦ (stepPath_eq_stepOfPath G (φ k) ω).symm) ?_
  filter_upwards [hY.ae_continuous, hZ] with ω hω hZω
  ext1 t
  rw [restrictPath_apply, continuousPath_apply hω, hZω t]

/-- The value of the process `t ↦ G_{m(n,t)}` at a sequence of times that converges to `r`: if
`t_{m_k} - t_{φ k} → r < T`, then `G_{m_k}` converges in distribution to `Y_r`. This is the
continuous mapping theorem for the evaluation map `(x, s) ↦ x(s)` on `D([0, T], ℝ^d) × [0, T]`,
which is continuous at `(x, r)` if `x` is a continuous path. -/
theorem tendstoInDistribution_eval [NeZero d] [IsProbabilityMeasure P] (hα : 0 < α)
    (hα1 : α < 1) (hSig : Sig.PosDef) (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    {Ω' : Type*} {m0' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝒢 : Filtration ℝ≥0 m0'} {Y B : ℝ≥0 → Ω' → Vec d}
    (hY : IsWeakSolution P' 𝒢 (limitDrift α) (sqrtMatrix Sig) Y B) (hY0 : P'.map (Y 0) = ν)
    {r : ℝ≥0} {T : ℝ} {m : ℕ → ℕ} (hm : ∀ k, φ k ≤ m k) (hT : ∀ k, clock (m k) - clock (φ k) ≤ T)
    (hr : Tendsto (fun k ↦ clock (m k) - clock (φ k)) atTop (𝓝 r)) :
    TendstoInDistribution (fun k ↦ G (φ k) (m k)) atTop (Y r) (fun _ ↦ P) P' := by
  have hrT : (r : ℝ) ≤ T := le_of_tendsto' hr hT
  have hs0 : ∀ k, 0 ≤ clock (m k) - clock (φ k) := fun k ↦ sub_nonneg.2 (clock_mono (hm k))
  -- the times `s_k = t_{m_k} - t_{φ k}` and their limit as elements of `[0, T]`
  set s : ℕ → Icc (0 : ℝ) T := fun k ↦ ⟨clock (m k) - clock (φ k), hs0 k, hT k⟩ with hs
  set r' : Icc (0 : ℝ) T := ⟨r, r.2, hrT⟩ with hr'
  have hsr : Tendsto s atTop (𝓝 r') := tendsto_subtype_rng.2 hr
  -- the restriction of `Y` to `[0, T]`
  set Z : Ω' → SkorokhodSpace T (Vec d) := fun ω ↦ restrictPath T (continuousPath Y ω) with hZdef
  have hZ : ∀ᵐ ω ∂P', ∀ t : Icc (0 : ℝ) T, Z ω t = Y (t : ℝ).toNNReal ω := by
    filter_upwards [hY.ae_continuous] with ω hω t
    rw [hZdef, restrictPath_apply, continuousPath_apply hω]
  have hZr : (fun ω ↦ Z ω r') =ᵐ[P'] Y r := by
    filter_upwards [hZ] with ω hω
    rw [hω r', hr', Real.toNNReal_coe]
  have hYm : Measurable (Y r) := (hY.measurable r).mono (𝒢.le r) le_rfl
  -- the value at the time `s_k` is `G_{m_k}`
  have hval : ∀ k ω, stepPath T (φ k) (fun j ↦ G (φ k) j ω) (s k) = G (φ k) (m k) ω := fun k ω ↦ by
    rw [stepPath_apply, lastIndex_eq (hm k) le_rfl
      (sub_lt_sub_right (clock_strictMono (Nat.lt_succ_self _)) _)]
  have h1 := tendstoInDistribution_comp_of_ae_tendsto
    (f := fun k (x : SkorokhodSpace T (Vec d)) ↦ x (s k)) (g := fun x ↦ x r')
    (h.tendstoInDistribution_stepPath hα hα1 hSig hφ hν hY hY0 hZ) (ae_of_all _ fun ω ↦ ?_)
    (fun k ↦ ?_) (hYm.aemeasurable.congr hZr.symm)
  · exact h1.congr (fun k ↦ ae_of_all _ (hval k)) hZr
  · -- `Z ω` is a continuous path
    have hc : ContinuousAt (Z ω) r' := by
      have h2 : Continuous fun t : Icc (0 : ℝ) T ↦ continuousPath Y ω (t : ℝ).toNNReal := by
        fun_prop
      exact h2.continuousAt
    exact (SkorokhodSpace.continuousAt_eval hc).tendsto.comp
      (tendsto_snd.prodMk_nhds (hsr.comp tendsto_fst))
  · simp only [hval]
    exact (h.measurable' (hm k)).aemeasurable

end DiffusionScheme

end RWSD
