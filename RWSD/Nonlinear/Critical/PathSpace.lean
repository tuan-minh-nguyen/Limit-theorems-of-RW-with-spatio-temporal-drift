module

public import RWSD.Model
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.Ascoli

/-! # The space of continuous paths

The space `C(ℝ≥0, ℝ^d)` of continuous paths carries the topology of uniform convergence on compact
sets and its Borel `σ`-algebra. It is metrizable and separable. We prove a tightness criterion: a
sequence of probability measures on the path space is tight if the laws of the starting points are
tight and if the moduli of continuity on every interval `[0, T]` are small in probability. By
Prokhorov's theorem such a sequence has a weakly convergent subsequence. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-- The Borel `σ`-algebra of the path space. -/
instance instMeasurableSpacePath : MeasurableSpace C(ℝ≥0, Vec d) := borel _

instance instBorelSpacePath : BorelSpace C(ℝ≥0, Vec d) := ⟨rfl⟩

/-! ### Moduli of continuity and compact sets -/

/-- The paths that oscillate by more than `ε` in a time of length at most `δ` before the time
`T`. -/
def oscSet (d : ℕ) (T : ℝ≥0) (δ ε : ℝ) : Set C(ℝ≥0, Vec d) :=
  {w | ∃ s t, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧ ε < ‖w s - w t‖}

theorem isOpen_oscSet (T : ℝ≥0) (δ ε : ℝ) : IsOpen (oscSet d T δ ε) := by
  have h1 : oscSet d T δ ε = ⋃ (s : ℝ≥0) (t : ℝ≥0) (_ : s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ),
      {w : C(ℝ≥0, Vec d) | ε < ‖w s - w t‖} := by
    ext w
    simp only [oscSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, and_assoc]
  rw [h1]
  refine isOpen_iUnion fun s ↦ isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ ?_
  exact isOpen_lt continuous_const
    ((continuous_eval_const (F := C(ℝ≥0, Vec d)) s).sub (continuous_eval_const t)).norm

theorem measurableSet_oscSet (T : ℝ≥0) (δ ε : ℝ) : MeasurableSet (oscSet d T δ ε) :=
  (isOpen_oscSet T δ ε).measurableSet

theorem oscSet_mono {T : ℝ≥0} {δ δ' ε : ℝ} (h : δ ≤ δ') : oscSet d T δ ε ⊆ oscSet d T δ' ε := by
  rintro w ⟨s, t, hs, ht, hst, hw⟩
  exact ⟨s, t, hs, ht, hst.trans h, hw⟩

/-- A path that starts in the ball with radius `R` and whose modulus of continuity on `[0, m]` is
controlled by `δ m` for every `m`. The condition is stated for arbitrary functions. -/
private def ModulusBound (R : ℝ) (δ : ℕ → ℝ≥0) (f : ℝ≥0 → Vec d) : Prop :=
  ‖f 0‖ ≤ R ∧ ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m → dist s t ≤ δ m →
    ‖f s - f t‖ ≤ ((m : ℝ) + 1)⁻¹

private theorem equicontinuous_of_modulusBound {ι : Type*} {R : ℝ} {δ : ℕ → ℝ≥0} (hδ : ∀ m, 0 < δ m)
    {F : ι → ℝ≥0 → Vec d} (hF : ∀ i, ModulusBound R δ (F i)) : Equicontinuous F := by
  intro s₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (ε⁻¹)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (s₀ + 1)
  set m := max m₁ m₂ with hm
  have h1 : ((m : ℝ) + 1)⁻¹ < ε := by
    refine inv_lt_of_inv_lt₀ hε (hm₁.trans ?_)
    have h2 : (m₁ : ℝ) ≤ m := by exact_mod_cast le_max_left m₁ m₂
    linarith
  have h2 : s₀ + 1 ≤ (m : ℝ≥0) := hm₂.le.trans (by exact_mod_cast le_max_right m₁ m₂)
  refine ⟨min 1 (δ m), lt_min one_pos (by exact_mod_cast hδ m), fun s hs i ↦ ?_⟩
  rw [dist_comm] at hs
  have h3 : dist s₀ s < 1 := hs.trans_le (min_le_left _ _)
  have h4 : s ≤ s₀ + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    rw [NNReal.dist_eq, abs_lt] at h3
    linarith [h3.1]
  rw [dist_eq_norm]
  exact ((hF i).2 m s₀ s (le_self_add.trans h2) (h4.trans h2)
    (hs.le.trans (min_le_right _ _))).trans_lt h1

private theorem norm_le_of_modulusBound {R : ℝ} {δ : ℕ → ℝ≥0} {f : ℝ≥0 → Vec d}
    (hf : ModulusBound R δ f) (m k : ℕ) (s : ℝ≥0) (hs : s ≤ m) (hk : s ≤ k * δ m) :
    ‖f s‖ ≤ R + k := by
  induction k generalizing s with
  | zero =>
    have h0 : s = 0 := by simpa using hk
    rw [h0]
    simpa using hf.1
  | succ k ih =>
    have h1 : s - δ m ≤ k * δ m := by
      rw [tsub_le_iff_right]
      refine hk.trans (le_of_eq ?_)
      push_cast
      ring
    have h2 := ih (s - δ m) (tsub_le_self.trans hs) h1
    have h3 : dist s (s - δ m) ≤ δ m := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast tsub_le_self))]
      have h4 : s ≤ (s - δ m) + δ m := le_tsub_add
      have h5 : (s : ℝ) ≤ ((s - δ m : ℝ≥0) : ℝ) + δ m := by exact_mod_cast h4
      linarith
    have h4 := hf.2 m s (s - δ m) hs (tsub_le_self.trans hs) h3
    have h5 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have h6 := norm_add_le (f s - f (s - δ m)) (f (s - δ m))
    rw [sub_add_cancel] at h6
    push_cast
    linarith

/-- The set of all paths that start in a given ball and whose moduli of continuity are bounded by a
given sequence is compact. -/
theorem isCompact_setOf_modulus (R : ℝ) {δ : ℕ → ℝ≥0} (hδ : ∀ m, 0 < δ m) :
    IsCompact {w : C(ℝ≥0, Vec d) | ‖w 0‖ ≤ R ∧ ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m →
      dist s t ≤ δ m → ‖w s - w t‖ ≤ ((m : ℝ) + 1)⁻¹} := by
  set S := {w : C(ℝ≥0, Vec d) | ‖w 0‖ ≤ R ∧ ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m →
      dist s t ≤ δ m → ‖w s - w t‖ ≤ ((m : ℝ) + 1)⁻¹} with hS
  have himage : ContinuousMap.toFun '' S = {f : ℝ≥0 → Vec d | ModulusBound R δ f} := by
    ext f
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hf
      have h1 : Equicontinuous fun _ : Unit ↦ f := equicontinuous_of_modulusBound hδ fun _ ↦ hf
      exact ⟨⟨f, h1.continuous ()⟩, hf, rfl⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_
    (equicontinuous_of_modulusBound hδ fun w ↦ w.2)
  rw [himage]
  have hclosed : IsClosed {f : ℝ≥0 → Vec d | ModulusBound R δ f} := by
    refine IsClosed.inter (isClosed_le (continuous_apply 0).norm continuous_const) ?_
    have h1 : {f : ℝ≥0 → Vec d | ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m → dist s t ≤ δ m →
        ‖f s - f t‖ ≤ ((m : ℝ) + 1)⁻¹} =
        ⋂ (m : ℕ) (s : ℝ≥0) (t : ℝ≥0) (_ : s ≤ m) (_ : t ≤ m) (_ : dist s t ≤ δ m),
          {f : ℝ≥0 → Vec d | ‖f s - f t‖ ≤ ((m : ℝ) + 1)⁻¹} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change IsClosed {f : ℝ≥0 → Vec d | ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m → dist s t ≤ δ m →
        ‖f s - f t‖ ≤ ((m : ℝ) + 1)⁻¹}
    rw [h1]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le ((continuous_apply s).sub (continuous_apply t)).norm continuous_const
  refine (isCompact_univ_pi (s := fun s : ℝ≥0 ↦
    Metric.closedBall (0 : Vec d) (R + ⌈s / δ ⌈s⌉₊⌉₊)) fun s ↦
      isCompact_closedBall _ _).of_isClosed_subset hclosed fun f hf ↦ ?_
  rw [Set.mem_univ_pi]
  intro s
  rw [mem_closedBall_zero_iff]
  refine norm_le_of_modulusBound hf ⌈s⌉₊ _ s (Nat.le_ceil s) ?_
  rw [← div_le_iff₀ (hδ _)]
  exact Nat.le_ceil _

/-! ### The tightness criterion -/

/-- For a single probability measure on the path space the moduli of continuity tend to zero in
probability. -/
theorem exists_measureReal_oscSet_le (μ : Measure C(ℝ≥0, Vec d)) [IsProbabilityMeasure μ]
    (T : ℝ≥0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ δ > 0, μ.real (oscSet d T δ ε) ≤ η := by
  have hanti : Antitone fun l : ℕ ↦ oscSet d T (((l : ℝ) + 1)⁻¹) ε := by
    intro l l' hl
    refine oscSet_mono (inv_anti₀ (by positivity) ?_)
    have : (l : ℝ) ≤ l' := by exact_mod_cast hl
    linarith
  have hempty : ⋂ l : ℕ, oscSet d T (((l : ℝ) + 1)⁻¹) ε = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    rw [Set.mem_iInter] at hw
    have h1 := isCompact_Icc (a := (0 : ℝ≥0)) (b := T) |>.uniformContinuousOn_of_continuous
      w.continuous.continuousOn
    obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
    obtain ⟨l, hl⟩ := exists_nat_gt δ⁻¹
    obtain ⟨s, t, hs, ht, hst, hw'⟩ := hw l
    have h3 : dist s t < δ := by
      refine hst.trans_lt (inv_lt_of_inv_lt₀ hδ (hl.trans ?_))
      linarith
    have h4 := h2 s ⟨zero_le, hs⟩ t ⟨zero_le, ht⟩ h3
    rw [dist_eq_norm] at h4
    linarith
  have h1 := tendsto_measure_iInter_atTop (μ := μ)
    (fun l : ℕ ↦ (measurableSet_oscSet T (((l : ℝ) + 1)⁻¹) ε).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h1
  obtain ⟨l, hl⟩ := (h1.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨((l : ℝ) + 1)⁻¹, by positivity, ENNReal.toReal_le_of_le_ofReal hη.le hl⟩

/-- If the moduli of continuity are small in probability for all sufficiently large indices, then
they are small in probability for all indices. -/
theorem exists_forall_measureReal_oscSet_le {μ : ℕ → Measure C(ℝ≥0, Vec d)}
    [∀ k, IsProbabilityMeasure (μ k)] {T : ℝ≥0} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (h : ∃ δ > 0, ∀ᶠ k in atTop, (μ k).real (oscSet d T δ ε) ≤ η) :
    ∃ δ > 0, ∀ k, (μ k).real (oscSet d T δ ε) ≤ η := by
  obtain ⟨δ, hδ, h1⟩ := h
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h1
  have h2 : ∀ K : ℕ, ∃ δ > 0, ∀ k < K, (μ k).real (oscSet d T δ ε) ≤ η := by
    intro K
    induction K with
    | zero => exact ⟨1, one_pos, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | succ K ih =>
      obtain ⟨δ₁, hδ₁, h3⟩ := ih
      obtain ⟨δ₂, hδ₂, h4⟩ := exists_measureReal_oscSet_le (μ K) T hε hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h5 | rfl
      · exact (measureReal_mono (oscSet_mono (min_le_left _ _))).trans (h3 k h5)
      · exact (measureReal_mono (oscSet_mono (min_le_right _ _))).trans h4
  obtain ⟨δ', hδ', h3⟩ := h2 k₀
  refine ⟨min δ δ', lt_min hδ hδ', fun k ↦ ?_⟩
  rcases lt_or_ge k k₀ with hk | hk
  · exact (measureReal_mono (oscSet_mono (min_le_right _ _))).trans (h3 k hk)
  · exact (measureReal_mono (oscSet_mono (min_le_left _ _))).trans (hk₀ k hk)

/-- **Tightness criterion** on the path space: a sequence of probability measures is tight if the
starting points are bounded in probability and if for all `T, ε, η` there is `δ > 0` such that for
all large indices the modulus of continuity on `[0, T]` satisfies `P(ω(δ) > ε) ≤ η`. -/
theorem isTightMeasureSet_range_of_oscSet {μ : ℕ → Measure C(ℝ≥0, Vec d)}
    [∀ k, IsProbabilityMeasure (μ k)]
    (h0 : ∀ η > 0, ∃ R : ℝ, ∀ k, (μ k).real {w | R < ‖w 0‖} ≤ η)
    (h1 : ∀ (T : ℝ≥0), ∀ ε > 0, ∀ η > 0,
      ∃ δ > 0, ∀ᶠ k in atTop, (μ k).real (oscSet d T δ ε) ≤ η) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  obtain ⟨R, hR⟩ := h0 (η 0) (hη 0)
  have h2 : ∀ m : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ k, (μ k).real (oscSet d m δ (((m : ℝ) + 1)⁻¹)) ≤ η (m + 1) := by
    intro m
    obtain ⟨δ, hδ, h3⟩ := exists_forall_measureReal_oscSet_le (T := m)
      (ε := ((m : ℝ) + 1)⁻¹) (by positivity) (hη (m + 1))
      (h1 m _ (by positivity) _ (hη (m + 1)))
    exact ⟨⟨δ, hδ.le⟩, hδ, h3⟩
  choose δ hδ h3 using h2
  refine ⟨_, isCompact_setOf_modulus R hδ, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsub : {w : C(ℝ≥0, Vec d) | ‖w 0‖ ≤ R ∧ ∀ (m : ℕ) (s t : ℝ≥0), s ≤ m → t ≤ m →
      dist s t ≤ δ m → ‖w s - w t‖ ≤ ((m : ℝ) + 1)⁻¹}ᶜ ⊆
      {w | R < ‖w 0‖} ∪ ⋃ m : ℕ, oscSet d m (δ m) (((m : ℝ) + 1)⁻¹) := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_ofPred_eq, not_lt] at hc
    refine hw ⟨hc.1, fun m s t hs ht hst ↦ ?_⟩
    by_contra h4
    exact hc.2 m ⟨s, t, hs, ht, hst, not_le.1 h4⟩
  have hreal : ∀ {A : Set C(ℝ≥0, Vec d)} {c : ℝ≥0}, (μ k).real A ≤ c → μ k A ≤ c := by
    intro A c hA
    rw [← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hA
  calc μ k _ ≤ μ k {w | R < ‖w 0‖} + ∑' m : ℕ, μ k (oscSet d m (δ m) (((m : ℝ) + 1)⁻¹)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_le _)))
    _ ≤ η 0 + ∑' m : ℕ, (η (m + 1) : ℝ≥0∞) := by
        refine add_le_add (hreal (hR k)) (ENNReal.tsum_le_tsum fun m ↦ hreal (h3 m k))
    _ = ∑' i : ℕ, (η i : ℝ≥0∞) :=
        (tsum_eq_zero_add' (f := fun i ↦ (η i : ℝ≥0∞)) ENNReal.summable).symm
    _ ≤ ε := hηε.le

/-- **Prokhorov's theorem** on the path space: a tight sequence of probability measures has a weakly
convergent subsequence. -/
theorem exists_subseq_tendsto_of_isTight {μ : ℕ → ProbabilityMeasure C(ℝ≥0, Vec d)}
    (h : IsTightMeasureSet (Set.range fun k ↦ (μ k : Measure C(ℝ≥0, Vec d)))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure C(ℝ≥0, Vec d),
      Tendsto (fun k ↦ μ (ψ k)) atTop (𝓝 Q) := by
  have h1 : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (h.subset ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨Q, -, ψ, hψ, h2⟩ := h1.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  exact ⟨ψ, hψ, Q, h2⟩

end RWSD
