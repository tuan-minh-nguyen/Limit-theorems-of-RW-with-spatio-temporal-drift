module

public import RWSD.Nonlinear.Critical.SmallJumps
public import RWSD.Nonlinear.Critical.StoppingTimes

/-! # Aldous' criterion for a diffusion scheme

This file contains the two conditions of Aldous' tightness criterion, which are verified in the
proof of Lemma 2.4 of the manuscript:

* `DiffusionScheme.exists_measureReal_max_le` (condition (i)): the maximum of `‖G_j‖` over the
  indices `j ≥ n` with `t_j - t_n ≤ T` is bounded in probability, uniformly in `n`;
* `DiffusionScheme.exists_measureReal_stopping_le` (condition (ii)): if `σ ≤ τ` are stopping times
  of the row `n` with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ`, then `G_τ - G_σ` is small in probability.

From the second condition we derive a bound for the modulus of continuity of the sequence `(G_j)` in
the time scale `t_j`, see `DiffusionScheme.exists_measureReal_modulus_le`. This is the proof of
Aldous' criterion: we consider the successive times at which the sequence has moved by more than
`ε`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}

/-! ### First indices with a given property -/

/-- The first index `j` with the property `p`, stopped at `N`. -/
@[expose] noncomputable def firstIndex (N : ℕ) (p : ℕ → Prop) : ℕ :=
  sInf {j | N ≤ j ∨ p j}

section FirstIndex

variable {N : ℕ} {p : ℕ → Prop}

private theorem firstIndex_mem (N : ℕ) (p : ℕ → Prop) : firstIndex N p ∈ {j | N ≤ j ∨ p j} :=
  Nat.sInf_mem ⟨N, Or.inl le_rfl⟩

theorem firstIndex_le (N : ℕ) (p : ℕ → Prop) : firstIndex N p ≤ N :=
  Nat.sInf_le (Or.inl le_rfl)

theorem firstIndex_le_of {j : ℕ} (hj : p j) : firstIndex N p ≤ j :=
  Nat.sInf_le (Or.inr hj)

theorem firstIndex_spec (h : firstIndex N p < N) : p (firstIndex N p) :=
  (firstIndex_mem N p).resolve_left (not_le.2 h)

theorem firstIndex_le_iff {j : ℕ} : firstIndex N p ≤ j ↔ N ≤ j ∨ ∃ i ≤ j, p i := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases firstIndex_mem N p with h1 | h1
    · exact Or.inl (h1.trans h)
    · exact Or.inr ⟨_, h, h1⟩
  · rcases h with h1 | ⟨i, hi, h1⟩
    · exact (firstIndex_le N p).trans h1
    · exact (firstIndex_le_of h1).trans hi

/-- The first index with a property that is determined by the past is a stopping time. -/
theorem isStoppingTime_firstIndex (ℱ : Filtration ℕ m0) (N : ℕ) {p : Ω → ℕ → Prop}
    (hp : ∀ j, MeasurableSet[ℱ j] {ω | p ω j}) :
    IsStoppingTime ℱ fun ω ↦ WithTop.some (firstIndex N (p ω)) := by
  intro j
  have h1 : {ω | WithTop.some (firstIndex N (p ω)) ≤ WithTop.some j} =
      {_ω | N ≤ j} ∪ ⋃ i ∈ Set.Iic j, {ω | p ω i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, firstIndex_le_iff, Set.mem_union,
      Set.mem_iUnion, Set.mem_Iic, exists_prop]
  change MeasurableSet[ℱ j] {ω | WithTop.some (firstIndex N (p ω)) ≤ WithTop.some j}
  rw [h1]
  refine MeasurableSet.union (MeasurableSet.const _) ?_
  exact MeasurableSet.biUnion (Set.to_countable _) fun i hi ↦ ℱ.mono hi _ (hp i)

end FirstIndex

/-- If `σ` is a stopping time and `q(a) ≥ a` for all `a`, then `q(σ)` is a stopping time. -/
theorem isStoppingTime_comp {ℱ : Filtration ℕ m0} {σ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ fun ω ↦ WithTop.some (σ ω)) {q : ℕ → ℕ} (hq : ∀ a, a ≤ q a) :
    IsStoppingTime ℱ fun ω ↦ WithTop.some (q (σ ω)) := by
  intro j
  have h1 : {ω | WithTop.some (q (σ ω)) ≤ WithTop.some j} =
      ⋃ a ∈ {a | q a ≤ j}, {ω | WithTop.some (σ ω) = WithTop.some a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_iUnion, WithTop.coe_inj, exists_prop,
      exists_eq_right']
  change MeasurableSet[ℱ j] {ω | WithTop.some (q (σ ω)) ≤ WithTop.some j}
  rw [h1]
  refine MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦ ?_
  exact ℱ.mono ((hq a).trans ha) _ (hσ.measurableSet_eq a)

/-- A stopping time with values in `ℕ` is a measurable function. -/
theorem measurable_of_isStoppingTime {ℱ : Filtration ℕ m0} {σ : Ω → ℕ}
    (hσ : IsStoppingTime ℱ fun ω ↦ WithTop.some (σ ω)) : Measurable σ := by
  refine measurable_to_countable' fun a ↦ ?_
  have h1 := ℱ.le a _ (hσ.measurableSet_eq a)
  simp only [WithTop.coe_inj] at h1
  exact h1

/-! ### Condition (ii) of Aldous' criterion -/

/-- A sum over the window `a ≤ j < b`. -/
theorem sum_Ico_ite_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n N a b : ℕ} (ha : n ≤ a)
    (hb : b ≤ N) : (∑ j ∈ Finset.Ico n N, if a ≤ j ∧ j < b then f j else 0) =
      ∑ j ∈ Finset.Ico a b, f j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

namespace DiffusionScheme

variable {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}
  {G U : ℕ → ℕ → Ω → Vec d}

/-- For stopping times `σ ≤ τ` of the row `n` with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ` we have
`P(‖G_τ - G_σ‖ > ε) ≤ C ((1 + R) δ + T/R) / ε + C (δ + 1/n) / ε²` for all `R > 0`. -/
theorem exists_measureReal_stopping_le_of_pos [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ σ τ : Ω → ℕ, IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (σ ω)) →
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (τ ω)) → ∀ T δ : ℝ, (∀ ω, n ≤ σ ω) →
      (∀ ω, σ ω ≤ τ ω) → (∀ ω, clock (τ ω) - clock n ≤ T) →
      (∀ ω, clock (τ ω) - clock (σ ω) ≤ δ) → ∀ ε > 0, ∀ R > 0,
      P.real {ω | ε < ‖G n (τ ω) ω - G n (σ ω) ω‖} ≤
        C * (((1 + R) * δ + T / R) / ε + (δ + (n : ℝ)⁻¹) / ε ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_measureReal_window_le hα hα1
  refine ⟨C, hC0, fun n hn σ τ hσ hτ T δ h1 h2 hT hδ ε hε R hR ↦ ?_⟩
  have hT0 : 0 ≤ T := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (sub_nonneg.2 (clock_mono ((h1 ω).trans (h2 ω)))).trans (hT ω)
  have hN : ∀ ω, τ ω ≤ lastIndex n T := fun ω ↦
    (le_lastIndex_iff ((h1 ω).trans (h2 ω)) hT0).2 (hT ω)
  have hA : ∀ j, MeasurableSet[𝓕 n j] {ω | σ ω ≤ j ∧ j < τ ω} := by
    intro j
    have h3 := hσ j
    have h4 := (hτ j).compl
    simp only [WithTop.coe_le_coe] at h3 h4
    have h5 : {ω | σ ω ≤ j ∧ j < τ ω} = {ω | σ ω ≤ j} ∩ {ω | τ ω ≤ j}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
    rw [h5]
    exact h3.inter h4
  have h6 := hC n hn (lastIndex n T) (le_lastIndex n hT0) (fun j ↦ {ω | σ ω ≤ j ∧ j < τ ω})
    (fun j _ _ ↦ hA j) T δ (clock_lastIndex_sub_le n hT0) (fun ω ↦ ?_) ε hε R hR
  · refine le_trans (le_of_eq ?_) h6
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.indicator_apply]
    rw [sum_Ico_ite_eq _ (h1 ω) (hN ω), Finset.sum_Ico_sub (fun j ↦ G n j ω) (h2 ω)]
  · simp only [Set.mem_ofPred_eq, Set.indicator_apply]
    rw [sum_Ico_ite_eq _ (h1 ω) (hN ω), ← clock_sub_clock (h2 ω)]
    exact hδ ω

/-- **Condition (ii) of Aldous' criterion** in the proof of Lemma 2.4 of the manuscript: for all
`T, ε, η` there is `δ > 0` such that for all large `n` and all stopping times `σ ≤ τ` of the row `n`
with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ` we have `P(‖G_τ - G_σ‖ > ε) ≤ η`. -/
theorem exists_measureReal_stopping_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) (T : ℝ) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ σ τ : Ω → ℕ,
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (σ ω)) →
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (τ ω)) → (∀ ω, n ≤ σ ω) → (∀ ω, σ ω ≤ τ ω) →
      (∀ ω, clock (τ ω) - clock n ≤ T) → (∀ ω, clock (τ ω) - clock (σ ω) ≤ δ) →
      P.real {ω | ε < ‖G n (τ ω) ω - G n (σ ω) ω‖} ≤ η := by
  obtain ⟨C, hC0, hC⟩ := h.exists_measureReal_stopping_le_of_pos hα hα1
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, C * (T / R / ε) < η := by
    have h1 : Tendsto (fun R : ℝ ↦ C * (T / R / ε)) atTop (𝓝 0) := by
      simpa using ((tendsto_id.const_div_atTop T).div_const ε).const_mul C
    obtain ⟨R, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h3, h2⟩
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, C * (((1 + R) * δ + T / R) / ε + (δ + δ) / ε ^ 2) < η := by
    have h1 : Tendsto (fun δ : ℝ ↦ C * (((1 + R) * δ + T / R) / ε + (δ + δ) / ε ^ 2)) (𝓝 0)
        (𝓝 (C * (((1 + R) * 0 + T / R) / ε + (0 + 0) / ε ^ 2))) := by
      have : Continuous fun δ : ℝ ↦ C * (((1 + R) * δ + T / R) / ε + (δ + δ) / ε ^ 2) := by
        fun_prop
      exact this.tendsto 0
    have h2 : C * (((1 + R) * 0 + T / R) / ε + (0 + 0) / ε ^ 2) < η := by simpa using hR
    have h3 := (h1.eventually (gt_mem_nhds h2)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨δ, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨δ, h5, h4⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨δ, hδ0, max n₀ 1, le_max_right _ _, fun n hn σ τ hσ hτ h1 h2 hT hδ' ↦ ?_⟩
  refine (hC n ((le_max_right _ _).trans hn) σ τ hσ hτ T δ h1 h2 hT hδ' ε hε R hR0).trans
    (le_trans ?_ hδ.le)
  have h3 : (n : ℝ)⁻¹ ≤ δ := by
    refine inv_le_of_inv_le₀ hδ0 (hn₀.le.trans ?_)
    exact_mod_cast (le_max_left _ _).trans hn
  gcongr

/-! ### Condition (i) of Aldous' criterion -/

/-- **Condition (i) of Aldous' criterion** in the proof of Lemma 2.4 of the manuscript: for all `T`
and `η` there is `R` such that `P(max ‖G_j‖ > R) ≤ η` for all `n ≥ 1`, where the maximum is taken
over the indices `j ≥ n` with `t_j - t_n ≤ T`. -/
theorem exists_measureReal_max_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ R > 0, ∀ n ≥ 1,
      P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} ≤ η := by
  obtain ⟨C, hC0, hC⟩ := h.exists_measureReal_stopping_le_of_pos hα hα1
  obtain ⟨K, hK0, hK⟩ := h.moment
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, K / (R / 2) ^ 2 +
      C * (((1 + 1) * T + T / 1) / (R / 2) + (T + 1) / (R / 2) ^ 2) < η := by
    have h0 : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have h1 : Tendsto (fun R : ℝ ↦ (R / 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp h0
    have h2 : Tendsto (fun R : ℝ ↦ K / (R / 2) ^ 2 +
        C * (((1 + 1) * T + T / 1) / (R / 2) + (T + 1) / (R / 2) ^ 2)) atTop (𝓝 0) := by
      simpa using (h1.const_div_atTop K).add
        (((h0.const_div_atTop ((1 + 1) * T + T / 1)).add (h1.const_div_atTop (T + 1))).const_mul C)
    obtain ⟨R, h3, h4⟩ := ((h2.eventually (gt_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h4, h3⟩
  refine ⟨R, hR0, fun n hn ↦ le_trans ?_ hR.le⟩
  set N := lastIndex n T with hN
  set τ : Ω → ℕ := fun ω ↦ firstIndex N fun j ↦ n ≤ j ∧ R < ‖G n j ω‖ with hτ
  have hτs : IsStoppingTime (𝓕 n) fun ω ↦ WithTop.some (τ ω) := by
    refine isStoppingTime_firstIndex (𝓕 n) N fun j ↦ ?_
    by_cases hj : n ≤ j
    · simp only [hj, true_and]
      exact h.measurable n j hj (measurableSet_lt (measurable_const (a := R)) measurable_norm)
    · simp only [hj, false_and, Set.ofPred_false, MeasurableSet.empty]
  have hnN : n ≤ N := le_lastIndex n hT
  have hnτ : ∀ ω, n ≤ τ ω := by
    intro ω
    by_cases h1 : τ ω < N
    · exact (firstIndex_spec h1).1
    · exact hnN.trans (not_lt.1 h1)
  have hτN : ∀ ω, clock (τ ω) - clock n ≤ T := fun ω ↦
    (sub_le_sub_right (clock_mono (firstIndex_le N _)) _).trans (clock_lastIndex_sub_le n hT)
  have h1 := hC n hn (fun _ ↦ n) τ (isStoppingTime_const (𝓕 n) n) hτs T T (fun _ ↦ le_rfl) hnτ hτN
    hτN (R / 2) (by positivity) 1 one_pos
  have h2 : P.real {ω | R / 2 ≤ ‖G n n ω‖} ≤ K / (R / 2) ^ 2 := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖G n n ω‖)
      (hK n hn n le_rfl).1 ((R / 2) ^ 2)
    have h4 : {ω | R / 2 ≤ ‖G n n ω‖} = {ω | (R / 2) ^ 2 ≤ ‖G n n ω‖ ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).symm
    rw [h4, le_div_iff₀ (by positivity), mul_comm]
    exact h3.trans (hK n hn n le_rfl).2
  have h5 : {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} ⊆
      {ω | R / 2 ≤ ‖G n n ω‖} ∪ {ω | R / 2 < ‖G n (τ ω) ω - G n n ω‖} := by
    rintro ω ⟨j, hj, hjT, hjR⟩
    have hjN : j ≤ N := (le_lastIndex_iff hj hT).2 hjT
    have hτj : τ ω ≤ j := firstIndex_le_of ⟨hj, hjR⟩
    have h6 : R < ‖G n (τ ω) ω‖ := by
      rcases (hτj.trans hjN).lt_or_eq with h7 | h7
      · exact (firstIndex_spec h7).2
      · have h8 : τ ω = j := le_antisymm hτj (h7 ▸ hjN)
        rwa [h8]
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hc
    have h7 := norm_add_le (G n (τ ω) ω - G n n ω) (G n n ω)
    rw [sub_add_cancel] at h7
    linarith [hc.1, hc.2]
  calc P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖}
      ≤ P.real {ω | R / 2 ≤ ‖G n n ω‖} + P.real {ω | R / 2 < ‖G n (τ ω) ω - G n n ω‖} :=
        (measureReal_mono h5).trans (measureReal_union_le _ _)
    _ ≤ _ := by
        refine add_le_add h2 (h1.trans ?_)
        gcongr
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

end DiffusionScheme

end RWSD
