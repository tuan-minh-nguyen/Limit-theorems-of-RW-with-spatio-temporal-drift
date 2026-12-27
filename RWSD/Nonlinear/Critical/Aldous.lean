module

public import RWSD.Nonlinear.Critical.CompactContainment

/-! # Condition (ii) of Aldous' criterion

This file contains the second part of the proof of Lemma 2.4 of the manuscript: if `σ ≤ τ` are
stopping times of the row `n` with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ`, then `G_τ - G_σ` is small in
probability, see `DiffusionScheme.exists_measureReal_stopping_le`. As in the manuscript, the drift
terms between `σ` and `τ` are estimated on the event `A_n` that `‖G_j‖ ≤ R` for all `j ≥ n` with
`t_j - t_n ≤ T`, whose probability is close to one by condition (i).

In `RWSD.Nonlinear.Critical.Modulus` we derive from condition (ii) and from Lemma 2.5 a bound for
the modulus of continuity of the sequence `(G_j)` in the time scale `t_j`. -/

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

/-- For stopping times `σ ≤ τ` of the row `n` with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ`, and for
`R ≥ 0` with `C (1 + R) δ ≤ ε / 2`, the probability of `‖G_τ - G_σ‖ > ε` is at most the sum of
`P(max ‖G_j‖ > R)`, where the maximum is taken over the indices `j ≥ n` with `t_j - t_n ≤ T`, and of
`C (δ + 1/n) / ε²`. -/
theorem exists_measureReal_stopping_le_of_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ σ τ : Ω → ℕ, IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (σ ω)) →
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (τ ω)) → ∀ T δ : ℝ, (∀ ω, n ≤ σ ω) →
      (∀ ω, σ ω ≤ τ ω) → (∀ ω, clock (τ ω) - clock n ≤ T) →
      (∀ ω, clock (τ ω) - clock (σ ω) ≤ δ) → ∀ ε > 0, ∀ R ≥ 0, C * (1 + R) * δ ≤ ε / 2 →
      P.real {ω | ε < ‖G n (τ ω) ω - G n (σ ω) ω‖} ≤
        P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} +
          C * (δ + (n : ℝ)⁻¹) / ε ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := h.exists_measureReal_window_le hα hα1
  refine ⟨C, hC0, fun n hn σ τ hσ hτ T δ h1 h2 hT hδ ε hε R hR hRδ ↦ ?_⟩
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
    (fun j _ _ ↦ hA j) δ (fun ω ↦ ?_) ε hε R hR hRδ
  · refine (le_of_eq ?_).trans (h6.trans (add_le_add (measureReal_mono ?_) le_rfl))
    · congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.indicator_apply]
      rw [sum_Ico_ite_eq _ (h1 ω) (hN ω), Finset.sum_Ico_sub (fun j ↦ G n j ω) (h2 ω)]
    · rintro ω ⟨j, hj, hω⟩
      rw [Finset.mem_Ico] at hj
      exact ⟨j, hj.1, (le_lastIndex_iff hj.1 hT0).1 hj.2.le, hω⟩
  · simp only [Set.mem_ofPred_eq, Set.indicator_apply]
    rw [sum_Ico_ite_eq _ (h1 ω) (hN ω), ← clock_sub_clock (h2 ω)]
    exact hδ ω

/-- **Condition (ii) of Aldous' criterion** in the proof of Lemma 2.4 of the manuscript: for all
`T, ε, η` there is `δ > 0` such that for all large `n` and all stopping times `σ ≤ τ` of the row `n`
with `t_τ - t_n ≤ T` and `t_τ - t_σ ≤ δ` we have `P(‖G_τ - G_σ‖ > ε) ≤ η`. -/
theorem exists_measureReal_stopping_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {T ε η : ℝ} (hT0 : 0 ≤ T)
    (hε : 0 < ε) (hη : 0 < η) : ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ σ τ : Ω → ℕ,
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (σ ω)) →
      IsStoppingTime (𝓕 n) (fun ω ↦ WithTop.some (τ ω)) → (∀ ω, n ≤ σ ω) → (∀ ω, σ ω ≤ τ ω) →
      (∀ ω, clock (τ ω) - clock n ≤ T) → (∀ ω, clock (τ ω) - clock (σ ω) ≤ δ) →
      P.real {ω | ε < ‖G n (τ ω) ω - G n (σ ω) ω‖} ≤ η := by
  obtain ⟨C, hC0, hC⟩ := h.exists_measureReal_stopping_le_of_le hα hα1
  -- the event `A_n` has a probability close to one by condition (i)
  obtain ⟨R, hR0, hR⟩ := h.exists_measureReal_max_le hα hα1 hT0 (half_pos hη)
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ > 0, C * (1 + R) * δ ≤ ε / 2 ∧
      C * (δ + δ) / ε ^ 2 ≤ η / 2 := by
    have h1 : Tendsto (fun δ : ℝ ↦ C * (1 + R) * δ) (𝓝 0) (𝓝 (C * (1 + R) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    have h2 : Tendsto (fun δ : ℝ ↦ C * (δ + δ) / ε ^ 2) (𝓝 0) (𝓝 (C * (0 + 0) / ε ^ 2)) := by
      have : Continuous fun δ : ℝ ↦ C * (δ + δ) / ε ^ 2 := by fun_prop
      exact this.tendsto 0
    rw [mul_zero] at h1
    rw [add_zero, mul_zero, zero_div] at h2
    have h3 := ((h1.eventually (ge_mem_nhds (half_pos hε))).and
      (h2.eventually (ge_mem_nhds (half_pos hη)))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨δ, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨δ, h5, h4⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨δ, hδ0, max n₀ 1, le_max_right _ _, fun n hn σ τ hσ hτ h1 h2 hT hδ' ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h3 : (n : ℝ)⁻¹ ≤ δ := by
    refine inv_le_of_inv_le₀ hδ0 (hn₀.le.trans ?_)
    exact_mod_cast (le_max_left _ _).trans hn
  calc P.real {ω | ε < ‖G n (τ ω) ω - G n (σ ω) ω‖}
      ≤ P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} +
          C * (δ + (n : ℝ)⁻¹) / ε ^ 2 := hC n hn1 σ τ hσ hτ T δ h1 h2 hT hδ' ε hε R hR0.le hδ1
    _ ≤ η / 2 + C * (δ + δ) / ε ^ 2 := by
        refine add_le_add (hR n hn1) ?_
        gcongr
    _ ≤ η / 2 + η / 2 := by gcongr
    _ = η := add_halves η

end DiffusionScheme

end RWSD
