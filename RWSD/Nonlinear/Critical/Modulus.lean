module

public import RWSD.Nonlinear.Critical.Aldous
public import RWSD.Nonlinear.Critical.SmallJumps

/-! # The modulus of continuity of a diffusion scheme

In this file we derive a bound for the modulus of continuity of the sequence `(G_j)`, `j ≥ n`, in
the time scale `t_j` from condition (ii) of Aldous' criterion and from Lemma 2.5. This takes the
place of Aldous' criterion, which the manuscript cites.

Let `κ_0 = n` and let `κ_{i+1}` be the first index `j > κ_i` with `‖G_j - G_{κ_i}‖ > ε`, stopped at
an index `N`. By condition (ii) the probability of `t_{κ_{i+1}} - t_{κ_i} ≤ δ` is small for every
`i`. Since the sum of the differences is at most `t_N - t_n`, it follows that `κ_q = N` with large
probability if `q` is large. If moreover the first `q` differences are larger than `δ` and all
increments are small, then `‖G_b - G_a‖ ≤ 5 ε` whenever `t_b - t_a ≤ δ`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RWSD

/-! ### The successive oscillations of a sequence -/

section Oscillation

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The indices of the successive oscillations of a sequence `g`: `κ_0 = n`, and `κ_{i+1}` is the
first index `j > κ_i` with `‖g_j - g_{κ_i}‖ > ε`, stopped at `N`. -/
@[expose] noncomputable def oscIndex (g : ℕ → E) (ε : ℝ) (n N : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => firstIndex N fun j ↦ oscIndex g ε n N i < j ∧ ε < ‖g j - g (oscIndex g ε n N i)‖

variable {g : ℕ → E} {ε : ℝ} {n N : ℕ}

theorem oscIndex_le (hN : n ≤ N) (i : ℕ) : oscIndex g ε n N i ≤ N := by
  cases i with
  | zero => exact hN
  | succ i => exact firstIndex_le _ _

theorem oscIndex_lt_succ {i : ℕ} (h : oscIndex g ε n N i < N) :
    oscIndex g ε n N i < oscIndex g ε n N (i + 1) := by
  by_cases h1 : oscIndex g ε n N (i + 1) < N
  · exact (firstIndex_spec h1).1
  · exact h.trans_le (not_lt.1 h1)

theorem oscIndex_mono (hN : n ≤ N) : Monotone (oscIndex g ε n N) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rcases (oscIndex_le (g := g) (ε := ε) hN i).lt_or_eq with h | h
  · exact (oscIndex_lt_succ h).le
  · by_cases h1 : oscIndex g ε n N (i + 1) < N
    · exact (firstIndex_spec h1).1.le
    · exact h.le.trans (not_lt.1 h1)

theorem lt_norm_oscIndex_succ_sub {i : ℕ} (h : oscIndex g ε n N (i + 1) < N) :
    ε < ‖g (oscIndex g ε n N (i + 1)) - g (oscIndex g ε n N i)‖ :=
  (firstIndex_spec h).2

theorem norm_sub_oscIndex_le (hε : 0 ≤ ε) {i j : ℕ} (h1 : oscIndex g ε n N i ≤ j)
    (h2 : j < oscIndex g ε n N (i + 1)) : ‖g j - g (oscIndex g ε n N i)‖ ≤ ε := by
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, sub_self, norm_zero]
    exact hε
  · by_contra h4
    exact absurd (firstIndex_le_of (N := N)
      (p := fun j ↦ oscIndex g ε n N i < j ∧ ε < ‖g j - g (oscIndex g ε n N i)‖)
      ⟨h3, not_le.1 h4⟩) (not_le.2 h2)

/-- If the increments of `g` are at most `ε`, then `‖g_j - g_{κ_i}‖ ≤ 2 ε` for
`κ_i ≤ j ≤ κ_{i+1}`. -/
theorem norm_sub_oscIndex_le_of_le (hN : n ≤ N) (hε : 0 ≤ ε)
    (hjump : ∀ j, n ≤ j → j < N → ‖g (j + 1) - g j‖ ≤ ε) {i j : ℕ} (h1 : oscIndex g ε n N i ≤ j)
    (h2 : j ≤ oscIndex g ε n N (i + 1)) : ‖g j - g (oscIndex g ε n N i)‖ ≤ 2 * ε := by
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, sub_self, norm_zero]
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hn : n ≤ oscIndex g ε n N i := oscIndex_mono hN (Nat.zero_le i)
    have h4 := norm_sub_oscIndex_le (j := k) hε (by omega) (Nat.lt_of_succ_le h2)
    have h5 := hjump k (by omega) (by have := oscIndex_le (g := g) (ε := ε) hN (i + 1); omega)
    calc ‖g (k + 1) - g (oscIndex g ε n N i)‖
        = ‖(g (k + 1) - g k) + (g k - g (oscIndex g ε n N i))‖ := by rw [sub_add_sub_cancel]
      _ ≤ 2 * ε := (norm_add_le _ _).trans (by linarith)

/-- Let `c` be an increasing sequence. If `κ_q = N`, if `c(κ_{i+1}) - c(κ_i) > δ` for all `i < q`
with `κ_{i+1} < N`, and if the increments of `g` are at most `ε`, then `‖g_b - g_a‖ ≤ 5 ε` for all
indices `a ≤ b` between `n` and `N` with `c(b) - c(a) ≤ δ`. -/
theorem norm_sub_le_of_oscIndex {c : ℕ → ℝ} (hc : Monotone c) (hN : n ≤ N) (hε : 0 ≤ ε) {q : ℕ}
    {δ : ℝ} (hjump : ∀ j, n ≤ j → j < N → ‖g (j + 1) - g j‖ ≤ ε) (hq : N ≤ oscIndex g ε n N q)
    (hgap : ∀ i < q, oscIndex g ε n N (i + 1) < N →
      δ < c (oscIndex g ε n N (i + 1)) - c (oscIndex g ε n N i))
    {a b : ℕ} (ha : n ≤ a) (hab : a ≤ b) (hb : b ≤ N) (hδ : c b - c a ≤ δ) :
    ‖g b - g a‖ ≤ 5 * ε := by
  rcases (hab.trans hb).eq_or_lt with haN | haN
  · have : b = a := le_antisymm (haN ▸ hb) hab
    rw [this, sub_self, norm_zero]
    positivity
  -- the oscillation that contains `a`
  obtain ⟨i, hiq, hi1, hi2⟩ : ∃ i < q, oscIndex g ε n N i ≤ a ∧ a < oscIndex g ε n N (i + 1) := by
    classical
    have hex : ∃ i, a < oscIndex g ε n N i := ⟨q, haN.trans_le hq⟩
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≤ q := Nat.find_min' hex (haN.trans_le hq)
    have h3 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at h1
      exact absurd h1 (not_lt.2 ha)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h3
    rw [hi] at h1 h2
    exact ⟨i, h2, not_lt.1 (Nat.find_min hex (hi ▸ Nat.lt_succ_self i)), h1⟩
  have h1 : ‖g a - g (oscIndex g ε n N i)‖ ≤ ε := norm_sub_oscIndex_le hε hi1 hi2
  rcases le_or_gt b (oscIndex g ε n N (i + 1)) with hbi | hbi
  · have h2 := norm_sub_oscIndex_le_of_le hN hε hjump (hi1.trans hab) hbi
    calc ‖g b - g a‖ = ‖(g b - g (oscIndex g ε n N i)) - (g a - g (oscIndex g ε n N i))‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ 5 * ε := (norm_sub_le _ _).trans (by linarith)
  · have hi3 : oscIndex g ε n N (i + 1) < N := hbi.trans_le hb
    have hi4 : i + 1 < q := by
      by_contra h2
      have h3 : q = i + 1 := by omega
      rw [h3] at hq
      omega
    have hbi2 : b ≤ oscIndex g ε n N (i + 1 + 1) := by
      by_contra h2
      rw [not_le] at h2
      have h3 := hgap (i + 1) hi4 (h2.trans_le hb)
      have h4 := hc h2.le
      have h5 := hc hi2.le
      linarith
    have h2 := norm_sub_oscIndex_le_of_le hN hε hjump hbi.le hbi2
    have h3 := norm_sub_oscIndex_le_of_le hN hε hjump
      (oscIndex_mono (g := g) (ε := ε) hN (Nat.le_succ i)) le_rfl
    have h4 := norm_add_le (g b - g (oscIndex g ε n N (i + 1)))
      (g (oscIndex g ε n N (i + 1)) - g (oscIndex g ε n N i))
    calc ‖g b - g a‖ = ‖(g b - g (oscIndex g ε n N (i + 1))) +
          (g (oscIndex g ε n N (i + 1)) - g (oscIndex g ε n N i)) -
            (g a - g (oscIndex g ε n N i))‖ := by
          rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]
      _ ≤ 5 * ε := (norm_sub_le _ _).trans (by linarith)

end Oscillation

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-! ### The oscillations of the scheme -/

/-- The indices of the successive oscillations are stopping times. -/
theorem isStoppingTime_oscIndex (h : DiffusionScheme P 𝓕 α Sig G U) (ε : ℝ) {n N : ℕ}
    (hN : n ≤ N) (i : ℕ) :
    IsStoppingTime (𝓕 n) fun ω ↦ WithTop.some (oscIndex (fun j ↦ G n j ω) ε n N i) := by
  induction i with
  | zero => exact isStoppingTime_const (𝓕 n) n
  | succ i ih =>
    refine isStoppingTime_firstIndex (𝓕 n) N fun j ↦ ?_
    have h1 : {ω | oscIndex (fun j ↦ G n j ω) ε n N i < j ∧
        ε < ‖G n j ω - G n (oscIndex (fun j ↦ G n j ω) ε n N i) ω‖} =
        ⋃ a ∈ Set.Ico n j,
          ({ω | WithTop.some (oscIndex (fun j ↦ G n j ω) ε n N i) = WithTop.some a} ∩
            {ω | ε < ‖G n j ω - G n a ω‖}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico, Set.mem_inter_iff, WithTop.coe_inj,
        exists_prop]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨_, ⟨oscIndex_mono hN (Nat.zero_le i), h2⟩, rfl, h3⟩
      · rintro ⟨a, ⟨-, h2⟩, h3, h4⟩
        rw [h3]
        exact ⟨h2, h4⟩
    change MeasurableSet[𝓕 n j] {ω | oscIndex (fun j ↦ G n j ω) ε n N i < j ∧
      ε < ‖G n j ω - G n (oscIndex (fun j ↦ G n j ω) ε n N i) ω‖}
    rw [h1]
    refine MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦ ?_
    refine ((𝓕 n).mono ha.2.le _ (ih.measurableSet_eq a)).inter ?_
    exact ((h.measurable n j (ha.1.trans ha.2.le)).sub
      ((h.measurable n a ha.1).mono ((𝓕 n).mono ha.2.le) le_rfl))
        (measurableSet_lt (measurable_const (a := ε)) measurable_norm)

theorem measurable_oscIndex (h : DiffusionScheme P 𝓕 α Sig G U) (ε : ℝ) {n N : ℕ} (hN : n ≤ N)
    (i : ℕ) : Measurable fun ω ↦ oscIndex (fun j ↦ G n j ω) ε n N i :=
  measurable_of_isStoppingTime (h.isStoppingTime_oscIndex ε hN i)

/-- The event that the `i`-th oscillation is completed before `N` and that its length is at most
`δ`. -/
@[expose] noncomputable def shortOsc (G : ℕ → ℕ → Ω → Vec d) (ε δ : ℝ) (n N i : ℕ) : Set Ω :=
  {ω | oscIndex (fun j ↦ G n j ω) ε n N (i + 1) < N ∧
    clock (oscIndex (fun j ↦ G n j ω) ε n N (i + 1)) -
      clock (oscIndex (fun j ↦ G n j ω) ε n N i) ≤ δ}

theorem measurableSet_shortOsc (h : DiffusionScheme P 𝓕 α Sig G U) (ε δ : ℝ) {n N : ℕ}
    (hN : n ≤ N) (i : ℕ) : MeasurableSet (shortOsc G ε δ n N i) := by
  have h1 := h.measurable_oscIndex ε hN i
  have h2 := h.measurable_oscIndex ε hN (i + 1)
  have hc : Measurable clock := measurable_from_nat
  exact (measurableSet_lt h2 measurable_const).inter
    (measurableSet_le ((hc.comp h2).sub (hc.comp h1)) measurable_const)

/-- By condition (ii) of Aldous' criterion, short oscillations have small probabilities. -/
theorem exists_measureReal_shortOsc_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {T ε η : ℝ} (hT0 : 0 ≤ T)
    (hε : 0 < ε) (hη : 0 < η) : ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ N ≥ n,
      clock N - clock n ≤ T → ∀ i, P.real (shortOsc G ε δ n N i) ≤ η := by
  obtain ⟨δ, hδ0, n₀, hn₀, hn⟩ := h.exists_measureReal_stopping_le hα hα1 hT0 hε hη
  refine ⟨δ, hδ0, n₀, hn₀, fun n hn' N hN hT i ↦ ?_⟩
  set κ : ℕ → Ω → ℕ := fun i ω ↦ oscIndex (fun j ↦ G n j ω) ε n N i with hκ
  have hκn : ∀ i ω, n ≤ κ i ω := fun i ω ↦ oscIndex_mono hN (Nat.zero_le i)
  have hκN : ∀ i ω, κ i ω ≤ N := fun i ω ↦ oscIndex_le hN i
  -- the end of the oscillation, stopped after the time `δ`
  set τ : Ω → ℕ := fun ω ↦ min (κ (i + 1) ω) (lastIndex (κ i ω) δ) with hτ
  have hτs : IsStoppingTime (𝓕 n) fun ω ↦ WithTop.some (τ ω) := by
    have h1 := (h.isStoppingTime_oscIndex ε hN (i + 1)).min
      (isStoppingTime_comp (h.isStoppingTime_oscIndex ε hN i)
        (q := fun a ↦ lastIndex a δ) fun a ↦ le_lastIndex a hδ0.le)
    simpa only [hτ, WithTop.coe_min] using h1
  have h2 := hn n hn' (κ i) τ (h.isStoppingTime_oscIndex ε hN i) hτs (hκn i)
    (fun ω ↦ le_min (oscIndex_mono hN (Nat.le_succ i)) (le_lastIndex _ hδ0.le))
    (fun ω ↦ (sub_le_sub_right (clock_mono ((min_le_left _ _).trans (hκN (i + 1) ω))) _).trans hT)
    (fun ω ↦ (sub_le_sub_right (clock_mono (min_le_right _ _)) _).trans
      (clock_lastIndex_sub_le _ hδ0.le))
  refine (measureReal_mono fun ω hω ↦ ?_).trans h2
  have h3 : κ (i + 1) ω < N := hω.1
  have h4 : τ ω = κ (i + 1) ω := min_eq_left
    ((le_lastIndex_iff (oscIndex_mono hN (Nat.le_succ i)) hδ0.le).2 hω.2)
  rw [Set.mem_ofPred_eq, h4]
  exact lt_norm_oscIndex_succ_sub h3

/-- If the first `q` oscillations are shorter than `δ` only with probability at most `η`, then the
`q`-th oscillation begins before `N` with probability at most `T / (q δ) + η`. -/
theorem measureReal_oscIndex_lt_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {T ε δ η : ℝ} (hδ : 0 < δ) {n N : ℕ} (hN : n ≤ N) (hT : clock N - clock n ≤ T) {q : ℕ}
    (hq : 0 < q) (hη : ∀ i < q, P.real (shortOsc G ε δ n N i) ≤ η) :
    P.real {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N} ≤ T / (q * δ) + η := by
  have hT0 : 0 ≤ T := (sub_nonneg.2 (clock_mono hN)).trans hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm : MeasurableSet {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N} :=
    measurableSet_lt (h.measurable_oscIndex ε hN q) measurable_const
  have hB := fun i ↦ h.measurableSet_shortOsc ε δ hN i
  have h1 : ∀ ω, {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N}.indicator (fun _ ↦ q * δ) ω ≤
      T + ∑ i ∈ Finset.range q, (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω := by
    intro ω
    have h0 : 0 ≤ ∑ i ∈ Finset.range q, (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω :=
      Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hδ.le) ω
    by_cases hω : oscIndex (fun j ↦ G n j ω) ε n N q < N
    · rw [Set.indicator_of_mem (show ω ∈ {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N} from hω)]
      set κ : ℕ → ℕ := fun i ↦ oscIndex (fun j ↦ G n j ω) ε n N i with hκ
      have h2 : ∀ i ∈ Finset.range q, δ ≤ (clock (κ (i + 1)) - clock (κ i)) +
          (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω := by
        intro i hi
        have h3 : κ (i + 1) < N :=
          (oscIndex_mono hN (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans_lt hω
        have h4 : 0 ≤ clock (κ (i + 1)) - clock (κ i) :=
          sub_nonneg.2 (clock_mono (oscIndex_mono hN (Nat.le_succ i)))
        by_cases h5 : ω ∈ shortOsc G ε δ n N i
        · rw [Set.indicator_of_mem h5]
          linarith
        · rw [Set.indicator_of_notMem h5, add_zero]
          by_contra h6
          exact h5 ⟨h3, (not_le.1 h6).le⟩
      calc (q : ℝ) * δ = ∑ i ∈ Finset.range q, δ := by simp
        _ ≤ ∑ i ∈ Finset.range q, ((clock (κ (i + 1)) - clock (κ i)) +
              (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω) := Finset.sum_le_sum h2
        _ = (clock (κ q) - clock n) +
              ∑ i ∈ Finset.range q, (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω := by
            rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i ↦ clock (κ i))]
            rfl
        _ ≤ T + ∑ i ∈ Finset.range q, (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω := by
            gcongr
            exact (sub_le_sub_right (clock_mono hω.le) _).trans hT
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N} from hω)]
      positivity
  have i1 : ∀ i ∈ Finset.range q, Integrable ((shortOsc G ε δ n N i).indicator fun _ ↦ δ) P :=
    fun i _ ↦ (integrable_const δ).indicator (hB i)
  have h2 : q * δ * P.real {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N} ≤ T + q * (δ * η) := by
    calc q * δ * P.real {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N}
        = ∫ ω, {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N}.indicator (fun _ ↦ q * δ) ω ∂P := by
          rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (T + ∑ i ∈ Finset.range q, (shortOsc G ε δ n N i).indicator (fun _ ↦ δ) ω) ∂P :=
          integral_mono ((integrable_const _).indicator hm)
            ((integrable_const T).add (integrable_finsetSum _ i1)) h1
      _ = T + ∑ i ∈ Finset.range q, δ * P.real (shortOsc G ε δ n N i) := by
          rw [integral_add (integrable_const T) (integrable_finsetSum _ i1),
            integral_finsetSum _ i1]
          simp only [integral_const, probReal_univ, one_mul, integral_indicator_const _ (hB _),
            smul_eq_mul, mul_comm δ]
      _ ≤ T + ∑ i ∈ Finset.range q, δ * η := by
          gcongr with i hi
          exact hη i (Finset.mem_range.1 hi)
      _ = T + q * (δ * η) := by simp
  calc P.real {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N}
      = (q * δ * P.real {ω | oscIndex (fun j ↦ G n j ω) ε n N q < N}) / (q * δ) := by
        field_simp
    _ ≤ (T + q * (δ * η)) / (q * δ) := by gcongr
    _ = T / (q * δ) + η := by field_simp

/-- The modulus of continuity of the sequence `(G_j)` in the time scale `t_j`: for all `T, ε, η`
there is `δ > 0` such that for all large `n`, with probability at least `1 - η`, we have
`‖G_b - G_a‖ ≤ ε` for all indices `n ≤ a ≤ b` with `t_b - t_n ≤ T` and `t_b - t_a ≤ δ`. -/
theorem exists_measureReal_modulus_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {T ε η : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      P.real {ω | ∃ a b, n ≤ a ∧ a ≤ b ∧ clock b - clock n ≤ T ∧ clock b - clock a ≤ δ ∧
        ε < ‖G n b ω - G n a ω‖} ≤ η := by
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨δ₀, hδ₀, n₁, hn₁, H₁⟩ := h.exists_measureReal_shortOsc_le hα hα1 hT hε5
    (show 0 < η / 4 by positivity)
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℕ, 0 < q ∧ T / (q * δ₀) ≤ η / 4 := by
    obtain ⟨q, hq⟩ := exists_nat_gt (T / (η / 4 * δ₀))
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
    refine ⟨q, by exact_mod_cast hq0, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hq
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨δ, hδ, n₂, hn₂, H₂⟩ := h.exists_measureReal_shortOsc_le hα hα1 hT hε5
    (show 0 < η / (4 * q) by positivity)
  obtain ⟨n₃, hn₃, H₃⟩ := h.exists_measureReal_jump_le hα hα1 hT hε5
    (show 0 < η / 4 by positivity)
  refine ⟨δ, hδ, max n₁ (max n₂ n₃), hn₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have h2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have h3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set N := lastIndex n T with hNdef
  have hN : n ≤ N := le_lastIndex n hT
  have hNT : clock N - clock n ≤ T := clock_lastIndex_sub_le n hT
  have hsub : {ω | ∃ a b, n ≤ a ∧ a ≤ b ∧ clock b - clock n ≤ T ∧ clock b - clock a ≤ δ ∧
      ε < ‖G n b ω - G n a ω‖} ⊆
      ({ω | oscIndex (fun j ↦ G n j ω) (ε / 5) n N q < N} ∪
        ⋃ i ∈ Finset.range q, shortOsc G (ε / 5) δ n N i) ∪
        {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧ ε / 5 < ‖G n (j + 1) ω - G n j ω‖} := by
    rintro ω ⟨a, b, ha, hab, hbT, hbδ, hω⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    have h4 := norm_sub_le_of_oscIndex (g := fun j ↦ G n j ω) (ε := ε / 5) (q := q) (δ := δ)
      clock_mono hN hε5.le (fun j hj hjN ↦ not_lt.1 fun h5 ↦ hc3 ⟨j, hj,
        (le_lastIndex_iff (hj.trans j.le_succ) hT).1 (Nat.succ_le_of_lt hjN), h5⟩) (not_lt.1 hc1)
      (fun i hi hiN ↦ not_le.1 fun h5 ↦ hc2 i hi ⟨hiN, h5⟩) ha hab
      ((le_lastIndex_iff (ha.trans hab) hT).2 hbT) hbδ
    linarith
  calc _ ≤ P.real {ω | oscIndex (fun j ↦ G n j ω) (ε / 5) n N q < N} +
          P.real (⋃ i ∈ Finset.range q, shortOsc G (ε / 5) δ n N i) +
          P.real {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧
            ε / 5 < ‖G n (j + 1) ω - G n j ω‖} :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl))
    _ ≤ (T / (q * δ₀) + η / 4) + ∑ i ∈ Finset.range q, η / (4 * q) + η / 4 := by
        gcongr
        · exact h.measureReal_oscIndex_lt_le hδ₀ hN hNT hq0 fun i _ ↦ H₁ n h1 N hN hNT i
        · exact (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ H₂ n h2 N hN hNT i)
        · exact H₃ n h3
    _ ≤ (η / 4 + η / 4) + ∑ i ∈ Finset.range q, η / (4 * q) + η / 4 := by gcongr
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring

end DiffusionScheme

end RWSD
