module

public import RWSD.NonConvergence.Phases

/-! # The key estimate

We combine the two phases. Let `A` be the event that `G_k → 0` and that all times `k ≥ N` are good
in the sense of `goodEvent`. There is a constant `κ < 1` such that `μ(D ∩ A) ≤ κ μ(D)` for all
`D ∈ ℱ_n` and all large `n`. By Lévy's upward theorem `μ(A) = 0`. It follows that a noisy recursion
almost surely does not converge to the origin on any event on which all large times are good. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace RWSD.NonConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0} {d : ℕ}
  {b : ℕ → ℝ} {L : ℝ} {n₀ : ℕ} {G P Z U : ℕ → Ω → Vec d}

/-- Decomposition with respect to the first entrance. Let `E_i ∈ ℱ_{n+i}`, and suppose that
`μ(H ∩ A) ≤ κ μ(H)` for all events `H ∈ ℱ_{n+i}` with `H ⊆ E_i`. Then the same estimate holds for
`H = D ∩ ⋃ E_i`, where `D ∈ ℱ_n`. -/
theorem measureReal_inter_iUnion_le [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ}
    {A D : Set Ω} {E : ℕ → Set Ω} (hD : MeasurableSet[ℱ n] D)
    (hE : ∀ i, MeasurableSet[ℱ (n + i)] (E i))
    (h : ∀ i H, MeasurableSet[ℱ (n + i)] H → H ⊆ E i → μ.real (H ∩ A) ≤ κ * μ.real H) :
    μ.real ((D ∩ ⋃ i, E i) ∩ A) ≤ κ * μ.real (D ∩ ⋃ i, E i) := by
  have hF : ∀ i, MeasurableSet[ℱ (n + i)] (D ∩ disjointed E i) := fun i ↦ by
    refine (ℱ.mono (Nat.le_add_right n i) _ hD).inter ?_
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    refine (hE i).diff (Finset.measurableSet_biUnion _ fun j hj ↦ ?_)
    exact ℱ.mono (Nat.add_le_add_left (Finset.mem_Iio.1 hj).le n) _ (hE j)
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ D ∩ disjointed E i) :=
    fun i j hij ↦ (disjoint_disjointed E hij).mono Set.inter_subset_right Set.inter_subset_right
  have hU : D ∩ ⋃ i, E i = ⋃ i, D ∩ disjointed E i := by
    rw [← iUnion_disjointed, Set.inter_iUnion]
  have hle : μ ((D ∩ ⋃ i, E i) ∩ A) ≤ ENNReal.ofReal κ * μ (D ∩ ⋃ i, E i) := by
    calc μ ((D ∩ ⋃ i, E i) ∩ A) = μ (⋃ i, D ∩ disjointed E i ∩ A) := by rw [hU, Set.iUnion_inter]
      _ ≤ ∑' i, μ (D ∩ disjointed E i ∩ A) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal κ * μ (D ∩ disjointed E i) := by
          refine ENNReal.tsum_le_tsum fun i ↦ ?_
          rw [← ofReal_measureReal, ← ofReal_measureReal (s := D ∩ disjointed E i),
            ← ENNReal.ofReal_mul hκ]
          exact ENNReal.ofReal_le_ofReal
            (h i _ (hF i) (Set.inter_subset_right.trans (disjointed_subset E i)))
      _ = ENNReal.ofReal κ * μ (D ∩ ⋃ i, E i) := by
          rw [ENNReal.tsum_mul_left, hU, measure_iUnion hdisj fun i ↦ ℱ.le _ _ (hF i)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hle.trans_eq ?_)
  rw [ENNReal.ofReal_mul hκ, ofReal_measureReal]

namespace NoisyRecursion

/-- **The key estimate.** Let `A` be an event on which `G_k → 0` and all times `k ≥ n` are good, and
let `κ₁` and `κ₂` be the constants of the two phases. Then
`μ(D ∩ A) ≤ (1 - (1 - κ₁) (1 - κ₂)) μ(D)` for all `D ∈ ℱ_n`. -/
theorem measureReal_inter_le [IsFiniteMeasure μ] (h : NoisyRecursion μ ℱ b L n₀ G P Z U)
    {C₁ C₂ η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hη : η * (5 + 2 * L) ≤ C₁ / 4) (hη' : η ≤ 1 / 4)
    {n : ℕ} (hn : n₀ ≤ n) {A D : Set Ω} (hD : MeasurableSet[ℱ n] D)
    (hA : ∀ ω ∈ A, Tendsto (fun k ↦ G k ω) atTop (𝓝 0) ∧
      ∀ k ≥ n, ω ∈ goodEvent μ ℱ b C₁ C₂ η G P Z U k) :
    μ.real (D ∩ A) ≤ (1 - (1 - (8 + 4 * L) * C₂ / ((8 + 4 * L) * C₂ + (C₁ / 2) ^ 2)) *
      (1 - C₂ / (C₂ + (1 / 2) ^ 2))) * μ.real D := by
  set κ₁ : ℝ := (8 + 4 * L) * C₂ / ((8 + 4 * L) * C₂ + (C₁ / 2) ^ 2)
  set κ₂ : ℝ := C₂ / (C₂ + (1 / 2) ^ 2)
  have hκ0 : 0 ≤ κ₂ := by positivity
  have hκ1 : κ₂ ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg (1 / 2 : ℝ)]) (by positivity)
  let E : ℕ → Set Ω := fun i ↦ {ω | tailSum b n ≤ ‖P (n + i) ω‖ ^ 2}
  have hE : ∀ i, MeasurableSet[ℱ (n + i)] (E i) := fun i ↦
    ((measurable_norm.pow_const 2).comp (h.measurable_pred (n + i))) measurableSet_Ici
  have hE0 : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion fun i ↦ ℱ.le _ _ (hE i)
  have h1 : μ.real ((D ∩ A) \ ⋃ i, E i) ≤ κ₁ * μ.real D := by
    refine h.measureReal_le_of_forall_norm_lt hn (fun ω hω ↦ hA ω hω.1.2) hC₁ hC₂ hη hD
      (fun ω hω ↦ hω.1.1) fun ω hω k hk ↦ ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact not_le.1 fun hle ↦ hω.2 (Set.mem_iUnion.2 ⟨i, hle⟩)
  have h2 : μ.real ((D ∩ ⋃ i, E i) ∩ A) ≤ κ₂ * μ.real (D ∩ ⋃ i, E i) :=
    measureReal_inter_iUnion_le hκ0 hD hE fun i H hH hHE ↦
      h.measureReal_le_of_le_norm hn (fun ω hω ↦ hA ω hω.2) hC₂ hη' (Nat.le_add_right n i) hH
        Set.inter_subset_left fun ω hω ↦ hHE hω
  have h3 : μ.real ((D ∩ A) \ ⋃ i, E i) ≤ μ.real (D \ ⋃ i, E i) :=
    measureReal_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
  have h4 : μ.real (D ∩ ⋃ i, E i) + μ.real (D \ ⋃ i, E i) = μ.real D :=
    measureReal_inter_add_sdiff hE0
  have h5 : μ.real ((D ∩ A) ∩ ⋃ i, E i) + μ.real ((D ∩ A) \ ⋃ i, E i) = μ.real (D ∩ A) :=
    measureReal_inter_add_sdiff hE0
  rw [Set.inter_right_comm] at h5
  nlinarith

/-- **Non-convergence to the origin.** Let `G` be a noisy recursion, let `C₁ > 0`, and let `Γ` be an
event of the limiting `σ`-algebra. Suppose that for every `η > 0`, almost surely on `Γ ∩ {G_n → 0}`,
all large times are good. Then `μ(Γ ∩ {G_n → 0}) = 0`. -/
theorem measure_inter_tendsto_eq_zero [IsFiniteMeasure μ] (h : NoisyRecursion μ ℱ b L n₀ G P Z U)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) {Γ : Set Ω} (hΓ : MeasurableSet[⨆ n, ℱ n] Γ)
    (hgood : ∀ η > 0, ∀ᵐ ω ∂μ, ω ∈ Γ → Tendsto (fun n ↦ G n ω) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ω ∈ goodEvent μ ℱ b C₁ C₂ η G P Z U n) :
    μ (Γ ∩ {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)}) = 0 := by
  have hL := h.const_nonneg
  obtain ⟨η, hη0, hη, hη'⟩ : ∃ η > 0, η * (5 + 2 * L) ≤ C₁ / 4 ∧ η ≤ 1 / 4 := by
    refine ⟨min (C₁ / 4 / (5 + 2 * L)) (1 / 4), by positivity, ?_, min_le_right _ _⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_left _ _
  have hle : ∀ n, ℱ n ≤ ⨆ n, ℱ n := le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω))
  have hgm : ∀ n, MeasurableSet[⨆ n, ℱ n] (goodEvent μ ℱ b C₁ C₂ η G P Z U n) := fun n ↦ by
    have hU : ∀ k, Measurable[⨆ n, ℱ n] fun ω ↦ ‖U k ω‖ := fun k ↦
      measurable_norm.comp ((h.measurable_error k).mono (hle _) le_rfl)
    have hW : ∀ k, Measurable[⨆ n, ℱ n] (condSq μ ℱ Z k) := fun k ↦
      (stronglyMeasurable_condSq k).measurable.mono (hle _) le_rfl
    have h1 : MeasurableSet[⨆ n, ℱ n]
        {ω | ∀ M, ∑ k ∈ Finset.Ico n M, ‖U k ω‖ ≤ η * √(tailSum b n)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun M ↦
        (Finset.measurable_fun_sum _ fun k _ ↦ hU k) measurableSet_Iic
    have h2 : MeasurableSet[⨆ n, ℱ n]
        {ω | ∀ M, ∑ k ∈ Finset.Ico n M, (C₁ * b k - condSq μ ℱ Z k ω) ≤ η * tailSum b n} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun M ↦
        (Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.sub (hW k)) measurableSet_Iic
    exact (measurableSet_le (measurable_norm.comp ((h.measurable_state n).mono (hle _) le_rfl))
      (measurable_norm.comp ((h.measurable_pred n).mono (hle _) le_rfl))).inter
      ((hW n measurableSet_Iic).inter (h1.inter h2))
  let A : ℕ → Set Ω := fun N ↦ (Γ ∩ {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)}) ∩
    ⋂ n, ⋂ (_ : N ≤ n), goodEvent μ ℱ b C₁ C₂ η G P Z U n
  have hAm : ∀ N, MeasurableSet[⨆ n, ℱ n] (A N) := fun N ↦
    (hΓ.inter (measurableSet_tendsto (𝓝 0) fun n ↦
      (h.measurable_state n).mono (hle _) le_rfl)).inter
        (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hgm n)
  have hA0 : ∀ N, μ (A N) = 0 := fun N ↦ by
    refine measure_eq_zero_of_forall_inter_le (hAm N) ?_ (n₀ := max n₀ N) fun n hn D hD ↦
      h.measureReal_inter_le hC₁ hC₂ hη hη' ((le_max_left _ _).trans hn) hD fun ω hω ↦
        ⟨hω.1.2, fun k hk ↦ Set.mem_iInter₂.1 hω.2 k (((le_max_right _ _).trans hn).trans hk)⟩
    have h1 : (8 + 4 * L) * C₂ / ((8 + 4 * L) * C₂ + (C₁ / 2) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_right _ (by positivity)
    have h2 : C₂ / (C₂ + (1 / 2) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_right _ (by positivity)
    linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  refine measure_mono_null_ae ?_ (measure_iUnion_null hA0)
  filter_upwards [hgood η hη0] with ω hω hωΓ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω hωΓ.1 hωΓ.2)
  exact Set.mem_iUnion.2 ⟨N, hωΓ, Set.mem_iInter₂.2 hN⟩

end NoisyRecursion

end RWSD.NonConvergence
