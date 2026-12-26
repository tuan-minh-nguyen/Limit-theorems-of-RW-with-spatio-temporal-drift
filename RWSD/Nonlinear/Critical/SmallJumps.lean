module

public import RWSD.Nonlinear.Critical.Moments

/-! # Small jumps

This file contains Lemma 2.5 of the manuscript: the largest jump of the process `t ↦ G_{m(n,t)}`
tends to zero in probability as `n → ∞`. The jumps of this process are the increments
`G_{j+1} - G_j` with `j ≥ n`. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace RWSD

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- For every `ε > 0` the probabilities `P(‖G_{j+1} - G_j‖ > ε)` are bounded by the terms of a
convergent series that does not depend on the row. -/
theorem exists_measureReal_increment_gt_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧ ∀ n ≥ 1, ∀ j ≥ n,
      P.real {ω | ε < ‖G n (j + 1) ω - G n j ω‖} ≤ c j := by
  obtain ⟨c, hc, hc0, hcj⟩ := h.exists_integral_indicator_increment_le hα hα1 hε
  refine ⟨fun j ↦ (ε ^ 2)⁻¹ * c j, hc.mul_left _, fun j ↦ mul_nonneg (by positivity) (hc0 j),
    fun n hn j hj ↦ ?_⟩
  have hm : MeasurableSet {ω | ε < ‖G n (j + 1) ω - G n j ω‖} :=
    measurableSet_lt measurable_const
      ((h.measurable' (hj.trans j.le_succ)).sub (h.measurable' hj)).norm
  have h2 := (h.memLp_two_increment hn hj).integrable_norm_pow two_ne_zero
  have h1 : ε ^ 2 * P.real {ω | ε < ‖G n (j + 1) ω - G n j ω‖} ≤ c j := by
    refine le_trans ?_ (hcj n hn j hj)
    calc ε ^ 2 * P.real {ω | ε < ‖G n (j + 1) ω - G n j ω‖}
        = ∫ ω, {ω | ε < ‖G n (j + 1) ω - G n j ω‖}.indicator (fun _ ↦ ε ^ 2) ω ∂P := by
          rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono ((integrable_const _).indicator hm) (h2.indicator hm) fun ω ↦ ?_
          refine Set.indicator_le_indicator' fun hω ↦ ?_
          exact pow_le_pow_left₀ hε.le (le_of_lt hω) 2
  change _ ≤ (ε ^ 2)⁻¹ * c j
  rwa [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]

/-- **Lemma 2.5** of the manuscript: the largest increment `‖G_{j+1} - G_j‖`, `j ≥ n`, of the row
`n` tends to zero in probability. These increments are the jumps of the process `t ↦ G_{m(n,t)}`. -/
theorem tendsto_small_jumps [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ j ≥ n, ε < ‖G n (j + 1) ω - G n j ω‖}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hc0, hcj⟩ := h.exists_measureReal_increment_gt_le hα hα1 hε
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (∑' k, c (k + n))) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_sum_nat_add c)
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h3 : {ω | ∃ j ≥ n, ε < ‖G n (j + 1) ω - G n j ω‖} ⊆
      ⋃ k, {ω | ε < ‖G n (k + n + 1) ω - G n (k + n) ω‖} := by
    rintro ω ⟨j, hj, hω⟩
    refine Set.mem_iUnion.2 ⟨j - n, ?_⟩
    rw [Set.mem_ofPred_eq, Nat.sub_add_cancel hj]
    exact hω
  calc P {ω | ∃ j ≥ n, ε < ‖G n (j + 1) ω - G n j ω‖}
      ≤ ∑' k, P {ω | ε < ‖G n (k + n + 1) ω - G n (k + n) ω‖} :=
        (measure_mono h3).trans (measure_iUnion_le _)
    _ ≤ ∑' k, ENNReal.ofReal (c (k + n)) := by
        refine ENNReal.tsum_le_tsum fun k ↦ ?_
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hcj n hn (k + n) (Nat.le_add_left n k))
    _ = ENNReal.ofReal (∑' k, c (k + n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hc0 _) ((summable_nat_add_iff n).2 hc)).symm

/-- Lemma 2.5 of the manuscript in terms of `ε` and `η`. -/
theorem exists_measureReal_jump_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, P.real {ω | ∃ j ≥ n, ε < ‖G n (j + 1) ω - G n j ω‖} ≤ η := by
  have h1 := (h.tendsto_small_jumps hα hα1 hε).eventually
    (Iic_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal hη.le (hn₀ n ((le_max_left _ _).trans hn))

end DiffusionScheme

end RWSD
