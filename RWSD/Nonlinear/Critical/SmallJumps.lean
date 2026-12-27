module

public import RWSD.Nonlinear.Critical.CompactContainment

/-! # Small jumps

This file contains Lemma 2.5 of the manuscript: the largest jump of the process `t ↦ G_{m(n,t)}` on
`[0, T]` tends to zero in probability as `n → ∞`. The jumps of this process are the increments
`G_{j+1} - G_j` with `j ≥ n` and `t_{j+1} - t_n ≤ T`.

By condition (i) of Aldous' criterion there is `R` such that the event `A_n`, that `‖G_j‖ ≤ R` for
all `j ≥ n` with `t_j - t_n ≤ T`, has a probability close to one. On `A_n` the drift part of the
increment is at most `C_R / (j+1)`. The noise part is `U_{j+1} / √(j+1)`, and we apply the union
bound and Markov's inequality for the moments of the order `p > 2`. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace RWSD

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- The estimate for (21) in the manuscript: for all large `n`, if `‖G_j‖ ≤ R` and
`‖U_{j+1}‖ / √(j+1) ≤ ε / 2`, then `‖G_{j+1} - G_j‖ ≤ ε`. -/
theorem exists_forall_norm_increment_le (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ j ≥ n, ∀ ω, ‖G n j ω‖ ≤ R → ‖noiseStep U n j ω‖ ≤ ε / 2 →
      ‖G n (j + 1) ω - G n j ω‖ ≤ ε := by
  obtain ⟨A, hA0, hA⟩ := h.exists_norm_driftStep_le hα hα1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (A * (1 + R) / (ε / 2))
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn j hj ω hω hU ↦ ?_⟩
  have h1 : (n₀ : ℝ) ≤ j := by exact_mod_cast ((le_max_left _ _).trans hn).trans hj
  have h2 : ‖driftStep G U n j ω‖ ≤ ε / 2 := by
    calc ‖driftStep G U n j ω‖ ≤ A * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) :=
          hA n ((le_max_right _ _).trans hn) j hj ω
      _ ≤ A * ((j : ℝ) + 1)⁻¹ * (1 + R) := by gcongr
      _ = A * (1 + R) / ((j : ℝ) + 1) := by ring
      _ ≤ ε / 2 := by
          rw [div_lt_iff₀ (half_pos hε)] at hn₀
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  rw [← driftStep_add_noiseStep G U n j ω]
  linarith [norm_add_le (driftStep G U n j ω) (noiseStep U n j ω)]

/-- The estimate for (22) in the manuscript, Markov's inequality: for every `ε > 0` the
probabilities `P(‖U_{j+1}‖ / √(j+1) > ε)` are bounded by the terms `C (j+1)^(-p/2)` of a convergent
series that does not depend on the row. -/
theorem exists_measureReal_noiseStep_gt_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧ ∀ n ≥ 1, ∀ j ≥ n,
      P.real {ω | ε < ‖noiseStep U n j ω‖} ≤ c j := by
  obtain ⟨p, hp, K, hK0, hK⟩ := h.noise_moment
  have hp0 : 0 < p := by linarith
  have hεp : 0 < ε ^ p := by positivity
  refine ⟨fun j ↦ (ε ^ p)⁻¹ * K * ((j : ℝ) + 1) ^ (-(p / 2)),
    (summable_add_one_rpow (by linarith)).mul_left _, fun j ↦ by positivity, fun n hn j hj ↦ ?_⟩
  have h1 : Integrable (fun ω ↦ ‖noiseStep U n j ω‖ ^ p) P := by
    simp_rw [norm_noiseStep_rpow]
    exact (hK n hn j hj).1.const_mul _
  have h2 : ∫ ω, ‖noiseStep U n j ω‖ ^ p ∂P ≤ ((j : ℝ) + 1) ^ (-(p / 2)) * K := by
    simp_rw [norm_noiseStep_rpow]
    rw [integral_const_mul]
    gcongr
    exact (hK n hn j hj).2
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg (noiseStep U n j ω)) p) h1 (ε ^ p)
  have h4 : P.real {ω | ε < ‖noiseStep U n j ω‖} ≤
      P.real {ω | ε ^ p ≤ ‖noiseStep U n j ω‖ ^ p} :=
    measureReal_mono fun ω hω ↦ Real.rpow_le_rpow hε.le (le_of_lt hω) hp0.le
  calc P.real {ω | ε < ‖noiseStep U n j ω‖}
      = (ε ^ p)⁻¹ * (ε ^ p * P.real {ω | ε < ‖noiseStep U n j ω‖}) := by
        rw [inv_mul_cancel_left₀ hεp.ne']
    _ ≤ (ε ^ p)⁻¹ * (((j : ℝ) + 1) ^ (-(p / 2)) * K) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 hεp.le).trans (h3.trans h2))
          (by positivity)
    _ = (ε ^ p)⁻¹ * K * ((j : ℝ) + 1) ^ (-(p / 2)) := by ring

/-- Lemma 2.5 of the manuscript in terms of `ε` and `η`. -/
theorem exists_measureReal_jump_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {T ε η : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, P.real {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧
      ε < ‖G n (j + 1) ω - G n j ω‖} ≤ η := by
  -- the event `A_n` in (20)
  obtain ⟨R, -, hR⟩ := h.exists_measureReal_max_le hα hα1 hT (half_pos hη)
  obtain ⟨n₁, hn₁, h₁⟩ := h.exists_forall_norm_increment_le hα hα1 R hε
  obtain ⟨c, hc, hc0, hcj⟩ := h.exists_measureReal_noiseStep_gt_le (half_pos hε)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add c).eventually (ge_mem_nhds (half_pos hη)))
  refine ⟨max n₁ n₂, hn₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hsub : {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧ ε < ‖G n (j + 1) ω - G n j ω‖} ⊆
      {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} ∪
        ⋃ j ∈ Finset.Ico n (lastIndex n T), {ω | ε / 2 < ‖noiseStep U n j ω‖} := by
    rintro ω ⟨j, hj, hjT, hω⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
      not_lt, Finset.mem_Ico, and_imp] at hcon
    have h2 : clock j - clock n ≤ T := by linarith [clock_mono j.le_succ]
    have h3 : j < lastIndex n T := (le_lastIndex_iff (hj.trans j.le_succ) hT).2 hjT
    exact absurd (h₁ n hn1 j hj ω (hcon.1 j hj h2) (hcon.2 j hj h3)) (not_le.2 hω)
  calc P.real {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧ ε < ‖G n (j + 1) ω - G n j ω‖}
      ≤ P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} +
          ∑ j ∈ Finset.Ico n (lastIndex n T), P.real {ω | ε / 2 < ‖noiseStep U n j ω‖} :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    _ ≤ η / 2 + ∑ j ∈ Finset.Ico n (lastIndex n T), c j := by
        refine add_le_add (hR n (hn₁.trans hn1)) (Finset.sum_le_sum fun j hj ↦ ?_)
        exact hcj n (hn₁.trans hn1) j (Finset.mem_Ico.1 hj).1
    _ ≤ η / 2 + η / 2 := by
        gcongr
        exact (sum_Ico_le_tsum_add hc hc0 n _).trans (hn₂ n ((le_max_right _ _).trans hn))
    _ = η := add_halves η

/-- **Lemma 2.5** of the manuscript: the largest increment `‖G_{j+1} - G_j‖` over the indices
`j ≥ n` with `t_{j+1} - t_n ≤ T` tends to zero in probability as `n → ∞`. These increments are the
jumps of the process `t ↦ G_{m(n,t)}` on the interval `[0, T]`. -/
theorem tendsto_small_jumps [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T ∧
      ε < ‖G n (j + 1) ω - G n j ω‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η', hη'0, hη'⟩ : ∃ η' > 0, ENNReal.ofReal η' ≤ η := by
    rcases eq_or_ne η ∞ with rfl | hη1
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' hη1, (ENNReal.ofReal_toReal hη1).le⟩
  obtain ⟨n₀, -, hn₀⟩ := h.exists_measureReal_jump_le hα hα1 hT hε hη'0
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [← ofReal_measureReal]
  exact (ENNReal.ofReal_le_ofReal (hn₀ n hn)).trans hη'

end DiffusionScheme

end RWSD
