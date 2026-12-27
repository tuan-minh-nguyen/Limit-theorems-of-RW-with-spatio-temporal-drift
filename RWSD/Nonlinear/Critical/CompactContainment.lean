module

public import RWSD.Nonlinear.Critical.StoppingTimes

/-! # Condition (i) of Aldous' criterion

This file contains the first part of the proof of Lemma 2.4 of the manuscript: the maximum of
`‖G_j‖` over the indices `j ≥ n` with `t_j - t_n ≤ T` is bounded in probability, uniformly in `n`.
The estimate is also used in the proofs of condition (ii) and of Lemma 2.5: we choose `R` such that
the event `A_n = {‖G_j‖ ≤ R for all j ≥ n with t_j - t_n ≤ T}` has a probability close to one. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}

namespace DiffusionScheme

variable {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}
  {G U : ℕ → ℕ → Ω → Vec d}

/-- The iterated recursion: `G_l = G_n + ∑_{n ≤ j < l} a_j + ∑_{n ≤ j < l} b_j`, where `a_j` is the
drift part and `b_j` is the martingale part of the increment `G_{j+1} - G_j`. -/
theorem eq_add_sum_driftStep_add_sum_noiseStep (G U : ℕ → ℕ → Ω → Vec d) {n l : ℕ} (hl : n ≤ l)
    (ω : Ω) : G n l ω = G n n ω + ∑ j ∈ Finset.Ico n l, driftStep G U n j ω +
      ∑ j ∈ Finset.Ico n l, noiseStep U n j ω := by
  have h1 : ∀ j, driftStep G U n j ω + noiseStep U n j ω = G n (j + 1) ω - G n j ω := fun j ↦
    driftStep_add_noiseStep G U n j ω
  rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ h1 j,
    Finset.sum_Ico_sub (fun j ↦ G n j ω) hl, add_sub_cancel]

/-- The drift part: `𝔼 ∑_{n ≤ j < m(n,T)} ‖a_j‖ ≤ C T`. -/
theorem exists_integral_sum_norm_driftStep_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ T : ℝ, 0 ≤ T →
      Integrable (fun ω ↦ ∑ j ∈ Finset.Ico n (lastIndex n T), ‖driftStep G U n j ω‖) P ∧
      ∫ ω, ∑ j ∈ Finset.Ico n (lastIndex n T), ‖driftStep G U n j ω‖ ∂P ≤ C * T := by
  obtain ⟨A, hA0, hA⟩ := h.exists_norm_driftStep_le hα hα1
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_one_add_norm_sq_le
  refine ⟨A * K, by positivity, fun n hn T hT ↦ ?_⟩
  have hi : ∀ j ∈ Finset.Ico n (lastIndex n T), Integrable (fun ω ↦ ‖driftStep G U n j ω‖) P :=
    fun j hj ↦ ((h.memLp_two_driftStep hn (Finset.mem_Ico.1 hj).1).integrable one_le_two).norm
  -- `𝔼‖a_j‖ ≤ A K / (j+1)`
  have hle : ∀ j ∈ Finset.Ico n (lastIndex n T),
      ∫ ω, ‖driftStep G U n j ω‖ ∂P ≤ A * K * ((j : ℝ) + 1)⁻¹ := fun j hj ↦ by
    have hj1 := (Finset.mem_Ico.1 hj).1
    calc ∫ ω, ‖driftStep G U n j ω‖ ∂P
        ≤ ∫ ω, A * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) ^ 2 ∂P := by
          refine integral_mono (hi j hj) ((h.integrable_one_add_norm_sq hn hj1).const_mul _)
            fun ω ↦ (hA n hn j hj1 ω).trans ?_
          gcongr
          exact le_self_pow₀ (by linarith [norm_nonneg (G n j ω)]) two_ne_zero
      _ = A * ((j : ℝ) + 1)⁻¹ * ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ A * ((j : ℝ) + 1)⁻¹ * K := by
          gcongr
          exact hK n hn j hj1
      _ = A * K * ((j : ℝ) + 1)⁻¹ := by ring
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc _ ≤ ∑ j ∈ Finset.Ico n (lastIndex n T), A * K * ((j : ℝ) + 1)⁻¹ := Finset.sum_le_sum hle
    _ = A * K * ∑ j ∈ Finset.Ico n (lastIndex n T), ((j : ℝ) + 1)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ A * K * T := by
        gcongr
        exact sum_Ico_lastIndex_le n hT

/-- **Condition (i) of Aldous' criterion** in the proof of Lemma 2.4 of the manuscript: for all `T`
and `η` there is `R` such that `P(max ‖G_j‖ > R) ≤ η` for all `n ≥ 1`, where the maximum is taken
over the indices `j ≥ n` with `t_j - t_n ≤ T`. By the recursion the maximum is at most the sum of
`‖G_n‖`, of the norms of the drift terms and of the maximum of the martingale, which is estimated by
Doob's inequality. -/
theorem exists_measureReal_max_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ R > 0, ∀ n ≥ 1,
      P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} ≤ η := by
  obtain ⟨K, hK0, hK⟩ := h.moment
  obtain ⟨C, hC0, hC⟩ := h.exists_integral_sum_norm_driftStep_le hα hα1
  obtain ⟨L, hL0, hL⟩ := h.exists_integral_noiseStep_sq_le
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, K / (R / 3) ^ 2 + C * T / (R / 3) + L * T / (R / 3) ^ 2 < η := by
    have h0 : Tendsto (fun R : ℝ ↦ R / 3) atTop atTop := tendsto_id.atTop_div_const three_pos
    have h1 : Tendsto (fun R : ℝ ↦ (R / 3) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp h0
    have h2 : Tendsto (fun R : ℝ ↦ K / (R / 3) ^ 2 + C * T / (R / 3) + L * T / (R / 3) ^ 2) atTop
        (𝓝 0) := by
      simpa using ((h1.const_div_atTop K).add (h0.const_div_atTop (C * T))).add
        (h1.const_div_atTop (L * T))
    obtain ⟨R, h3, h4⟩ := ((h2.eventually (gt_mem_nhds hη)).and (eventually_gt_atTop 0)).exists
    exact ⟨R, h4, h3⟩
  refine ⟨R, hR0, fun n hn ↦ le_trans ?_ hR.le⟩
  have hR3 : 0 < R / 3 := by positivity
  set N := lastIndex n T with hN
  -- the starting point, by Chebyshev's inequality
  have h1 : P.real {ω | R / 3 ≤ ‖G n n ω‖} ≤ K / (R / 3) ^ 2 := by
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖G n n ω‖)
      (hK n hn n le_rfl).1 ((R / 3) ^ 2)
    have h3 : {ω | R / 3 ≤ ‖G n n ω‖} = {ω | (R / 3) ^ 2 ≤ ‖G n n ω‖ ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact (pow_le_pow_iff_left₀ hR3.le (norm_nonneg _) two_ne_zero).symm
    rw [h3, le_div_iff₀ (by positivity), mul_comm]
    exact h2.trans (hK n hn n le_rfl).2
  -- the drift terms, by Markov's inequality
  have h2 : P.real {ω | R / 3 ≤ ∑ j ∈ Finset.Ico n N, ‖driftStep G U n j ω‖} ≤
      C * T / (R / 3) := by
    obtain ⟨h3, h4⟩ := hC n hn T hT
    have h5 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦
      Finset.sum_nonneg fun j _ ↦ norm_nonneg (driftStep G U n j ω)) h3 (R / 3)
    rw [le_div_iff₀ hR3, mul_comm]
    exact h5.trans h4
  -- the martingale, by Doob's inequality
  have h3 : P.real {ω | ∃ l ≤ N, R / 3 ≤ ‖∑ j ∈ Finset.Ico n l, noiseStep U n j ω‖} ≤
      L * T / (R / 3) ^ 2 := by
    refine (measureReal_max_norm_sum_Ico_le (𝓕 n) (fun j hj ↦ h.measurable_noiseStep hj)
      (fun j hj ↦ h.memLp_two_noiseStep hn hj) (fun j hj ↦ h.condExp_noiseStep hn hj)
      (le_lastIndex n hT) hR3).trans ?_
    gcongr
    calc _ ≤ ∑ j ∈ Finset.Ico n N, L * ((j : ℝ) + 1)⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ hL n hn j (Finset.mem_Ico.1 hj).1
      _ = L * ∑ j ∈ Finset.Ico n N, ((j : ℝ) + 1)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ L * T := by
          gcongr
          exact sum_Ico_lastIndex_le n hT
  have h4 : {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖} ⊆
      ({ω | R / 3 ≤ ‖G n n ω‖} ∪ {ω | R / 3 ≤ ∑ j ∈ Finset.Ico n N, ‖driftStep G U n j ω‖}) ∪
        {ω | ∃ l ≤ N, R / 3 ≤ ‖∑ j ∈ Finset.Ico n l, noiseStep U n j ω‖} := by
    rintro ω ⟨l, hl, hlT, hlR⟩
    have hlN : l ≤ N := (le_lastIndex_iff hl hT).2 hlT
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hc
    have h5 : ‖∑ j ∈ Finset.Ico n l, driftStep G U n j ω‖ ≤
        ∑ j ∈ Finset.Ico n N, ‖driftStep G U n j ω‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right hlN) fun _ _ _ ↦ norm_nonneg _)
    rw [eq_add_sum_driftStep_add_sum_noiseStep G U hl ω] at hlR
    have h6 := norm_add₃_le (a := G n n ω) (b := ∑ j ∈ Finset.Ico n l, driftStep G U n j ω)
      (c := ∑ j ∈ Finset.Ico n l, noiseStep U n j ω)
    linarith [hc.1.1, hc.1.2, hc.2 l hlN]
  calc P.real {ω | ∃ j ≥ n, clock j - clock n ≤ T ∧ R < ‖G n j ω‖}
      ≤ P.real {ω | R / 3 ≤ ‖G n n ω‖} +
          P.real {ω | R / 3 ≤ ∑ j ∈ Finset.Ico n N, ‖driftStep G U n j ω‖} +
          P.real {ω | ∃ l ≤ N, R / 3 ≤ ‖∑ j ∈ Finset.Ico n l, noiseStep U n j ω‖} :=
        (measureReal_mono h4).trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl))
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

end DiffusionScheme

end RWSD
