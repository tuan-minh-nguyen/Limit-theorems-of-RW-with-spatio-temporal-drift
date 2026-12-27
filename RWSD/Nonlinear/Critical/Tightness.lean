module

public import RWSD.Nonlinear.Critical.Interpolation
public import RWSD.Nonlinear.Critical.Modulus

/-! # Tightness of the interpolated paths

This file contains Lemma 2.4 of the manuscript: the laws of the interpolated paths of a diffusion
scheme are tight. The manuscript considers the step processes `G_{m(n,t)}` in the Skorokhod space.
Since the largest jump tends to zero in probability, it is equivalent to consider the piecewise
linear interpolations in the space of continuous paths.

The modulus of continuity of the interpolated path is estimated by the modulus of continuity of the
sequence `(G_j)`, see `DiffusionScheme.exists_measureReal_modulus_le`, and by the largest
increment. -/

public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace RWSD

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

theorem measurable_path (h : DiffusionScheme P 𝓕 α Sig G U) (n : ℕ) : Measurable (path G n) :=
  RWSD.measurable_path fun _ hj ↦ h.measurable' hj

/-- If the increments with `t_{j+1} - t_n ≤ T + 1` are at most `ε / 3` and if `‖G_b - G_a‖ ≤ ε / 3`
whenever `t_b - t_a ≤ 2 δ`, then the interpolated path satisfies `‖W(s) - W(t)‖ ≤ ε` for
`|s - t| ≤ δ`. -/
theorem norm_path_sub_path_le {G : ℕ → ℕ → Ω → Vec d} {n : ℕ} {ω : Ω} {T : ℝ≥0} {δ ε : ℝ}
    (hn : ((n : ℝ) + 1)⁻¹ ≤ δ)
    (hjump : ∀ j ≥ n, clock (j + 1) - clock n ≤ T + 1 → ‖G n (j + 1) ω - G n j ω‖ ≤ ε / 3)
    (hmod : ∀ a b, n ≤ a → a ≤ b → clock b - clock n ≤ T → clock b - clock a ≤ 2 * δ →
      ‖G n b ω - G n a ω‖ ≤ ε / 3) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hδ : dist s t ≤ δ) :
    ‖path G n ω s - path G n ω t‖ ≤ ε := by
  set a := lastIndex n s with ha
  set b := lastIndex n t with hb
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hna : n ≤ a := le_lastIndex n s.2
  have hab : a ≤ b := lastIndex_mono n s.2 hst'
  have h1 : clock b - clock n ≤ t := clock_lastIndex_sub_le n t.2
  have h2 : (s : ℝ) < clock (a + 1) - clock n := lt_clock_lastIndex_succ_sub n s.2
  have h3 : ((a : ℝ) + 1)⁻¹ ≤ δ := by
    refine (inv_anti₀ (by positivity) ?_).trans hn
    have : (n : ℝ) ≤ a := by exact_mod_cast hna
    linarith
  have h4 : (t : ℝ) - s ≤ δ := by
    rw [NNReal.dist_eq, abs_sub_comm] at hδ
    exact (le_abs_self _).trans hδ
  have h5 : clock b - clock a ≤ 2 * δ := by
    rw [clock_succ] at h2
    linarith
  have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
  have h6 := hmod a b hna hab (h1.trans htT) h5
  -- the time of the next index is at most `T + 1`
  have hnext : ∀ j : ℕ, clock j - clock n ≤ T → clock (j + 1) - clock n ≤ T + 1 := fun j hj ↦ by
    have h7 : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    rw [clock_succ]
    linarith
  have h7 := (norm_path_sub_le G n s ω).trans
    (hjump a hna (hnext a ((clock_lastIndex_sub_le n s.2).trans (hst'.trans htT))))
  have h8 := (norm_path_sub_le G n t ω).trans
    (hjump b (hna.trans hab) (hnext b (h1.trans htT)))
  calc ‖path G n ω s - path G n ω t‖ = ‖(path G n ω s - G n a ω) - (G n b ω - G n a ω) -
        (path G n ω t - G n b ω)‖ := by
        congr 1
        abel
    _ ≤ ‖path G n ω s - G n a ω‖ + ‖G n b ω - G n a ω‖ + ‖path G n ω t - G n b ω‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ε := by linarith

/-- The moduli of continuity of the interpolated paths are small in probability, uniformly for large
`n`. -/
theorem exists_measureReal_path_mem_oscSet_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) (T : ℝ≥0) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) : ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      P.real {ω | path G n ω ∈ oscSet d T δ ε} ≤ η := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, n₁, hn₁, H₁⟩ := h.exists_measureReal_modulus_le hα hα1 T.2 hε3 (half_pos hη)
  obtain ⟨n₂, hn₂, H₂⟩ := h.exists_measureReal_jump_le hα hα1 (T := T + 1) (by positivity) hε3
    (half_pos hη)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (δ / 2)⁻¹
  refine ⟨δ / 2, by positivity, max n₁ (max n₂ n₃), hn₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have h2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have h3 : ((n : ℝ) + 1)⁻¹ ≤ δ / 2 := by
    refine inv_le_of_inv_le₀ (by positivity) (hn₃.le.trans ?_)
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    linarith
  have hsub : {ω | path G n ω ∈ oscSet d T (δ / 2) ε} ⊆
      {ω | ∃ a b, n ≤ a ∧ a ≤ b ∧ clock b - clock n ≤ T ∧ clock b - clock a ≤ δ ∧
        ε / 3 < ‖G n b ω - G n a ω‖} ∪
        {ω | ∃ j ≥ n, clock (j + 1) - clock n ≤ T + 1 ∧
          ε / 3 < ‖G n (j + 1) ω - G n j ω‖} := by
    intro ω hω
    obtain ⟨s, t, hs, ht, hst, hw⟩ := hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hc
    have hmod : ∀ a b, n ≤ a → a ≤ b → clock b - clock n ≤ T → clock b - clock a ≤ 2 * (δ / 2) →
        ‖G n b ω - G n a ω‖ ≤ ε / 3 := fun a b h4 h5 h6 h7 ↦ hc.1 a b h4 h5 h6 (by linarith)
    refine absurd hw (not_lt.2 ?_)
    rcases le_total s t with h4 | h4
    · exact norm_path_sub_path_le h3 (fun j hj hjT ↦ hc.2 j hj hjT) hmod h4 ht hst
    · rw [norm_sub_rev]
      exact norm_path_sub_path_le h3 (fun j hj hjT ↦ hc.2 j hj hjT) hmod h4 hs
        (by rwa [dist_comm])
  calc P.real {ω | path G n ω ∈ oscSet d T (δ / 2) ε}
      ≤ _ := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add (H₁ n h1) (H₂ n h2)
    _ = η := add_halves η

/-- `P(‖G_j‖ > R) ≤ η` for large `R`, uniformly in all rows. -/
theorem exists_measureReal_norm_gt_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {η : ℝ} (hη : 0 < η) : ∃ R > 0, ∀ n ≥ 1, ∀ j ≥ n, P.real {ω | R < ‖G n j ω‖} ≤ η := by
  obtain ⟨K, hK0, hK⟩ := h.moment
  refine ⟨√(K / η) + 1, by positivity, fun n hn j hj ↦ ?_⟩
  set R := √(K / η) + 1 with hR
  have hR0 : 0 < R := by positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖G n j ω‖)
    (hK n hn j hj).1 (R ^ 2)
  have h2 : K / η ≤ R ^ 2 := by
    calc K / η = √(K / η) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ R ^ 2 := by gcongr; linarith
  have h3 : P.real {ω | R < ‖G n j ω‖} ≤ P.real {ω | R ^ 2 ≤ ‖G n j ω‖ ^ 2} :=
    measureReal_mono fun ω hω ↦ pow_le_pow_left₀ hR0.le (le_of_lt hω) 2
  have h4 : R ^ 2 * P.real {ω | R < ‖G n j ω‖} ≤ K :=
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg R)).trans (h1.trans (hK n hn j hj).2)
  have h5 : K ≤ R ^ 2 * η := (div_le_iff₀ hη).1 h2
  exact le_of_mul_le_mul_left (h4.trans h5) (by positivity)

/-- **Lemma 2.4** of the manuscript: the laws of the interpolated paths of the rows `n ≥ 1` are
tight. -/
theorem isTight_path [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) : IsTightMeasureSet {μ | ∃ n ≥ 1, μ = P.map (path G n)} := by
  have hprob : ∀ k, IsProbabilityMeasure (P.map (path G (k + 1))) := fun k ↦
    Measure.isProbabilityMeasure_map (h.measurable_path _).aemeasurable
  have h1 : IsTightMeasureSet (Set.range fun k ↦ P.map (path G (k + 1))) := by
    refine isTightMeasureSet_range_of_oscSet (fun η hη ↦ ?_) fun T ε hε η hη ↦ ?_
    · obtain ⟨R, -, hR⟩ := h.exists_measureReal_norm_gt_le hη
      refine ⟨R, fun k ↦ ?_⟩
      have hc : Continuous fun w : C(ℝ≥0, Vec d) ↦ w 0 := continuous_eval_const 0
      have hm : MeasurableSet {w : C(ℝ≥0, Vec d) | R < ‖w 0‖} :=
        (isOpen_lt continuous_const hc.norm).measurableSet
      rw [map_measureReal_apply (h.measurable_path _) hm]
      refine le_trans (le_of_eq ?_) (hR (k + 1) (Nat.le_add_left 1 k) (k + 1) le_rfl)
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, path_zero]
    · obtain ⟨δ, hδ, n₀, -, hn₀⟩ := h.exists_measureReal_path_mem_oscSet_le hα hα1 T hε hη
      refine ⟨δ, hδ, eventually_atTop.2 ⟨n₀, fun k hk ↦ ?_⟩⟩
      rw [map_measureReal_apply (h.measurable_path _) (measurableSet_oscSet T δ ε)]
      exact hn₀ (k + 1) (by omega)
  refine h1.subset ?_
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨n - 1, by simp only [Nat.sub_add_cancel hn]⟩

end DiffusionScheme

end RWSD
