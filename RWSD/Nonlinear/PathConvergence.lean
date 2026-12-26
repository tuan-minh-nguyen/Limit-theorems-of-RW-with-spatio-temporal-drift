module

public import RWSD.Nonlinear.LimitEquation

/-! # Weak convergence on the path space

This file completes Lemma 2.7 of the manuscript. Let `(G n j)` be a diffusion scheme, and suppose
that the starting points `G_n` converge in distribution to `ν` along the rows `n = φ k`. Then the
laws of the interpolated paths converge weakly on the space `C([0, ∞), ℝ^d)` to the law of the weak
solution of `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`.

By tightness every subsequence has a further subsequence along which the laws converge to the law of
such a solution, and this law is unique. For the uniqueness on the path space we use that a
probability measure on `C([0, ∞), ℝ^d)` is determined by its finite-dimensional distributions: every
path is the limit of its piecewise linear approximations with the nodes `t_j - t_n`, `j ≥ n`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### Measures on the path space -/

/-- The piecewise linear path that has the same values as `x` at the times `t_j - t_n`, `j ≥ n`. -/
noncomputable def approxPath (n : ℕ) (x : ℝ≥0 → Vec d) : C(ℝ≥0, Vec d) :=
  interpolate n fun i ↦ x (clock (n + i) - clock n).toNNReal

theorem measurable_approxPath (n : ℕ) :
    Measurable (approxPath n : (ℝ≥0 → Vec d) → C(ℝ≥0, Vec d)) :=
  (continuous_interpolate n).measurable.comp
    (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

/-- The piecewise linear approximations of a continuous path converge to the path, uniformly on
bounded intervals. -/
theorem tendsto_approxPath (w : C(ℝ≥0, Vec d)) :
    Tendsto (fun n ↦ approxPath n w) atTop (𝓝 w) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨T, hT⟩ := hK.bddAbove
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous
    w.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
  filter_upwards [eventually_ge_atTop N] with n hn s hs
  -- the path as an array with one row for every `n`
  set G : ℕ → ℕ → C(ℝ≥0, Vec d) → Vec d := fun n j w ↦ w (clock j - clock n).toNNReal with hG
  set m := lastIndex n s with hm
  have hnm : n ≤ m := le_lastIndex n s.2
  have hstep : ((m : ℝ) + 1)⁻¹ < min δ 1 := by
    refine lt_of_le_of_lt ?_ hN
    rw [one_div]
    gcongr
    exact_mod_cast hn.trans hnm
  have ha0 : 0 ≤ clock m - clock n := sub_nonneg.2 (clock_mono hnm)
  have ha : clock m - clock n ≤ s := clock_lastIndex_sub_le n s.2
  have hb : (s : ℝ) < clock (m + 1) - clock n := lt_clock_lastIndex_succ_sub n s.2
  have hab : clock (m + 1) = clock m + ((m : ℝ) + 1)⁻¹ := clock_succ m
  have hsT : (s : ℝ) ≤ T := by exact_mod_cast hT hs
  have h2 : ∀ r : ℝ, 0 ≤ r → |r - (clock m - clock n)| < min δ 1 →
      dist (w r.toNNReal) (w (clock m - clock n).toNNReal) < ε / 2 := by
    intro r hr0 hr
    have h3 : r ≤ T + 1 := by
      have := (abs_lt.1 (hr.trans_le (min_le_right _ _))).2
      linarith
    refine h1 _ ⟨zero_le, ?_⟩ _ ⟨zero_le, ?_⟩ ?_
    · rw [Real.toNNReal_le_iff_le_coe]
      exact_mod_cast h3
    · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_add, NNReal.coe_one]
      linarith
    · rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ ha0]
      exact hr.trans_le (min_le_left _ _)
  have h4 : approxPath n w = path G n w := by
    simp only [approxPath, path, hG]
  have h5 : dist (w s) (w (clock m - clock n).toNNReal) < ε / 2 := by
    have h6 := h2 s s.2 (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [Real.toNNReal_coe] at h6
  have h7 : dist (w (clock (m + 1) - clock n).toNNReal) (w (clock m - clock n).toNNReal) < ε / 2 :=
    h2 _ (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [h4, dist_comm]
  calc dist (path G n w s) (w s)
      ≤ dist (path G n w s) (w (clock m - clock n).toNNReal) +
          dist (w (clock m - clock n).toNNReal) (w s) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ (by rwa [dist_comm] at h5)
        refine lt_of_le_of_lt ?_ h7
        rw [dist_eq_norm, dist_eq_norm]
        exact norm_path_sub_le G n s w
    _ = ε := add_halves ε

/-- A probability measure on the space of continuous paths is determined by the law of the values
`(w(t))_{t ≥ 0}` on the product space, that is, by its finite-dimensional distributions. -/
theorem ext_of_map_coe_eq {Q Q' : Measure C(ℝ≥0, Vec d)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q']
    (h : Q.map (fun w (t : ℝ≥0) ↦ w t) = Q'.map (fun w (t : ℝ≥0) ↦ w t)) : Q = Q' := by
  have hm : Measurable fun (w : C(ℝ≥0, Vec d)) (t : ℝ≥0) ↦ w t :=
    measurable_pi_lambda _ fun t ↦ (continuous_eval_const t).measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have h1 : ∀ (R : Measure C(ℝ≥0, Vec d)) [IsProbabilityMeasure R],
      Tendsto (fun n ↦ ∫ x, f (approxPath n x) ∂(R.map fun w (t : ℝ≥0) ↦ w t)) atTop
        (𝓝 (∫ w, f w ∂R)) := by
    intro R _
    have h2 : ∀ n, ∫ x, f (approxPath n x) ∂(R.map fun w (t : ℝ≥0) ↦ w t) =
        ∫ w, f (approxPath n w) ∂R := fun n ↦
      integral_map hm.aemeasurable
        (f.continuous.measurable.comp (measurable_approxPath n)).aestronglyMeasurable
    simp only [h2]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun w ↦ f.norm_coe_le_norm _)
      (ae_of_all _ fun w ↦ (f.continuous.tendsto w).comp (tendsto_approxPath w))
    exact (f.continuous.measurable.comp
      ((measurable_approxPath n).comp hm)).aestronglyMeasurable
  refine tendsto_nhds_unique (h1 Q) ?_
  rw [h]
  exact h1 Q'

/-! ### Lemma 2.7 -/

/-- **Lemma 2.7** of the manuscript. Suppose that `G_n` converges in distribution to `ν` along the
rows `n = φ k`. Then the laws of the interpolated paths of these rows converge weakly on the path
space `C([0, ∞), ℝ^d)`. Under the limit `Q` the canonical process `Y_t(w) = w(t)` is a weak solution
of the equation `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`. -/
theorem DiffusionScheme.exists_tendsto_pathLaw [NeZero d] {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {G U : ℕ → ℕ → Ω → Vec d}
    (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ Q : ProbabilityMeasure C(ℝ≥0, Vec d),
      IsWeakSolution (Q : Measure C(ℝ≥0, Vec d)) (pathFiltration d) (limitDrift α)
        (sqrtMatrix Sig) (fun (t : ℝ≥0) (w : C(ℝ≥0, Vec d)) ↦ w t) (limitNoise α Sig) ∧
      (Q : Measure C(ℝ≥0, Vec d)).map (fun w ↦ w 0) = ν ∧
      Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q) := by
  obtain ⟨ψ, hψ, hφ1, Q, hQ⟩ := h.exists_subseq_tendsto_pathLaw hα hα1 hφ
  obtain ⟨hsol, h0⟩ := h.isWeakSolution_of_tendsto_pathLaw hα hα1 hSig
    (hφ.comp hψ.tendsto_atTop) hφ1 (fun f ↦ (hν f).comp hψ.tendsto_atTop) hQ
  refine ⟨Q, hsol, h0, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨ψ', hψ', hφ1', Q', hQ'⟩ := h.exists_subseq_tendsto_pathLaw hα hα1 (hφ.comp hns)
  obtain ⟨hsol', h0'⟩ := h.isWeakSolution_of_tendsto_pathLaw hα hα1 hSig
    ((hφ.comp hns).comp hψ'.tendsto_atTop) hφ1'
    (fun f ↦ (hν f).comp (hns.comp hψ'.tendsto_atTop)) hQ'
  have hQ1 : IsProbabilityMeasure (Q : Measure C(ℝ≥0, Vec d)) := inferInstance
  have hQ2 : IsProbabilityMeasure (Q' : Measure C(ℝ≥0, Vec d)) := inferInstance
  have h1 : (Q' : Measure C(ℝ≥0, Vec d)) = Q := ext_of_map_coe_eq
    (hsol'.map_eq_of_limitDrift hα hα1 hSig hsol (h0'.trans h0.symm))
  have h2 : Q' = Q := Subtype.ext h1
  exact ⟨ψ', h2 ▸ hQ'⟩

end RWSD
