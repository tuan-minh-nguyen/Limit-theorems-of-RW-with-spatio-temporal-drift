module

public import RWSD.Nonlinear.Critical.WeakSolution
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # The diffusion approximation

This file contains Lemma 2.7 of the manuscript. Let `(G n j)` be a diffusion scheme and suppose that
the starting points `G_n` converge in distribution to `ν` along a sequence of rows. Then along a
subsequence the interpolated processes converge weakly to a process `Y`, which is a weak solution of

`dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`.

In particular `G_m` converges in distribution to `Y_T` along this subsequence if `t_m - t_n → T`.

By Lemma 2.4 and Prokhorov's theorem there is a weakly convergent subsequence. Its limit solves the
martingale problem for the operator `ℒ`, and therefore the canonical process is a weak solution of
the equation. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- Suppose that the laws of the interpolated paths converge weakly to `Q` along the rows `φ k`. If
`t_{m_k} - t_{φ k} → T`, then `G_{m_k}` converges in distribution to `Y_T`. -/
theorem tendsto_integral_of_tendsto_pathLaw (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {Q : ProbabilityMeasure C(ℝ≥0, Vec d)}
    (hQ : Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q)) {T : ℝ≥0} {m : ℕ → ℕ}
    (hm : ∀ k, φ k ≤ m k)
    (hT : Tendsto (fun k ↦ clock (m k) - clock (φ k)) atTop (𝓝 (T : ℝ))) (f : Vec d →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ ω, f (G (φ k) (m k) ω) ∂P) atTop
      (𝓝 (∫ w, f (w T) ∂(Q : Measure C(ℝ≥0, Vec d)))) := by
  have hcT : Continuous fun w : C(ℝ≥0, Vec d) ↦ w T := continuous_eval_const T
  -- the interpolated paths at the time `T`
  have h1 : TendstoInDistribution (fun k ω ↦ path G (φ k) ω T) atTop
      (fun w : C(ℝ≥0, Vec d) ↦ w T) (fun _ ↦ P) (Q : Measure C(ℝ≥0, Vec d)) := by
    refine ⟨fun k ↦ (hcT.measurable.comp (h.measurable_path (φ k))).aemeasurable,
      hcT.aemeasurable, ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hQ
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
    have h2 := hQ (g.compContinuous ⟨fun w : C(ℝ≥0, Vec d) ↦ w T, hcT⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h2
    have h3 : ∀ k, ∫ w, g (w T) ∂(h.pathLaw (φ k) : Measure C(ℝ≥0, Vec d)) =
        ∫ ω, g (path G (φ k) ω T) ∂P := fun k ↦
      h.integral_pathLaw (φ k) (g.continuous.comp hcT).stronglyMeasurable
    simp only [h3] at h2
    change Tendsto (fun k ↦ ∫ x, g x ∂(P.map fun ω ↦ path G (φ k) ω T)) atTop
      (𝓝 (∫ x, g x ∂((Q : Measure C(ℝ≥0, Vec d)).map fun w ↦ w T)))
    rw [integral_map hcT.aemeasurable g.continuous.aestronglyMeasurable]
    refine h2.congr fun k ↦ ?_
    exact (integral_map (hcT.measurable.comp (h.measurable_path (φ k))).aemeasurable
      g.continuous.aestronglyMeasurable).symm
  -- the difference tends to zero in probability
  have h2 : TendstoInMeasure P
      ((fun k ω ↦ G (φ k) (m k) ω) - fun k ω ↦ path G (φ k) ω T) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨η', hη', hη'1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η := by
      rcases eq_or_ne η ∞ with rfl | h3
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h3, ENNReal.ofReal_toReal_le⟩
    obtain ⟨δ, hδ, n₀, -, hn₀⟩ := h.exists_measureReal_path_mem_oscSet_le hα hα1 (T + 1)
      (half_pos hε) hη'
    have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
    filter_upwards [hφ.eventually (eventually_ge_atTop n₀),
      hT.eventually (Metric.ball_mem_nhds _ hδ1)] with k hk1 hk2
    have hs0 : 0 ≤ clock (m k) - clock (φ k) := sub_nonneg.2 (clock_mono (hm k))
    set s : ℝ≥0 := ⟨clock (m k) - clock (φ k), hs0⟩ with hs
    rw [Real.dist_eq] at hk2
    have hsT : dist s T ≤ δ := by
      rw [NNReal.dist_eq]
      exact (hk2.trans_le (min_le_left _ _)).le
    have hs1 : s ≤ T + 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
      have h3 := (abs_lt.1 (hk2.trans_le (min_le_right _ _))).2
      change clock (m k) - clock (φ k) ≤ T + 1
      linarith
    have hsub : {ω | ε ≤ ‖((fun k ω ↦ G (φ k) (m k) ω) - fun k ω ↦ path G (φ k) ω T) k ω -
        (0 : Ω → Vec d) ω‖} ⊆ {ω | path G (φ k) ω ∈ oscSet d (T + 1) δ (ε / 2)} := by
      intro ω hω
      refine ⟨s, T, hs1, le_self_add, hsT, ?_⟩
      rw [path_clock G (hm k) (show (s : ℝ) = clock (m k) - clock (φ k) from rfl) ω]
      have h3 : ε ≤ ‖G (φ k) (m k) ω - path G (φ k) ω T‖ := by
        simpa using hω
      linarith
    calc P {ω | ε ≤ ‖((fun k ω ↦ G (φ k) (m k) ω) - fun k ω ↦ path G (φ k) ω T) k ω -
          (0 : Ω → Vec d) ω‖} ≤ P {ω | path G (φ k) ω ∈ oscSet d (T + 1) δ (ε / 2)} :=
          measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | path G (φ k) ω ∈ oscSet d (T + 1) δ (ε / 2)}) := by
          rw [ofReal_measureReal]
      _ ≤ η := (ENNReal.ofReal_le_ofReal (hn₀ (φ k) hk1)).trans hη'1
  have h3 := (tendstoInDistribution_of_tendstoInMeasure_sub (fun k ω ↦ G (φ k) (m k) ω) _ h1 h2
    fun k ↦ (h.measurable' (hm k)).aemeasurable).tendsto
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 f
  change Tendsto (fun k ↦ ∫ x, f x ∂(P.map fun ω ↦ G (φ k) (m k) ω)) atTop
    (𝓝 (∫ x, f x ∂((Q : Measure C(ℝ≥0, Vec d)).map fun w ↦ w T))) at h4
  rw [integral_map hcT.aemeasurable f.continuous.aestronglyMeasurable] at h4
  refine h4.congr fun k ↦ ?_
  exact integral_map (h.measurable' (hm k)).aemeasurable f.continuous.aestronglyMeasurable

/-- Along a sequence of rows that tends to infinity there is a subsequence such that the laws of the
interpolated paths converge weakly. -/
theorem exists_subseq_tendsto_pathLaw (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k, 1 ≤ φ (ψ k)) ∧ ∃ Q : ProbabilityMeasure C(ℝ≥0, Vec d),
      Tendsto (fun k ↦ h.pathLaw (φ (ψ k))) atTop (𝓝 Q) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hφ.eventually (eventually_ge_atTop 1))
  have hφ1 : ∀ k, 1 ≤ φ (k₀ + k) := fun k ↦ hk₀ _ (Nat.le_add_right k₀ k)
  have htight : IsTightMeasureSet
      (Set.range fun k ↦ (h.pathLaw (φ (k₀ + k)) : Measure C(ℝ≥0, Vec d))) := by
    refine (h.isTight_path hα hα1).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨φ (k₀ + k), hφ1 k, rfl⟩
  obtain ⟨ψ, hψ, Q, hQ⟩ := exists_subseq_tendsto_of_isTight htight
  exact ⟨fun k ↦ k₀ + ψ k, fun a b hab ↦ Nat.add_lt_add_left (hψ hab) k₀, fun k ↦ hφ1 (ψ k), Q, hQ⟩

/-- Suppose that the starting points `G_n` converge in distribution to `ν` and that the laws of the
interpolated paths converge weakly to `Q` along the rows `n = φ k`. Then the canonical process is a
weak solution of the equation under `Q`, and its initial law is `ν`. -/
theorem isWeakSolution_of_tendsto_pathLaw (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) (hSig : Sig.PosDef) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ k, 1 ≤ φ k) {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    {Q : ProbabilityMeasure C(ℝ≥0, Vec d)}
    (hQ : Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q)) :
    IsWeakSolution (Q : Measure C(ℝ≥0, Vec d)) (pathFiltration d) (limitDrift α) (sqrtMatrix Sig)
      (fun (t : ℝ≥0) (w : C(ℝ≥0, Vec d)) ↦ w t) (limitNoise α Sig) ∧
      (Q : Measure C(ℝ≥0, Vec d)).map (fun w ↦ w 0) = ν := by
  obtain ⟨K, hK0, hK⟩ := h.exists_lintegral_sq_le_of_tendsto hφ1 hQ
  have hmart := h.isMartingaleSolution_of_tendsto hα hα1 hφ hφ1 hQ
  refine ⟨hmart.isWeakSolution hα hα1 hSig hK0 hK, ?_⟩
  -- the law of the starting point
  have hc0 : Continuous fun w : C(ℝ≥0, Vec d) ↦ w 0 := continuous_eval_const 0
  have hprob : IsProbabilityMeasure ((Q : Measure C(ℝ≥0, Vec d)).map fun w ↦ w 0) :=
    Measure.isProbabilityMeasure_map hc0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map hc0.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (h.tendsto_integral_of_tendsto_pathLaw hα hα1 hφ hQ
    (m := φ) (T := 0) (fun _ ↦ le_rfl) ?_ f) (hν f)
  simp only [sub_self, NNReal.coe_zero]
  exact tendsto_const_nhds

end DiffusionScheme

/-- **Lemma 2.7** of the manuscript, along a subsequence. Suppose that `G_n` converges in
distribution to `ν` along the rows `n = φ k`. Then there are a subsequence and a weak solution
`(Y, B)` of the equation `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν` such that
along this subsequence `G_m` converges in distribution to `Y_T` whenever `t_m - t_n → T`. -/
theorem DiffusionScheme.exists_weakSolution {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {G U : ℕ → ℕ → Ω → Vec d}
    (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω')
      (ℱ' : Filtration ℝ≥0 mΩ') (Y B : ℝ≥0 → Ω' → Vec d), IsProbabilityMeasure P' ∧
      IsWeakSolution P' ℱ' (limitDrift α) (sqrtMatrix Sig) Y B ∧ P'.map (Y 0) = ν ∧
      ∀ (T : ℝ≥0) (m : ℕ → ℕ), (∀ k, φ (ψ k) ≤ m k) →
        Tendsto (fun k ↦ clock (m k) - clock (φ (ψ k))) atTop (𝓝 T) →
        ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ (ψ k)) (m k) ω) ∂P) atTop
          (𝓝 (∫ ω, f (Y T ω) ∂P')) := by
  obtain ⟨ψ, hψ, hφ1, Q, hQ⟩ := h.exists_subseq_tendsto_pathLaw hα hα1 hφ
  have hφψ : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := hφ.comp hψ.tendsto_atTop
  obtain ⟨hsol, h0⟩ := h.isWeakSolution_of_tendsto_pathLaw hα hα1 hSig hφψ hφ1
    (fun f ↦ (hν f).comp hψ.tendsto_atTop) hQ
  exact ⟨ψ, hψ, C(ℝ≥0, Vec d), instMeasurableSpacePath, Q, pathFiltration d, fun t w ↦ w t,
    limitNoise α Sig, inferInstance, hsol, h0,
    fun T m hm hT f ↦ h.tendsto_integral_of_tendsto_pathLaw hα hα1 hφψ hQ hm hT f⟩

end RWSD
