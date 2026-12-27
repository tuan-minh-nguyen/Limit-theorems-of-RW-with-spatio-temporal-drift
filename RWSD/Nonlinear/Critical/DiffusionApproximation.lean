module

public import RWSD.Nonlinear.Critical.WeakSolution
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # The diffusion approximation

This file contains the first part of the proof of Lemma 2.7 of the manuscript. Let `(G n j)` be a
diffusion scheme and suppose that the starting points `G_n` converge in distribution to `ν` along a
sequence of rows. Then along a subsequence the interpolated processes converge weakly to a process
`Y`, which is a weak solution of

`dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`.

By Lemma 2.4 and Prokhorov's theorem there is a weakly convergent subsequence. Its limit solves the
martingale problem for the operator `ℒ`, and therefore the canonical process is a weak solution of
the equation. Lemma 2.2 is not used here; for a scheme with Gaussian noise this argument gives the
existence of the weak solutions. The uniqueness of the limit and the convergence of the whole
sequence are proved in `RWSD.Nonlinear.PathConvergence`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- Suppose that the laws of the interpolated paths converge weakly to `Q` along the rows `φ k`. Then
the starting points `G_n`, `n = φ k`, converge in distribution to `Y_0`. -/
theorem tendsto_integral_start_of_tendsto_pathLaw (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ}
    {Q : ProbabilityMeasure C(ℝ≥0, Vec d)} (hQ : Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q))
    (f : Vec d →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop
      (𝓝 (∫ w, f (w 0) ∂(Q : Measure C(ℝ≥0, Vec d)))) := by
  have hc0 : Continuous fun w : C(ℝ≥0, Vec d) ↦ w 0 := continuous_eval_const 0
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ
    (f.compContinuous ⟨fun w : C(ℝ≥0, Vec d) ↦ w 0, hc0⟩)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
  refine h1.congr fun k ↦ ?_
  refine (h.integral_pathLaw (φ k) (f.continuous.comp hc0).stronglyMeasurable).trans ?_
  simp only [Function.comp_apply, path_zero]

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
  exact tendsto_nhds_unique (h.tendsto_integral_start_of_tendsto_pathLaw hQ f) (hν f)

end DiffusionScheme

/-- Suppose that `G_n` converges in distribution to `ν` along the rows `n = φ k`. Then the equation
`dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` has a weak solution with `Y_0 ∼ ν`. -/
theorem DiffusionScheme.hasWeakSolution {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {G U : ℕ → ℕ → Ω → Vec d}
    (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (φ k) (φ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν))) :
    HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν := by
  obtain ⟨ψ, hψ, hφ1, Q, hQ⟩ := h.exists_subseq_tendsto_pathLaw hα hα1 hφ
  obtain ⟨hsol, h0⟩ := h.isWeakSolution_of_tendsto_pathLaw hα hα1 hSig
    (hφ.comp hψ.tendsto_atTop) hφ1 (fun f ↦ (hν f).comp hψ.tendsto_atTop) hQ
  exact ⟨C(ℝ≥0, Vec d), instMeasurableSpacePath, Q, pathFiltration d, fun t w ↦ w t,
    limitNoise α Sig, inferInstance, hsol, h0⟩

end RWSD
