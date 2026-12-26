module

public import RWSD.Model
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Weakly convergent subsequences

A sequence of probability measures on `ℝ^d` with bounded second moments has a weakly convergent
subsequence, and the second moment of the limit satisfies the same bound. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

namespace RWSD

variable {d : ℕ}

/-- A sequence of probability measures with bounded second moments is tight. -/
theorem isTightMeasureSet_of_lintegral_sq_le {ρ : ℕ → Measure (Vec d)} {K : ℝ}
    (hK : ∀ n, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ n) ≤ ENNReal.ofReal K) :
    IsTightMeasureSet (Set.range ρ) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K * (r ^ 2)⁻¹)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ ↦ K * (r ^ 2)⁻¹) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.const_mul K
    rw [mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine iSup₂_le fun μ hμ ↦ ?_
  obtain ⟨n, rfl⟩ := hμ
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  calc ρ n {x | r < ‖x‖} ≤ ρ n {x | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} := by
        refine measure_mono fun x hx ↦ ?_
        have hx' : r < ‖x‖ := hx
        exact ENNReal.ofReal_le_ofReal (by gcongr)
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ n)) / ENNReal.ofReal (r ^ 2) :=
        meas_ge_le_lintegral_div (measurable_norm.pow_const 2).ennreal_ofReal.aemeasurable hr2
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K / ENNReal.ofReal (r ^ 2) := by gcongr; exact hK n
    _ = ENNReal.ofReal (K * (r ^ 2)⁻¹) := by
        rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          div_eq_mul_inv]

/-- A sequence of probability measures on `ℝ^d` with second moments at most `K` has a subsequence
that converges weakly to a probability measure whose second moment is at most `K`. -/
theorem exists_subseq_tendsto_of_lintegral_sq_le {ρ : ℕ → Measure (Vec d)}
    (hρ : ∀ n, IsProbabilityMeasure (ρ n)) {K : ℝ}
    (hK : ∀ n, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ n) ≤ ENNReal.ofReal K) :
    ∃ (θ : ℕ → ℕ) (ν : Measure (Vec d)), StrictMono θ ∧ IsProbabilityMeasure ν ∧
      (∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ x, f x ∂(ρ (θ k))) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν ≤ ENNReal.ofReal K := by
  set P : ℕ → ProbabilityMeasure (Vec d) := fun n ↦ ⟨ρ n, hρ n⟩ with hP
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure (Vec d)) : Measure (Vec d)) |
      μ ∈ Set.range P} := by
    refine (isTightMeasureSet_of_lintegral_sq_le hK).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨Q, -, θ, hθ, hQ⟩ := hc.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  refine ⟨θ, Q, hθ, inferInstance, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ, ?_⟩
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (Q : Measure (Vec d))) (μs := fun k ↦ ρ (θ k)) (f := fun x : Vec d ↦ ‖x‖ ^ 2)
    (continuous_norm.pow 2) (fun x ↦ sq_nonneg _) fun G hG ↦
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hG).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hK (θ k))

end RWSD
