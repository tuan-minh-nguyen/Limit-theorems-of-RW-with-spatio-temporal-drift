module

public import RWSD.SDE.EulerMinorisation
public import RWSD.SDE.Transition
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-! # The transition semigroup: second moments and small sets

The transition semigroup `Q` of the limiting equation is the weak limit of the Euler scheme. Two
estimates for the Euler scheme, which are uniform in the number of steps, carry over to the limit.

* `IsLimitSemigroup.exists_lintegral_norm_sq_le`: the Lyapunov estimate
  `∫ ‖y‖² Q_t(x, dy) ≤ e^(-ct) ‖x‖² + K`. The integral of a nonnegative continuous function is lower
  semicontinuous with respect to weak convergence.
* `IsLimitSemigroup.exists_minorisation`: the minorisation condition `Q_1(x, ·) ≥ κ ν` for all `x` in
  a given ball. By the portmanteau theorem the inequality carries over to closed sets, and hence to
  all measurable sets. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### Two properties of weak limits -/

section WeakLimits

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {μs : ℕ → Measure E}
  [∀ n, IsProbabilityMeasure (μs n)]

/-- Let `μ_n` converge weakly to `μ`, and let `f ≥ 0` be continuous. If `∫ f dμ_n ≤ c` for all large
`n`, then `∫ f dμ ≤ c`. -/
theorem lintegral_ofReal_le_of_forall_tendsto_integral
    (hμ : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(μs n)) atTop (𝓝 (∫ y, f y ∂μ)))
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) {c : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal (f y) ∂(μs n) ≤ c) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ c := by
  have hμ' : Tendsto (β := ProbabilityMeasure E) (fun n ↦ ⟨μs n, inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hμ
  exact (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ' hG).trans
      (liminf_le_of_frequently_le' h.frequently)

/-- Let `μ_n` converge weakly to `μ`, and let `ρ` be a finite measure. If `ρ(A) ≤ μ_n(A)` for all `n`
and all measurable sets `A`, then `ρ(A) ≤ μ(A)` for all measurable sets `A`. -/
theorem le_measure_of_forall_tendsto_integral
    (hμ : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(μs n)) atTop (𝓝 (∫ y, f y ∂μ)))
    {ρ : Measure E} [IsFiniteMeasure ρ] (h : ∀ n, ∀ A, MeasurableSet A → ρ A ≤ μs n A) {A : Set E}
    (hA : MeasurableSet A) : ρ A ≤ μ A := by
  have hμ' : Tendsto (β := ProbabilityMeasure E) (fun n ↦ ⟨μs n, inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hμ
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ρ A)]
  refine iSup_le fun F ↦ iSup₂_le fun hFA hF ↦ ?_
  calc ρ F ≤ limsup (fun n ↦ μs n F) atTop :=
        le_limsup_of_frequently_le' (Frequently.of_forall fun n ↦ h n F hF.measurableSet)
    _ ≤ μ F := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ' hF
    _ ≤ μ A := measure_mono hFA

end WeakLimits

/-! ### Estimates for the transition semigroup -/

section Semigroup

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}

/-- **The Lyapunov estimate** for the transition semigroup: there are `c > 0` and `K ≥ 0` such that
`∫ ‖y‖² Q_t(x, dy) ≤ e^(-ct) ‖x‖² + K` for all `t > 0` and all `x`. -/
theorem IsLimitSemigroup.exists_lintegral_norm_sq_le (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (hQ : IsLimitSemigroup α Sig Q) :
    ∃ c > 0, ∃ K ≥ 0, ∀ t : ℝ≥0, 0 < t → ∀ x : Vec d,
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(Q t x) ≤
        ENNReal.ofReal (Real.exp (-(c * t)) * ‖x‖ ^ 2 + K) := by
  obtain ⟨c, hc, K, hK, h₀, hh₀, h⟩ := exists_lintegral_eulerKernel_pow_le hα hα1 Sig hSig
  refine ⟨c, hc, K, hK, fun t ht x ↦ ?_⟩
  have := hQ.isMarkovKernel t
  refine lintegral_ofReal_le_of_forall_tendsto_integral (hQ.tendsto_euler t x) (by fun_prop)
    (fun y ↦ sq_nonneg _) ?_
  have h1 : Tendsto (fun N : ℕ ↦ (t : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (ge_mem_nhds hh₀)] with N hN
  have h2 : c * ((t : ℝ) / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = c * t := by
    push_cast
    field_simp
  have h3 := h _ (by positivity) hN (N + 1) x
  rwa [h2] at h3

/-- **The minorisation condition** for the kernel `Q_1`: for every `R` there are `κ > 0` and a
probability measure `ν` such that `Q_1(x, A) ≥ κ ν(A)` for all measurable sets `A` and all `x` with
`‖x‖² ≤ R`. -/
theorem IsLimitSemigroup.exists_minorisation (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (hQ : IsLimitSemigroup α Sig Q) (R : ℝ) :
    ∃ (κ : ℝ) (ν : Measure (Vec d)), 0 < κ ∧ IsProbabilityMeasure ν ∧
      ∀ x : Vec d, ‖x‖ ^ 2 ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal κ * ν A ≤ Q 1 x A := by
  obtain ⟨κ, ν, hκ, hν, h⟩ := exists_eulerKernel_minorisation hα hα1 hSig R
  have := hQ.isMarkovKernel 1
  have hfin : IsFiniteMeasure (ENNReal.ofReal κ • ν) := Measure.smul_finite ν ENNReal.ofReal_ne_top
  refine ⟨κ, ν, hκ, hν, fun x hx A hA ↦ ?_⟩
  have h1 := le_measure_of_forall_tendsto_integral (hQ.tendsto_euler 1 x)
    (ρ := ENNReal.ofReal κ • ν) (fun N B hB ↦ by simpa using h N x hx B hB) hA
  simpa using h1

end Semigroup

end RWSD
