module

public import RWSD.SDE.EulerMinorisation
public import RWSD.SDE.Transition
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-! # The transition semigroup: the minorisation condition

The transition semigroup `Q` of the limiting equation is the weak limit of the Euler scheme. The
minorisation condition for the Euler scheme is uniform in the number of steps, and it carries over
to the limit: for every `R` there are `κ > 0` and a probability measure `ν` such that
`Q_1(x, ·) ≥ κ ν` for all `x` with `‖x‖² ≤ R`; see `IsLimitSemigroup.exists_minorisation`. By the
portmanteau theorem the inequality carries over to closed sets, and hence to all measurable sets. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### Lower bounds for weak limits -/

section WeakLimits

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {μs : ℕ → Measure E}
  [∀ n, IsProbabilityMeasure (μs n)]

/-- Let `μ_n` converge weakly to `μ`, and let `ρ` be a finite measure. If `ρ(A) ≤ μ_n(A)` for all
`n` and all measurable sets `A`, then `ρ(A) ≤ μ(A)` for all measurable sets `A`. -/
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

/-! ### The transition semigroup -/

section Semigroup

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}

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
