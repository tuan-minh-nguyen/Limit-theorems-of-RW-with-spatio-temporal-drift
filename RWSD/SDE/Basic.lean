module

public import RWSD.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

/-! # Stochastic differential equations with additive noise

The limit in Theorem 1.1(b) of the manuscript is the stationary distribution of the stochastic
differential equation

`dX_t = b(X_t) dt + σ dB_t`

with a constant matrix `σ`. Since `σ` is constant, no stochastic integral is needed: a weak solution
is a continuous adapted process `X` together with a Brownian motion `B` such that almost surely
`X_t = X_0 + ∫_0^t b(X_s) ds + σ B_t` for all `t ≥ 0`.

* `IsBrownianMotion P ℱ B`: the process `B` is a standard Brownian motion in `ℝ^d` with respect to
  the filtration `ℱ`.
* `IsWeakSolution P ℱ b σ X B`: the pair `(X, B)` is a weak solution.
* `HasWeakSolution b σ ν`: there is a weak solution with the initial law `ν`.
* `IsStationaryDistribution b σ π`: there is a weak solution such that `X_t` has the law `π` for all
  `t ≥ 0`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RWSD

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- The process `B` is a standard Brownian motion in `ℝ^d` with respect to the filtration `ℱ`: it is
adapted, has almost surely continuous paths, starts at `0`, and for `s ≤ t` the increment
`B_t - B_s` is independent of `ℱ_s` and has the law `N(0, (t - s) I)`. -/
structure IsBrownianMotion (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Vec d) :
    Prop where
  measurable : ∀ t, Measurable[ℱ t] (B t)
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω
  ae_zero : ∀ᵐ ω ∂P, B 0 ω = 0
  map_sub : ∀ s t, s ≤ t → P.map (fun ω ↦ B t ω - B s ω) =
    multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))
  indep_sub : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P

/-- The pair `(X, B)` is a weak solution of `dX_t = b(X_t) dt + σ dB_t`: the process `B` is a
standard Brownian motion with respect to the filtration `ℱ`, the process `X` is adapted to `ℱ` and
has almost surely continuous paths, and almost surely
`X_t = X_0 + ∫_0^t b(X_s) ds + σ B_t` for all `t ≥ 0`. -/
structure IsWeakSolution (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (b : Vec d → Vec d)
    (σ : Matrix (Fin d) (Fin d) ℝ) (X B : ℝ≥0 → Ω → Vec d) : Prop where
  brownian : IsBrownianMotion P ℱ B
  measurable : ∀ t, Measurable[ℱ t] (X t)
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  ae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X t ω = X 0 ω + (∫ s in (0 : ℝ)..t, b (X s.toNNReal ω)) + mulVec σ (B t ω)

/-- There is a weak solution of `dX_t = b(X_t) dt + σ dB_t` such that `X_0` has the law `ν`. -/
def HasWeakSolution (b : Vec d → Vec d) (σ : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (Vec d)) :
    Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (X B : ℝ≥0 → Ω → Vec d), IsProbabilityMeasure P ∧ IsWeakSolution P ℱ b σ X B ∧ P.map (X 0) = ν

/-- The probability measure `π` is a stationary distribution of `dX_t = b(X_t) dt + σ dB_t`: there
is a weak solution such that `X_t` has the law `π` for every `t ≥ 0`. -/
def IsStationaryDistribution (b : Vec d → Vec d) (σ : Matrix (Fin d) (Fin d) ℝ)
    (π : Measure (Vec d)) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (X B : ℝ≥0 → Ω → Vec d), IsProbabilityMeasure P ∧ IsWeakSolution P ℱ b σ X B ∧
      ∀ t, P.map (X t) = π

/-- The drift `-x/2 + H(x)` of the limiting equation in Theorem 1.1(b). -/
noncomputable def limitDrift (α : ℝ) (x : Vec d) : Vec d :=
  -(1 / 2 : ℝ) • x + driftField α x

/-- The positive square root `Sig^(1/2)` of a positive definite matrix. -/
noncomputable def sqrtMatrix (Sig : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  open scoped MatrixOrder Matrix.Norms.L2Operator in CFC.sqrt Sig

end RWSD
