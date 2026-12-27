module

public import RWSD.SDE.EulerKernel
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # The transition semigroup

`IsLimitSemigroup α Sig Q`: the kernels `Q t` are the transition kernels of the limiting equation of
Theorem 1.1(b). They are characterised as the limits of the Euler scheme with step `t / (N+1)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology BoundedContinuousFunction

namespace RWSD

variable {d : ℕ}

/-- The Markov kernels `Q t`, `t ≥ 0`, are the weak limits of the Euler scheme for the equation
`dX_t = (-X_t/2 + H(X_t)) dt + Sig^(1/2) dB_t` with `N + 1` steps of length `t / (N+1)`. -/
structure IsLimitSemigroup (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (Q : ℝ≥0 → Kernel (Vec d) (Vec d)) : Prop where
  isMarkovKernel : ∀ t, IsMarkovKernel (Q t)
  tendsto_euler : ∀ (t : ℝ≥0) (x : Vec d) (f : Vec d →ᵇ ℝ), Tendsto (fun N : ℕ ↦
    ∫ y, f y ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) x)) atTop
      (𝓝 (∫ y, f y ∂(Q t x)))

end RWSD
