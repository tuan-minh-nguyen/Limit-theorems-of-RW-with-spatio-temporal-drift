module

public import RWSD.SDE.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # The Euler scheme

`eulerKernel b Sig h` is the transition kernel of the Euler scheme with step `h` for the equation
`dX_t = b(X_t) dt + Sig^(1/2) dB_t`: from `x` the scheme moves to `x + h b(x) + √h W`, where `W` has
the law `N(0, Sig)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RWSD

variable {d : ℕ}

/-- The transition kernel of the Euler scheme with step `h`: the law of `x + h b(x) + √h W`, where
`W` has the law `N(0, Sig)`. -/
noncomputable def eulerKernel (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    Kernel (Vec d) (Vec d) :=
  (Kernel.id ×ₖ Kernel.const (Vec d) (multivariateGaussian 0 Sig)).map
    fun p ↦ p.1 + h • b p.1 + Real.sqrt h • p.2

end RWSD
