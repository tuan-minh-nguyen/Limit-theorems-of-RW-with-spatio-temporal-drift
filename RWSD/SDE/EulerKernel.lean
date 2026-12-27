module

public import RWSD.SDE.LimitDrift
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # The Euler scheme

`eulerKernel b Sig h` is the transition kernel of the Euler scheme with step `h` for the equation
`dX_t = b(X_t) dt + Sig^(1/2) dB_t`: from `x` the scheme moves to `x + h b(x) + √h W`, where `W` has
the law `N(0, Sig)`. The powers of this kernel are the transition kernels for several steps. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RWSD

variable {d : ℕ}

/-- The transition kernel of the Euler scheme with step `h`: the law of `x + h b(x) + √h W`, where
`W` has the law `N(0, Sig)`. -/
noncomputable def eulerKernel (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    Kernel (Vec d) (Vec d) :=
  (Kernel.id ×ₖ Kernel.const (Vec d) (multivariateGaussian 0 Sig)).map
    fun p ↦ p.1 + h • b p.1 + Real.sqrt h • p.2

section Kernel

variable {b : Vec d → Vec d}

/-- The transition probability from `x` is the law of `x + h b(x) + √h W`, where `W` has the law
`N(0, Sig)`. -/
theorem eulerKernel_apply (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) : eulerKernel b Sig h x =
      (multivariateGaussian 0 Sig).map fun w ↦ x + h • b x + √h • w := by
  have hm : Measurable fun p : Vec d × Vec d ↦ p.1 + h • b p.1 + √h • p.2 := by fun_prop
  rw [eulerKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm (by fun_prop)]
  rfl

theorem isMarkovKernel_eulerKernel (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    IsMarkovKernel (eulerKernel b Sig h) := by
  unfold eulerKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem isMarkovKernel_eulerKernel_pow (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) : IsMarkovKernel (eulerKernel b Sig h ^ n) := by
  have := isMarkovKernel_eulerKernel hb Sig h
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (Vec d) (Vec d)))
  | succ n ih => exact inferInstanceAs (IsMarkovKernel ((eulerKernel b Sig h ^ n) ∘ₖ _))

instance isMarkovKernel_eulerKernel_limitDrift (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    IsMarkovKernel (eulerKernel (limitDrift α) Sig h) :=
  isMarkovKernel_eulerKernel (measurable_limitDrift α) Sig h

instance isMarkovKernel_eulerKernel_limitDrift_pow (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) : IsMarkovKernel (eulerKernel (limitDrift α) Sig h ^ n) :=
  isMarkovKernel_eulerKernel_pow (measurable_limitDrift α) Sig h n

/-- Integrals with respect to the transition probabilities are Gaussian integrals. -/
theorem lintegral_eulerKernel (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(eulerKernel b Sig h x) =
      ∫⁻ w, f (x + h • b x + √h • w) ∂(multivariateGaussian 0 Sig) := by
  rw [eulerKernel_apply hb, lintegral_map hf (by fun_prop)]

/-- Integrals with respect to the transition probabilities are Gaussian integrals. -/
theorem integral_eulerKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (x : Vec d) {f : Vec d → E}
    (hf : AEStronglyMeasurable f (eulerKernel b Sig h x)) :
    ∫ y, f y ∂(eulerKernel b Sig h x) =
      ∫ w, f (x + h • b x + √h • w) ∂(multivariateGaussian 0 Sig) := by
  rw [eulerKernel_apply hb] at hf ⊢
  exact integral_map (by fun_prop) hf

theorem eulerKernel_pow_zero_apply (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) : (eulerKernel b Sig h ^ 0) x = Measure.dirac x := by
  rw [pow_zero, show (1 : Kernel (Vec d) (Vec d)) = Kernel.id from rfl, Kernel.id_apply]

/-- The Chapman-Kolmogorov equation: `n + 1` steps are one step followed by `n` steps. -/
theorem lintegral_eulerKernel_pow_succ (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) (x : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((eulerKernel b Sig h ^ (n + 1)) x) =
      ∫⁻ y, ∫⁻ z, f z ∂((eulerKernel b Sig h ^ n) y) ∂(eulerKernel b Sig h x) := by
  rw [pow_succ]
  exact Kernel.lintegral_comp _ _ _ hf

/-- The Chapman-Kolmogorov equation for the transition probabilities. -/
theorem eulerKernel_pow_succ_apply (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) (x : Vec d) {A : Set (Vec d)} (hA : MeasurableSet A) :
    (eulerKernel b Sig h ^ (n + 1)) x A =
      ∫⁻ y, (eulerKernel b Sig h ^ n) y A ∂(eulerKernel b Sig h x) := by
  rw [pow_succ]
  exact Kernel.comp_apply' _ _ _ hA

end Kernel

end RWSD
