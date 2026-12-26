module

public import RWSD.Linear.Series
public import RWSD.Linear.SubcriticalCovariance

/-! # Theorem 1.2(a): the subcritical case

If the real parts of all eigenvalues of `A` are less than `1/2`, then `S_n / √n` converges in
distribution to `N(0, Ξ)`, where `Ξ` is the unique solution of the Lyapunov equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = Sig`. The proof applies Lemma 3.2 to the array
`B n k = n^(-1/2) Φ(n) Φ(k)⁻¹`, `k ≤ n`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {A Sig : Matrix (Fin d) (Fin d) ℝ}

/-- **Theorem 1.2(a).** Let `lambdaMax A < 1/2`. The Lyapunov equation has a unique solution `Ξ`, it
is positive definite, and `S_n / √n` converges in distribution to `N(0, Ξ)`. -/
theorem exists_tendstoInDistribution_subcritical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hA : lambdaMax A < 1 / 2) :
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.PosDef ∧ lyapunov A Ξ = Sig ∧
      (∀ Ξ' : Matrix (Fin d) (Fin d) ℝ, lyapunov A Ξ' = Sig → Ξ' = Ξ) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 Ξ) := by
  have hA' := re_lt_of_lambdaMax_lt hA
  obtain ⟨Ξ, hΞ, huniq, -, hpd, hcov⟩ := exists_subcritical_covariance h.pos_re hA' Sig
  refine ⟨Ξ, hpd h.posDef, hΞ, huniq, ?_⟩
  have harr : IsWeightArray Sig (stableArray A 1) Ξ :=
    isWeightArray_stableArray 1 h.pos_re hA' (by simpa using hcov)
  have hsum := isSumInL2_stableArray hm h (R := 1) (A' := A) (by simp) h.pos_re
  have h1 := harr.tendstoInDistribution (h.isNoise hm) h.posDef.posSemidef
    (fun n ↦ (hsum n).memLp_two) fun n ↦ (hsum n).tendsto
  simpa only [one_mulVec] using h1

end RWSD
