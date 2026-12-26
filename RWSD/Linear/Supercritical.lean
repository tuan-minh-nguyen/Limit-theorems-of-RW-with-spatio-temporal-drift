module

public import RWSD.Linear.NonDegenerate
public import RWSD.Linear.SupercriticalCovariance

/-! # Theorem 1.2(b): the supercritical case

If the real parts of all eigenvalues of `A` are greater than `1/2`, then `n^(-A) S_n` converges
almost surely and in `L²` to a non-degenerate random vector `W`, and `(S_n - n^A W) / √n` converges
in distribution to `N(0, -Ξ)`, where `Ξ` is the solution of the Lyapunov equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = Sig`. The fluctuations are the sums of the array
`B n k = -n^(-1/2) Φ(n) Φ(k)⁻¹`, `k > n`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω}

/-- Convergence of the second moments to zero is convergence to zero in `L²`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h1 : ∀ n, eLpNorm (f n) 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f n ω‖ ^ 2 ∂μ)) := fun n ↦ by
    rw [(hf n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  simp only [h1]
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h.sqrt)
  rwa [ENNReal.ofReal_zero] at h2

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)}
  {A Sig : Matrix (Fin d) (Fin d) ℝ}

/-- **Theorem 1.2(b).** Let `lambdaMin A > 1/2`. There is a square integrable random vector `W` such
that `Var ⟪v, W⟫ > 0` for all `v ≠ 0`, and `n^(-A) S_n → W` almost surely and in `L²`. The Lyapunov
equation has a unique solution `Ξ`, the matrix `-Ξ` is positive definite, and `(S_n - n^A W) / √n`
converges in distribution to `N(0, -Ξ)`. -/
theorem exists_tendsto_supercritical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hA : 1 / 2 < lambdaMin A) :
    ∃ W : Ω → Vec d, Measurable W ∧ MemLp W 2 μ ∧
      (∀ v : Vec d, v ≠ 0 → 0 < Var[fun ω ↦ ⟪v, W ω⟫; μ]) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (walk X n ω)) atTop (𝓝 (W ω))) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ mulVec (natPow n (-A)) (walk X n ω) - W ω) 2 μ) atTop
        (𝓝 0) ∧
      ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, (-Ξ).PosDef ∧ lyapunov A Ξ = Sig ∧
        (∀ Ξ' : Matrix (Fin d) (Fin d) ℝ, lyapunov A Ξ' = Sig → Ξ' = Ξ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • (walk X n ω - mulVec (natPow n A) (W ω))) atTop id
          (fun _ ↦ μ) (multivariateGaussian 0 (-Ξ)) := by
  have hA' := lt_re_of_lt_lambdaMin hA
  obtain ⟨M, hMm, hM2, hMlim, hM⟩ := exists_tendsto_linearMartingale (A' := A) hm h 1 hA'
  obtain ⟨Φ, hΦu, -, C, -, hC, -⟩ := exists_Phi_limit h.pos_re
  have hΦ : Tendsto (fun n ↦ natPow n (-A) * Phi A n) atTop (𝓝 Φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono hC) (tendsto_const_div_atTop_nhds_zero_nat C)
  obtain ⟨hae, hL2⟩ := tendsto_natPow_neg_mulVec_walk hm h (R := 1) (A' := A) (by simp) h.pos_re
    hM2 hMlim hM hΦ
  simp only [Matrix.mul_one] at hae hL2
  have hW2 : MemLp (fun ω ↦ mulVec Φ (M ω)) 2 μ := (mulVecCLM Φ).comp_memLp' hM2
  have hWm : Measurable fun ω ↦ mulVec Φ (M ω) := (measurable_mulVec Φ).comp hMm
  -- the limit is not degenerate
  have hvar : ∀ v : Vec d, v ≠ 0 → 0 < Var[fun ω ↦ ⟪v, mulVec Φ (M ω)⟫; μ] := fun v hv ↦ by
    have hinner : ∀ x : Vec d, ⟪v, mulVec Φ x⟫ = ⟪mulVec Φ.transpose v, x⟫ := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [mulVec_ofLp, star_trivial]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hv' : mulVec Φ.transpose v ≠ 0 := fun h0 ↦ hv (by
      have h1 : Φ⁻¹.transpose * Φ.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).1 hΦu), Matrix.transpose_one]
      rw [← one_mulVec v, ← h1, ← mulVec_mulVec, h0, mulVec_zero])
    have h2 : MemLp (fun ω ↦ ⟪v, mulVec Φ (M ω)⟫) 2 μ := (innerSL ℝ v).comp_memLp' hW2
    rw [variance_eq_sub h2]
    simp only [Pi.pow_apply, hinner]
    rw [integral_inner_eq_zero_of_tendsto hm h hM2 hM, zero_pow two_ne_zero, sub_zero]
    exact integral_inner_sq_pos_of_tendsto hm h hM2 hM hv'
  -- the fluctuations
  obtain ⟨Ξ, hΞ, huniq, -, hpd, hcov⟩ := exists_supercritical_covariance hA' Sig
  have hneg : ∀ Θ : Matrix (Fin d) (Fin d) ℝ, lyapunov A (-Θ) = -lyapunov A Θ := fun Θ ↦ by
    simp only [lyapunov, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have harr : IsWeightArray Sig (unstableArray A 1) Ξ :=
    isWeightArray_unstableArray 1 hA' (by simpa using hcov)
  have hsum := isSumInL2_unstableArray hm h (R := 1) (A' := A) (by simp) h.pos_re hM2 hM
  have hclt := harr.tendstoInDistribution (h.isNoise hm) h.posDef.posSemidef
    (fun n ↦ (hsum n).memLp_two) fun n ↦ (hsum n).tendsto
  have hwalkm : ∀ n, Measurable (walk X n) := measurable_walk hX
  have hSm : ∀ n, MemLp (fun ω ↦ mulVec (natPow n (-A)) (walk X n ω) - mulVec Φ (M ω)) 2 μ :=
    fun n ↦
    ((mulVecCLM (natPow n (-A))).comp_memLp' (hm.memLp_two_walk hX n)).sub hW2
  refine ⟨fun ω ↦ mulVec Φ (M ω), hWm, hW2, hvar, hae,
    tendsto_eLpNorm_two_of_tendsto_integral hSm hL2, -Ξ, ?_, ?_, ?_, ?_⟩
  · rw [neg_neg]
    exact hpd h.posDef
  · rw [hneg, hΞ, neg_neg]
  · intro Ξ' hΞ'
    rw [← neg_neg Ξ', huniq (-Ξ') (by rw [hneg, hΞ'])]
  · rw [neg_neg]
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hclt ?_ fun n ↦ ?_
    · have hdiff : ((fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
          (walk X n ω - mulVec (natPow n A) (mulVec Φ (M ω)))) - fun (n : ℕ) ω ↦
            (Real.sqrt n)⁻¹ • (mulVec 1 (walk X n ω) - mulVec (Phi A n) (M ω))) =
          fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
            (mulVec (Phi A n) (M ω) - mulVec (natPow n A) (mulVec Φ (M ω))) := by
        funext n ω
        simp only [Pi.sub_apply, one_mulVec]
        rw [← smul_sub]
        congr 1
        abel
      rw [hdiff]
      refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
        (ae_of_all _ fun ω ↦ tendsto_Phi_sub_natPow_mulVec h.re_lt_one hC (M ω))
      exact (Measurable.const_smul (M := ℝ) (((measurable_mulVec _).comp hMm).sub
        ((measurable_mulVec _).comp hWm)) _).aestronglyMeasurable
    · exact (Measurable.const_smul (M := ℝ) ((hwalkm n).sub
        ((measurable_mulVec _).comp hWm)) _).aemeasurable

end RWSD
