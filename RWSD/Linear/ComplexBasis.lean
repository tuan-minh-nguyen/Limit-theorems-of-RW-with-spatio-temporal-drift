module

public import RWSD.Linear.ComplexGaussian
public import RWSD.Linear.MainTheorem

/-! # Theorem 1.3 for an arbitrary complex Jordan basis

The Jordan form `A_c = Q J Q⁻¹` in Theorem 1.3 of the manuscript is a decomposition over `ℂ`. If the
Jordan basis is compatible with the complex conjugation, then `D_n = Q diag(…) Q⁻¹` is a real
matrix; this is the case that is treated in `exists_tendstoInDistribution_spectral`. For an
arbitrary matrix `Q` the matrix `D_n` is complex, and `D_n⁻¹ n^(-A_c) Pc S_n` is a random vector in
`ℂ^c`. We prove the joint convergence in this case as well. The limit is a centred Gaussian vector
`(Zs, Zc, Zu)` with values in `ℝ^s × ℂ^c × ℝ^u` and with the covariance matrix
`diag(Ξs, Q 𝒱 Q*, Ξu)`, where the covariance matrix of the complex component is `𝔼[Zc Zc*]`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {A Sig Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ}
  {ιs ιc ιu : Type*} [Fintype ιs] [DecidableEq ιs] [Fintype ιc] [DecidableEq ιc] [Fintype ιu]
  [DecidableEq ιu] {R : ℕ} {m : Fin R → ℕ} {lam : Fin R → ℂ} {Q : Matrix ιc (Σ r, Fin (m r)) ℂ}
  {Q' : Matrix (Σ r, Fin (m r)) ιc ℂ}

/-- **Theorem 1.3** for an arbitrary Jordan basis. The assumptions are those of
`exists_tendstoInDistribution_spectral`, but the matrices `D_n = Q diag(…) Q⁻¹` are not assumed to
be real. The random vectors `(Ps S_n / √n, D_n⁻¹ n^(-A_c) Pc S_n, (Pu S_n - n^(A_u) W) / √n)`
converge in distribution to a centred Gaussian vector with the covariance matrix
`diag(Ξs, Q 𝒱 Q*, Ξu)`. The second moments `𝔼[Zc Zcᵀ]` of the complex component are also determined.
-/
theorem exists_tendstoInDistribution_spectral_complex (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hP : IsSpectralProjections A Ps Pc Pu)
    (bs : OrthonormalBasis ιs ℝ (spectralSubspace A (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis ιc ℝ (spectralSubspace A {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    (hJ : IsCriticalJordanForm (restrictMatrix A bc) m lam Q Q')
    {D : ℕ → Matrix ιc ιc ℂ} (hD : ∀ n, D n = Q * logScale m n * Q') :
    ∃ (W : Ω → Vec d) (Ξs : Matrix ιs ιs ℝ) (Ξu : Matrix ιu ιu ℝ)
      (γ : Measure (EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc × EuclideanSpace ℝ ιu))
      (_ : IsProbabilityMeasure γ),
      Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (mulVec Pu (walk X n ω))) atTop (𝓝 (W ω))) ∧
      lyapunov (restrictMatrix A bs) Ξs =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose ∧
      (∀ Ξ', lyapunov (restrictMatrix A bs) Ξ' =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose → Ξ' = Ξs) ∧
      lyapunov (restrictMatrix A bu) Ξu =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) ∧
      (∀ Ξ', lyapunov (restrictMatrix A bu) Ξ' =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) → Ξ' = Ξu) ∧
      IsBlockGaussian γ Ξs (Q * criticalMatrix m lam lam
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.conjTranspose) * Q.conjTranspose) Ξu ∧
      (∀ i j, ∫ z, z.2.1 i * z.2.1 j ∂γ = (Q * criticalMatrix m lam (fun r ↦ conj (lam r))
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.transpose) * Q.transpose) i j) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Real.sqrt n)⁻¹ • mulVec (basisMatrix bs * Ps) (walk X n ω),
          complexMulVec ((D n)⁻¹ * (natPow n (-restrictMatrix A bc)).map (algebraMap ℝ ℂ))
            (mulVec (basisMatrix bc * Pc) (walk X n ω)),
          (Real.sqrt n)⁻¹ • (mulVec (basisMatrix bu * Pu) (walk X n ω) -
            mulVec (natPow n (restrictMatrix A bu)) (mulVec (basisMatrix bu) (W ω))))) atTop id
        (fun _ ↦ μ) γ := by
  obtain ⟨W, Ξs, Ξu, hWm, hW2, hWlim, hΞs, hΞs', hΞu, hΞu', hpsd, hconv⟩ :=
    exists_tendstoInDistribution_spectral_of_bound hm h hP bs bc bu (hasCriticalBound_reImRows hJ)
      (tendsto_critical_covariance_reIm hJ
        (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose))
  have hF := (toBlockVec ιs ιc ιu).continuous
  have hprob := Measure.isProbabilityMeasure_map (μ := multivariateGaussian 0
    (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov
      (Q * criticalMatrix m lam lam (Q' * (basisMatrix bc * Pc * Sig *
        (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) * Q'.conjTranspose) * Q.conjTranspose)
      (Q * criticalMatrix m lam (fun r ↦ conj (lam r)) (Q' * (basisMatrix bc * Pc * Sig *
        (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) * Q'.transpose) * Q.transpose))
          0 0 Ξu)))
    hF.measurable.aemeasurable
  refine ⟨W, Ξs, Ξu, _, hprob, hWm, hW2, hWlim, hΞs, hΞs', hΞu, hΞu', isBlockGaussian_map hpsd,
    integral_center_mul_center hpsd, ?_⟩
  have hDinv : ∀ n, (D n)⁻¹ = invScale m Q Q' n := fun n ↦ by
    rw [hD, inv_mul_mul hJ.mul_inv hJ.inv_mul]
    rfl
  simp only [hDinv]
  have h1 := tendstoInDistribution_map hconv hF
  simp only [toBlockVec_appendVec, reImRows_mul, ← mulVec_mulVec _ (basisMatrix bc * Pc),
    toComplexVec_mulVec] at h1
  exact h1

end RWSD
