module

public import RWSD.Linear.Decomposition
public import RWSD.Linear.Joint
public import RWSD.Linear.Normalization

/-! # Theorem 1.3: joint convergence on the invariant subspaces

Let `ℝ^d = E_s ⊕ E_c ⊕ E_u` be the spectral decomposition for the matrix `A`, with the projections
`Ps`, `Pc` and `Pu`. As in the manuscript, the restrictions of `A` to the subspaces and the
projected random vectors are written in fixed orthonormal bases `bs`, `bc`, `bu` of the subspaces:

* the coordinates of `Ps S_n` are `basisMatrix bs * Ps * S_n`, and similarly for `Pc` and `Pu`;
* `A_s = restrictMatrix A bs`, `A_c = restrictMatrix A bc` and `A_u = restrictMatrix A bu`.

Suppose that `A_c = Q J Q⁻¹` with a matrix `J` in Jordan form, and let
`D_n = Q diag((log n)^(m_r - 1/2), …, (log n)^(1/2)) Q⁻¹`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {A Sig Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ}
  {ιs ιc ιu : Type*} [Fintype ιs] [DecidableEq ιs] [Fintype ιc] [DecidableEq ιc] [Fintype ιu]
  [DecidableEq ιu] {R : ℕ} {m : Fin R → ℕ} {lam : Fin R → ℂ} {Q : Matrix ιc (Σ r, Fin (m r)) ℂ}
  {Q' : Matrix (Σ r, Fin (m r)) ιc ℂ}

/-- `n^(-A) Pu x` is recovered from its coordinates `n^(-A_u) (B Pu) x`, where `B = basisMatrix bu`.
-/
theorem natPow_neg_mulVec_projection
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    (hPu : ∀ x, mulVec Pu x ∈ spectralSubspace A (Set.Ioi (1 / 2))) (hcomm : Commute A Pu) (n : ℕ)
    (x : Vec d) : mulVec (natPow n (-A)) (mulVec Pu x) = mulVec (basisMatrix bu).transpose
      (mulVec (natPow n (-restrictMatrix A bu) * (basisMatrix bu * Pu)) x) := by
  have h1 : Pu * natPow n (-A) = natPow n (-A) * Pu :=
    mul_natPow_eq (by rw [Matrix.mul_neg, Matrix.neg_mul, hcomm.eq]) n
  have h2 : basisMatrix bu * Pu * natPow n (-A) =
      natPow n (-restrictMatrix A bu) * (basisMatrix bu * Pu) :=
    mul_natPow_eq (by
      rw [Matrix.mul_neg, Matrix.neg_mul, basisMatrix_mul_mul_eq bu hPu hcomm]) n
  have h3 : mulVec (natPow n (-A)) (mulVec Pu x) = mulVec Pu (mulVec (natPow n (-A)) x) := by
    rw [mulVec_mulVec, mulVec_mulVec, h1]
  rw [← h2, h3, ← mulVec_mulVec, ← mulVec_mulVec, basisMatrix_transpose_mulVec bu (hPu _)]

/-- The common part of the two versions of Theorem 1.3: the critical part is normalised by matrices
`L_n` that satisfy the estimate (83) of the manuscript. -/
theorem exists_tendstoInDistribution_spectral_of_bound (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hP : IsSpectralProjections A Ps Pc Pu)
    (bs : OrthonormalBasis ιs ℝ (spectralSubspace A (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis ιc ℝ (spectralSubspace A {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ → Matrix κ ιc ℝ}
    (hL : HasCriticalBound (restrictMatrix A bc) L) {S : Matrix κ κ ℝ}
    (hS : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (L n * natPow k (-restrictMatrix A bc)) *
      (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose) *
        (L n * natPow k (-restrictMatrix A bc)).transpose) atTop (𝓝 S)) :
    ∃ (W : Ω → Vec d) (Ξs : Matrix ιs ιs ℝ) (Ξu : Matrix ιu ιu ℝ),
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
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks S 0 0 Ξu)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        appendVec ((Real.sqrt n)⁻¹ • mulVec (basisMatrix bs * Ps) (walk X n ω))
          (appendVec
            (mulVec (L n * natPow n (-restrictMatrix A bc) * (basisMatrix bc * Pc)) (walk X n ω))
            ((Real.sqrt n)⁻¹ • (mulVec (basisMatrix bu * Pu) (walk X n ω) -
              mulVec (natPow n (restrictMatrix A bu)) (mulVec (basisMatrix bu) (W ω)))))) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0
          (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks S 0 0 Ξu))) := by
  obtain ⟨hcs, hcc, hcu⟩ := hP.commute
  have hs := fun z hz ↦ mem_eigenvalues_of_mem_eigenvalues_restrictMatrix bs (z := z) hz
  have hc := fun z hz ↦ mem_eigenvalues_of_mem_eigenvalues_restrictMatrix bc (z := z) hz
  have hu := fun z hz ↦ mem_eigenvalues_of_mem_eigenvalues_restrictMatrix bu (z := z) hz
  obtain ⟨W, Ξs, Ξu, hWm, hW2, hWlim, hΞs, hΞs', hΞu, hΞu', hpsd, hconv⟩ :=
    exists_tendstoInDistribution_joint hm h (basisMatrix_mul_mul_eq bs hP.mem_stable hcs)
      (fun z hz ↦ h.pos_re z (hs z hz).1) (fun z hz ↦ (hs z hz).2)
      (basisMatrix_mul_mul_eq bc hP.mem_center hcc) (fun z hz ↦ h.pos_re z (hc z hz).1) hL hS
      (basisMatrix_mul_mul_eq bu hP.mem_unstable hcu) (fun z hz ↦ (hu z hz).2)
      (fun z hz ↦ h.re_lt_one z (hu z hz).1)
  have hW : ∀ ω, mulVec (basisMatrix bu) (mulVec (basisMatrix bu).transpose (W ω)) = W ω :=
    fun ω ↦ by
    rw [mulVec_mulVec, basisMatrix_mul_transpose, one_mulVec]
  refine ⟨fun ω ↦ mulVec (basisMatrix bu).transpose (W ω), Ξs, Ξu, (measurable_mulVec _).comp hWm,
    (mulVecCLM (basisMatrix bu).transpose).comp_memLp' hW2, ?_, hΞs, hΞs', hΞu, hΞu', hpsd, ?_⟩
  · filter_upwards [hWlim] with ω hω
    simp only [natPow_neg_mulVec_projection bu hP.mem_unstable hcu]
    exact ((continuous_mulVec _).tendsto _).comp hω
  · simpa only [hW] using hconv

/-- **Theorem 1.3.** Let `Ps`, `Pc`, `Pu` be the projections for the decomposition
`ℝ^d = E_s ⊕ E_c ⊕ E_u`, let `bs`, `bc`, `bu` be orthonormal bases of the subspaces, let
`A_c = Q J Q⁻¹` with `J` in Jordan form, and suppose that the matrices `D_n = Q diag(…) Q⁻¹` are
real. Then `n^(-A) Pu S_n` converges almost surely to a random vector `W`, and

`(Ps S_n / √n, D_n⁻¹ n^(-A_c) Pc S_n, (Pu S_n - n^(A_u) W) / √n)`

converges in distribution to the centred Gaussian vector with the covariance matrix
`diag(Ξs, Ξc, Ξu)`, where `Ξs` and `Ξu` are the unique solutions of the Lyapunov equations

`(I/2 - A_s) Ξs + Ξs (I/2 - A_s)ᵀ = Ps Sig Psᵀ` and `(A_u - I/2) Ξu + Ξu (A_u - I/2)ᵀ = Pu Sig Puᵀ`,

and `Ξc = Q 𝒱 Q*`. -/
theorem exists_tendstoInDistribution_spectral (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hP : IsSpectralProjections A Ps Pc Pu)
    (bs : OrthonormalBasis ιs ℝ (spectralSubspace A (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis ιc ℝ (spectralSubspace A {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    (hJ : IsCriticalJordanForm (restrictMatrix A bc) m lam Q Q') {D : ℕ → Matrix ιc ιc ℝ}
    (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * logScale m n * Q') :
    ∃ (W : Ω → Vec d) (Ξs : Matrix ιs ιs ℝ) (Ξc : Matrix ιc ιc ℝ) (Ξu : Matrix ιu ιu ℝ),
      Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (mulVec Pu (walk X n ω))) atTop (𝓝 (W ω))) ∧
      lyapunov (restrictMatrix A bs) Ξs =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose ∧
      (∀ Ξ', lyapunov (restrictMatrix A bs) Ξ' =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose → Ξ' = Ξs) ∧
      Ξc.map (algebraMap ℝ ℂ) = Q * criticalMatrix m lam lam
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.conjTranspose) * Q.conjTranspose ∧
      lyapunov (restrictMatrix A bu) Ξu =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) ∧
      (∀ Ξ', lyapunov (restrictMatrix A bu) Ξ' =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) → Ξ' = Ξu) ∧
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks Ξc 0 0 Ξu)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        appendVec ((Real.sqrt n)⁻¹ • mulVec (basisMatrix bs * Ps) (walk X n ω))
          (appendVec
            (mulVec ((D n)⁻¹ * natPow n (-restrictMatrix A bc) * (basisMatrix bc * Pc))
              (walk X n ω))
            ((Real.sqrt n)⁻¹ • (mulVec (basisMatrix bu * Pu) (walk X n ω) -
              mulVec (natPow n (restrictMatrix A bu)) (mulVec (basisMatrix bu) (W ω)))))) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0
          (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks Ξc 0 0 Ξu))) := by
  obtain ⟨Ξc, hΞc, hcov⟩ := exists_tendsto_critical_covariance_real hJ hD
    (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose)
  obtain ⟨W, Ξs, Ξu, hWm, hW2, hWlim, hΞs, hΞs', hΞu, hΞu', hpsd, hconv⟩ :=
    exists_tendstoInDistribution_spectral_of_bound hm h hP bs bc bu
      (hasCriticalBound_inv hJ hD) hcov
  exact ⟨W, Ξs, Ξc, Ξu, hWm, hW2, hWlim, hΞs, hΞs', hΞc, hΞu, hΞu', hpsd, hconv⟩

end RWSD
