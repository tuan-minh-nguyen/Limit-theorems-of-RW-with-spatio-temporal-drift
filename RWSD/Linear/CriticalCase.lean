module

public import RWSD.Linear.ComplexGaussian
public import RWSD.Linear.Joint
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Theorem 1.2(c): the critical case with one Jordan block

Suppose that `A = Q (λ I + N) Q⁻¹`, where `Re λ = 1/2` and `N` is the nilpotent matrix with ones on
the superdiagonal, and let `D_n = Q diag((log n)^(d - 1/2), …, (log n)^(1/2)) Q⁻¹`. We prove that
`D_n⁻¹ n^(-A) S_n` converges in distribution to `N(0, Q 𝒱 Q*)`.

* `exists_tendstoInDistribution_critical` is the statement for real matrices `D_n`.
* `exists_tendstoInDistribution_critical_complex` is the statement for an arbitrary complex matrix
  `Q`, for which `D_n` need not be real. The limit is then a centred Gaussian vector `Z` in `ℂ^d`
  with `𝔼[Z Z*] = Q 𝒱 Q*`.

Both follow from the results for several Jordan blocks. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

/-! ### Matrices with one Jordan block -/

/-- The diagonal matrix `diag((log n)^(k - 1/2), …, (log n)^(3/2), (log n)^(1/2))` of size `k`. -/
@[expose] noncomputable def jordanScale (k n : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.log n ^ ((coIndex i : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- The matrix `𝒱` of Theorem 1.2(c) of the manuscript. For the indices `i, j` counted from one its
entry is `(-1)^(i+j) / ((k-i)! (k-j)! (2k-i-j+1))` times the entry of `K` in the last row and the
last column. In the theorem `K = Q⁻¹ Σ (Q⁻¹)*`. -/
@[expose] noncomputable def jordanCov {k : ℕ} (K : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦ (-1) ^ ((i : ℕ) + j) /
    ((coIndex i).factorial * (coIndex j).factorial * (coIndex i + coIndex j + 1) : ℂ) *
      K (blockLast i) (blockLast j)

/-- The indices of a family with one block. -/
def oneBlock (k : ℕ) : (Σ _r : Fin 1, Fin k) ≃ Fin k where
  toFun q := q.2
  invFun i := ⟨0, i⟩
  left_inv := by
    rintro ⟨r, i⟩
    obtain rfl := Subsingleton.elim r 0
    rfl
  right_inv _ := rfl

theorem jordanMatrix_oneBlock (k : ℕ) (z : ℂ) :
    jordanMatrix (fun _ : Fin 1 ↦ k) (fun _ ↦ z) =
      (jordanBlock k z).submatrix (oneBlock k) (oneBlock k) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  obtain rfl := Subsingleton.elim r s
  rw [jordanMatrix, Matrix.blockDiagonal'_apply_eq]
  rfl

theorem logScale_oneBlock (k n : ℕ) :
    logScale (fun _ : Fin 1 ↦ k) n = (jordanScale k n).submatrix (oneBlock k) (oneBlock k) := by
  rw [logScale, jordanScale, Matrix.submatrix_diagonal_equiv]
  rfl

theorem neg_one_pow_coIndex {k : ℕ} (i j : Fin k) :
    (-1 : ℂ) ^ (coIndex i + coIndex j) = (-1) ^ ((i : ℕ) + j) := by
  have h1 : ((i : ℕ) + j) + (coIndex i + coIndex j) = 2 * (k - 1) := by
    simp only [coIndex]
    omega
  have h2 : (-1 : ℂ) ^ ((i : ℕ) + j) * (-1 : ℂ) ^ (coIndex i + coIndex j) = 1 := by
    rw [← pow_add, h1, pow_mul]
    simp
  have h3 : (-1 : ℂ) ^ ((i : ℕ) + j) * (-1 : ℂ) ^ ((i : ℕ) + j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc (-1 : ℂ) ^ (coIndex i + coIndex j)
      = (-1 : ℂ) ^ ((i : ℕ) + j) * (-1 : ℂ) ^ ((i : ℕ) + j) *
          (-1 : ℂ) ^ (coIndex i + coIndex j) := by
        rw [h3, one_mul]
    _ = _ := by rw [mul_assoc, h2, mul_one]

theorem criticalMatrix_oneBlock (k : ℕ) (z : ℂ) (K : Matrix (Fin k) (Fin k) ℂ) :
    criticalMatrix (fun _ : Fin 1 ↦ k) (fun _ ↦ z) (fun _ ↦ z)
      (K.submatrix (oneBlock k) (oneBlock k)) =
        (jordanCov K).submatrix (oneBlock k) (oneBlock k) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [criticalMatrix, if_true, Matrix.submatrix_apply, jordanCov]
  rw [neg_one_pow_coIndex]
  rfl

variable {d : ℕ}

/-- The Jordan form with one block as a special case of the Jordan form with several blocks. -/
theorem isCriticalJordanForm_oneBlock {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℂ}
    (hlam : lam.re = 1 / 2) {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹) :
    IsCriticalJordanForm A (fun _ : Fin 1 ↦ d) (fun _ ↦ lam) (Q.submatrix id (oneBlock d))
      (Q⁻¹.submatrix (oneBlock d) id) := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  refine ⟨?_, ?_, ?_, fun _ ↦ hlam⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv Q hdet, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.nonsing_inv_mul Q hdet,
      Matrix.submatrix_one_equiv]
  · rw [jordanMatrix_oneBlock, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, hJ]

/-- The eigenvalue of a real matrix with one Jordan block is real. -/
theorem conj_eq_of_oneBlock [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℂ}
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹) : conj lam = lam := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have h1 : ((A.trace : ℝ) : ℂ) = d * lam := by
    have h2 : (A.map (algebraMap ℝ ℂ)).trace = ((A.trace : ℝ) : ℂ) := by
      simp [Matrix.trace]
    rw [← h2, hJ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet,
      Matrix.one_mul]
    simp [Matrix.trace, jordanBlock]
  have h3 := congrArg conj h1
  rw [Complex.conj_ofReal, h1, map_mul, Complex.conj_natCast] at h3
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)) h3).symm

theorem oneBlock_mul_mul (Q V Q' : Matrix (Fin d) (Fin d) ℂ) :
    Q.submatrix id (oneBlock d) * V.submatrix (oneBlock d) (oneBlock d) *
      Q'.submatrix (oneBlock d) id = Q * V * Q' := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem mul_mul_oneBlock (Q V Q' : Matrix (Fin d) (Fin d) ℂ) :
    Q.submatrix (oneBlock d) id * V * Q'.submatrix id (oneBlock d) =
      (Q * V * Q').submatrix (oneBlock d) (oneBlock d) := by
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

/-! ### Theorem 1.2(c) -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {A Sig : Matrix (Fin d) (Fin d) ℝ}

/-- **Theorem 1.2(c)** for real matrices `D_n`. If `A = Q (λ I + N) Q⁻¹` with `Re λ = 1/2` and
`D_n = Q diag((log n)^(d - 1/2), …, (log n)^(1/2)) Q⁻¹`, then `D_n⁻¹ n^(-A) S_n` converges in
distribution to `N(0, Q 𝒱 Q*)`. -/
theorem exists_tendstoInDistribution_critical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {lam : ℂ} (hlam : lam.re = 1 / 2)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹)
    {D : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * jordanScale d n * Q⁻¹) :
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.PosSemidef ∧
      Ξ.map (algebraMap ℝ ℂ) =
        Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.conjTranspose) * Q.conjTranspose ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ mulVec ((D n)⁻¹ * natPow n (-A)) (walk X n ω)) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 Ξ) := by
  have hJ' := isCriticalJordanForm_oneBlock hlam hQ hJ
  have hD' : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q.submatrix id (oneBlock d) *
      logScale (fun _ : Fin 1 ↦ d) n * Q⁻¹.submatrix (oneBlock d) id := fun n ↦ by
    rw [logScale_oneBlock, oneBlock_mul_mul, hD]
  obtain ⟨Ξ, hΞ, hlim⟩ := exists_tendsto_critical_covariance_real hJ' hD' Sig
  have h1 := tendstoInDistribution_center (R := 1) hm h (by rw [Matrix.one_mul, Matrix.mul_one])
    h.pos_re (hasCriticalBound_inv hJ' hD') (S := Ξ) (by
      simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using hlim)
  refine ⟨Ξ, h1.1, ?_, ?_⟩
  · rw [hΞ, Matrix.conjTranspose_submatrix, mul_mul_oneBlock, criticalMatrix_oneBlock,
      Matrix.conjTranspose_submatrix, oneBlock_mul_mul]
  · simpa only [Matrix.mul_one] using h1.2

/-- **Theorem 1.2(c)** for an arbitrary complex matrix `Q`. If `A = Q (λ I + N) Q⁻¹` with
`Re λ = 1/2` and `D_n = Q diag((log n)^(d - 1/2), …, (log n)^(1/2)) Q⁻¹`, then the random vectors
`D_n⁻¹ n^(-A) S_n` with values in `ℂ^d` converge in distribution to a centred Gaussian vector `Z`
with `𝔼[Z Z*] = Q 𝒱 Q*`. The second moments `𝔼[Z Zᵀ]` are given by the same formula with transposes
instead of conjugate transposes. -/
theorem exists_tendstoInDistribution_critical_complex (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {lam : ℂ} (hlam : lam.re = 1 / 2)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹)
    {D : ℕ → Matrix (Fin d) (Fin d) ℂ} (hD : ∀ n, D n = Q * jordanScale d n * Q⁻¹) :
    ∃ (γ : Measure (EuclideanSpace ℂ (Fin d))) (_ : IsProbabilityMeasure γ),
      IsComplexGaussian γ
        (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.conjTranspose) * Q.conjTranspose)
        (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.transpose) * Q.transpose) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        complexMulVec ((D n)⁻¹ * (natPow n (-A)).map (algebraMap ℝ ℂ)) (walk X n ω)) atTop id
        (fun _ ↦ μ) γ := by
  have := h.neZero
  have hJ' := isCriticalJordanForm_oneBlock hlam hQ hJ
  have h1 := tendstoInDistribution_center (R := 1) hm h (by rw [Matrix.one_mul, Matrix.mul_one])
    h.pos_re (hasCriticalBound_reImRows hJ') (by
      simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
        tendsto_critical_covariance_reIm hJ' Sig)
  have e1 : (fun _ : Fin 1 ↦ conj lam) = fun _ ↦ lam := by
    rw [conj_eq_of_oneBlock hQ hJ]
  rw [e1, Matrix.conjTranspose_submatrix, Matrix.transpose_submatrix, mul_mul_oneBlock,
    mul_mul_oneBlock, criticalMatrix_oneBlock, criticalMatrix_oneBlock,
    Matrix.conjTranspose_submatrix, Matrix.transpose_submatrix, oneBlock_mul_mul,
    oneBlock_mul_mul] at h1
  have hF := (toComplexVec (Fin d)).continuous
  have hprob := Measure.isProbabilityMeasure_map (μ := multivariateGaussian 0 (reImCov
    (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.conjTranspose) * Q.conjTranspose)
    (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.transpose) * Q.transpose)))
    hF.measurable.aemeasurable
  refine ⟨_, hprob, isComplexGaussian_map h1.1, ?_⟩
  have hDinv : ∀ n, (D n)⁻¹ = invScale (fun _ : Fin 1 ↦ d) (Q.submatrix id (oneBlock d))
      (Q⁻¹.submatrix (oneBlock d) id) n := fun n ↦ by
    rw [invScale, ← inv_mul_mul hJ'.mul_inv hJ'.inv_mul, logScale_oneBlock, oneBlock_mul_mul, hD]
  have h2 := tendstoInDistribution_map h1.2 hF
  simp only [Matrix.mul_one, reImRows_mul, toComplexVec_mulVec, ← hDinv] at h2
  exact h2

end RWSD
