module

public import RWSD.Linear.Spectrum

/-! # The exponential of a matrix in Jordan form

The entries of `e^{s (z I + N)}` are `e^{sz} s^(j-i) / (j-i)!` for `j ≥ i` and `0` otherwise, where
`N` is the nilpotent matrix with ones on the superdiagonal. If `A = Q J Q⁻¹`, where `J` is in Jordan
form, then `k^(-A) = Q e^{-(log k) J} Q⁻¹`. -/

public section

open scoped Matrix.Norms.L2Operator

namespace RWSD

/-! ### The exponential of a Jordan block -/

/-- The `p`-th power of the nilpotent part of a Jordan block has ones on the `p`-th superdiagonal
and zeros elsewhere. -/
theorem jordanBlock_sub_pow_apply (k : ℕ) (z : ℂ) (p : ℕ) (i j : Fin k) :
    ((jordanBlock k z - algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) z) ^ p) i j =
      if (i : ℕ) + p = j then 1 else 0 := by
  induction p generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ p ih =>
    have h1 : ∀ l : Fin k, (jordanBlock k z - algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) z) l j =
        if (l : ℕ) + 1 = j then 1 else 0 := by
      intro l
      rw [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, jordanBlock]
      by_cases h : l = j
      · subst h
        simp
      · simp [h]
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, h1]
    by_cases h : (i : ℕ) + (p + 1) = j
    · have hl : (i : ℕ) + p < k := by have := j.isLt; omega
      rw [if_pos h, Finset.sum_eq_single (⟨(i : ℕ) + p, hl⟩ : Fin k)]
      · simp only [if_true, one_mul]
        rw [if_pos (by omega)]
      · intro l _ hl'
        have : (i : ℕ) + p ≠ l := fun h' ↦ hl' (Fin.ext h'.symm)
        rw [if_neg this, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h' : (i : ℕ) + p = l
      · rw [if_neg (show ¬ (l : ℕ) + 1 = j by omega), mul_zero]
      · rw [if_neg h', zero_mul]

/-- The entries of `e^{s (z I + N)}`: they are `e^{sz} s^(j-i) / (j-i)!` for `j ≥ i`, and `0`
otherwise. -/
theorem exp_smul_jordanBlock_apply (s z : ℂ) {k : ℕ} (i j : Fin k) :
    NormedSpace.exp (s • jordanBlock k z) i j =
      if i ≤ j then
        Complex.exp (s * z) * (s ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ)) else 0 := by
  have : CompleteSpace (Matrix (Fin k) (Fin k) ℂ) := FiniteDimensional.complete ℂ _
  have h1 : (jordanBlock k z - algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) z) ^ k * 1 = 0 := by
    ext a b
    rw [mul_one, jordanBlock_sub_pow_apply, Matrix.zero_apply, if_neg]
    have := b.isLt
    omega
  have h2 := exp_smul_mul_eq_of_pow_mul_eq_zero h1 s
  simp only [mul_one] at h2
  rw [h2, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, jordanBlock_sub_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : i ≤ j
  · have h' : (i : ℕ) ≤ j := h
    rw [if_pos h, Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [if_pos (by omega)]
      ring
    · intro p _ hp
      rw [if_neg (by omega)]
    · intro hp
      rw [Finset.mem_range, not_lt] at hp
      have := j.isLt
      omega
  · have h' : ¬ (i : ℕ) ≤ j := h
    rw [if_neg h, Finset.sum_eq_zero, mul_zero]
    intro p _
    rw [if_neg (by omega)]

/-! ### The exponential of a matrix in Jordan form -/

variable {R : ℕ} {m : Fin R → ℕ}

/-- The exponential of a matrix in Jordan form is formed block by block. -/
theorem exp_smul_jordanMatrix (s : ℂ) (lam : Fin R → ℂ) :
    NormedSpace.exp (s • jordanMatrix m lam) =
      Matrix.blockDiagonal' fun r ↦ NormedSpace.exp (s • jordanBlock (m r) (lam r)) := by
  let +nondep : ∀ r, NormedAlgebra ℚ (Matrix (Fin (m r)) (Fin (m r)) ℂ) := fun r ↦
    .restrictScalars ℚ ℂ _
  have : ∀ r, CompleteSpace (Matrix (Fin (m r)) (Fin (m r)) ℂ) := fun r ↦
    FiniteDimensional.complete ℂ _
  rw [jordanMatrix, ← Matrix.blockDiagonal'_smul, Matrix.exp_blockDiagonal']
  congr 1
  funext r
  rw [Pi.coe_exp]
  rfl

/-- `e^{Q X Q'} = Q e^X Q'` if `Q Q' = 1` and `Q' Q = 1`. -/
theorem exp_mul_mul_of_mul_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Q : Matrix ι κ ℂ} {Q' : Matrix κ ι ℂ} (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1)
    (X : Matrix κ κ ℂ) :
    NormedSpace.exp (Q * X * Q') = Q * NormedSpace.exp X * Q' := by
  let +nondep : NormedAlgebra ℚ (Matrix κ κ ℂ) := .restrictScalars ℚ ℂ _
  let f : Matrix κ κ ℂ →+* Matrix ι ι ℂ :=
    { toFun := fun X ↦ Q * X * Q'
      map_one' := by rw [Matrix.mul_one, hQ]
      map_mul' := fun X Y ↦ by
        have h : Q * X * Q' * (Q * Y * Q') = Q * X * (Q' * Q) * (Y * Q') := by
          simp only [Matrix.mul_assoc]
        rw [h, hQ', Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hf : Continuous f := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (NormedSpace.map_exp f hf X).symm

/-- If `A = Q J Q⁻¹`, where `J` is in Jordan form, then `k^(-A) = Q e^{-(log k) J} Q⁻¹`. -/
theorem map_natPow_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {lam : Fin R → ℂ} {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ}
    (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q') (k : ℕ) :
    (natPow k (-A)).map (algebraMap ℝ ℂ) =
      Q * NormedSpace.exp ((-(Real.log k : ℂ)) • jordanMatrix m lam) * Q' := by
  rw [natPow, smul_neg, ← neg_smul, map_exp_smul, hJ, ← exp_mul_mul_of_mul_eq_one hQ hQ']
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_neg]

end RWSD
