module

public import RWSD.Linear.Product
public import RWSD.MulVec
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Order

/-! # The Lyapunov equation

Set `B = I/2 - A`. We consider the equation `B Ξ + Ξ Bᵀ = K` of Theorem 1.2 of the manuscript. For
`t > 0`, the derivative of `t · t^(-A) K t^(-Aᵀ)` is `B Ξ_t + Ξ_t Bᵀ` with
`Ξ_t = t^(-A) K t^(-Aᵀ)`; in the variable `u = -log t` this function is `e^{-Bu} K e^{-Bᵀu}`. We
deduce the uniqueness of the solution, and we show that a positive semidefinite solution is positive
definite if `K` or `-K` is positive definite. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = Ξ - A Ξ - Ξ Aᵀ`. -/
theorem lyapunov_eq (A Ξ : Matrix ι ι ℝ) :
    lyapunov A Ξ = Ξ - A * Ξ - Ξ * A.transpose := by
  rw [lyapunov, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- The expression `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` is linear in `Ξ`. -/
theorem lyapunov_sub (A Ξ Ξ' : Matrix ι ι ℝ) :
    lyapunov A (Ξ - Ξ') = lyapunov A Ξ - lyapunov A Ξ' := by
  simp only [lyapunov_eq, mul_sub, sub_mul]
  abel

/-- The operator norm of the transpose. -/
theorem l2_opNorm_transpose (B : Matrix ι ι ℝ) : ‖B.transpose‖ = ‖B‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-! ### The conjugation with the exponential -/

/-- The matrix `e^{uA} K e^{uAᵀ}`. For `u = -log t` this is `t^(-A) K t^(-Aᵀ)`. -/
@[expose] noncomputable def expConj (A K : Matrix ι ι ℝ) (u : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (u • A) * K * (NormedSpace.exp (u • A)).transpose

@[simp]
theorem expConj_zero (A K : Matrix ι ι ℝ) : expConj A K 0 = K := by
  simp [expConj]

/-- `‖X K Xᵀ‖ ≤ ‖X‖² ‖K‖`. -/
theorem norm_mul_mul_transpose_self_le (X K : Matrix ι ι ℝ) :
    ‖X * K * X.transpose‖ ≤ ‖X‖ ^ 2 * ‖K‖ := by
  calc ‖X * K * X.transpose‖ ≤ ‖X * K‖ * ‖X.transpose‖ := norm_mul_le _ _
    _ ≤ ‖X‖ * ‖K‖ * ‖X‖ := by
        rw [l2_opNorm_transpose]
        gcongr
        exact norm_mul_le _ _
    _ = ‖X‖ ^ 2 * ‖K‖ := by ring

theorem norm_expConj_le (A K : Matrix ι ι ℝ) (u : ℝ) :
    ‖expConj A K u‖ ≤ ‖NormedSpace.exp (u • A)‖ ^ 2 * ‖K‖ :=
  norm_mul_mul_transpose_self_le _ _

/-- The derivative of `C(u) = e^{uA} K e^{uAᵀ}` is `A C(u) + C(u) Aᵀ`. -/
theorem hasDerivAt_expConj (A K : Matrix ι ι ℝ) (u : ℝ) :
    HasDerivAt (expConj A K) (A * expConj A K u + expConj A K u * A.transpose) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (u • A)) u :=
    hasDerivAt_exp_smul_const' A u
  have h2 : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • A)).transpose)
      ((NormedSpace.exp (u • A)).transpose * A.transpose) u := by
    have h3 : (fun u : ℝ ↦ (NormedSpace.exp (u • A)).transpose) =
        fun u : ℝ ↦ NormedSpace.exp (u • A.transpose) := by
      funext v
      rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    have h4 : (NormedSpace.exp (u • A)).transpose = NormedSpace.exp (u • A.transpose) :=
      congrFun h3 u
    rw [h3, h4]
    exact hasDerivAt_exp_smul_const A.transpose u
  have h5 := (h1.mul_const K).mul h2
  refine h5.congr_deriv ?_
  simp only [expConj, mul_assoc]

/-- The map `Ξ ↦ (I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` commutes with the map `K ↦ X K Xᵀ` if `X` commutes
with `A`. -/
theorem lyapunov_mul_mul_transpose {A X : Matrix ι ι ℝ} (h : Commute A X) (K : Matrix ι ι ℝ) :
    lyapunov A (X * K * X.transpose) = X * lyapunov A K * X.transpose := by
  have h1 : X.transpose * A.transpose = A.transpose * X.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h.eq]
  simp only [lyapunov_eq, mul_sub, sub_mul]
  rw [mul_assoc (X * K), h1]
  simp only [← mul_assoc]
  rw [h.eq]

/-- With `C(u) = e^{uA} K e^{uAᵀ}`, the matrix `(I/2 - A) C(u) + C(u) (I/2 - Aᵀ)` is obtained from
`(I/2 - A) K + K (I/2 - Aᵀ)` by the same conjugation. -/
theorem lyapunov_expConj (A K : Matrix ι ι ℝ) (u : ℝ) :
    lyapunov A (expConj A K u) = expConj A (lyapunov A K) u :=
  lyapunov_mul_mul_transpose (commute_exp_smul u A) K

/-- With `C(u) = e^{uA} K e^{uAᵀ}`, the derivative of `e^{-u} C(u)` is
`-e^{-u} ((I/2 - A) C(u) + C(u) (I/2 - Aᵀ))`. -/
theorem hasDerivAt_exp_neg_smul_expConj (A K : Matrix ι ι ℝ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u) • expConj A K u)
      (-(Real.exp (-u) • lyapunov A (expConj A K u))) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  refine (h1.smul (hasDerivAt_expConj A K u)).congr_deriv ?_
  rw [lyapunov_eq]
  module

/-- For `t > 0`, the derivative of `t · t^(-A) K t^(-Aᵀ)` is
`(I/2 - A) t^(-A) K t^(-Aᵀ) + t^(-A) K t^(-Aᵀ) (I/2 - Aᵀ)`. -/
theorem hasDerivAt_smul_expConj_neg_log (A K : Matrix ι ι ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ t • expConj A K (-Real.log t))
      (lyapunov A (expConj A K (-Real.log t))) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-t⁻¹) t := (Real.hasDerivAt_log ht.ne').neg
  have h2 := (hasDerivAt_id t).smul ((hasDerivAt_expConj A K (-Real.log t)).scomp t h1)
  refine h2.congr_deriv ?_
  rw [lyapunov_eq, id, smul_smul, mul_neg, mul_inv_cancel₀ ht.ne', Function.comp_apply]
  module

/-! ### Uniqueness -/

/-- If `(I/2 - A) Δ + Δ (I/2 - Aᵀ) = 0`, then `e^{-u} e^{uA} Δ e^{uAᵀ}` does not depend on `u`. If
moreover `e^{-u} ‖e^{uA}‖²` tends to zero along some path, then `Δ = 0`. -/
theorem eq_zero_of_lyapunov_eq_zero {A Δ : Matrix ι ι ℝ} (h : lyapunov A Δ = 0) {α : Type*}
    {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hu : Tendsto (fun s ↦ Real.exp (-u s) * ‖NormedSpace.exp (u s • A)‖ ^ 2) l (𝓝 0)) :
    Δ = 0 := by
  have h1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-u) • expConj A Δ u) 0 u := by
    intro u
    have h2 := hasDerivAt_exp_neg_smul_expConj A Δ u
    rw [lyapunov_expConj, h] at h2
    simpa [expConj] using h2
  have h3 : ∀ u : ℝ, Real.exp (-u) • expConj A Δ u = Δ := by
    intro u
    have h4 := is_const_of_deriv_eq_zero (fun u ↦ (h1 u).differentiableAt)
      (fun u ↦ (h1 u).deriv) u 0
    simpa using h4
  have h5 : ∀ s, ‖Δ‖ ≤ Real.exp (-u s) * ‖NormedSpace.exp (u s • A)‖ ^ 2 * ‖Δ‖ := by
    intro s
    conv_lhs => rw [← h3 (u s)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
    gcongr
    exact norm_expConj_le _ _ _
  have h6 := ge_of_tendsto (hu.mul_const ‖Δ‖) (Eventually.of_forall h5)
  rw [zero_mul] at h6
  exact norm_le_zero_iff.1 h6

/-! ### Positivity -/

omit [DecidableEq ι] in
/-- If `K` is positive semidefinite, then `X K Xᵀ` is positive semidefinite. -/
theorem posSemidef_mul_mul_transpose {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (X : Matrix ι ι ℝ) :
    (X * K * X.transpose).PosSemidef := by
  have h := hK.mul_mul_conjTranspose_same X
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Let `Ξ` be positive semidefinite and suppose that the quadratic form of
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` vanishes only at the origin. Then `Ξ` is positive definite, since
`vᵀ Ξ v = 0` implies that `Ξ v = 0`. -/
theorem posDef_of_lyapunov {A Ξ : Matrix ι ι ℝ} (hΞ : Ξ.PosSemidef)
    (h : ∀ v ≠ 0, v ⬝ᵥ (lyapunov A Ξ).mulVec v ≠ 0) : Ξ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hΞ.1 fun v hv ↦ ?_
  refine lt_of_le_of_ne (hΞ.dotProduct_mulVec_nonneg v) fun h0 ↦ h v hv ?_
  have h1 : Ξ.mulVec v = 0 := (hΞ.dotProduct_mulVec_zero_iff v).1 h0.symm
  have h2 : Matrix.vecMul v Ξ = 0 := by
    have h3 : Ξ.transpose = Ξ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hΞ.1
    rw [← h3, Matrix.vecMul_transpose, h1]
  rw [lyapunov_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h1,
    Matrix.mulVec_zero, dotProduct_sub, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v Ξ, h2]
  simp

/-! ### The Lyapunov equation and the Kronecker product -/

open scoped Kronecker in
/-- With `B = I/2 - A` we have `vec(B Ξ + Ξ Bᵀ) = (I ⊗ B + B ⊗ I) vec(Ξ)`, where `vec` stacks the
columns of a matrix. -/
theorem vec_lyapunov (A Ξ : Matrix ι ι ℝ) : (lyapunov A Ξ).vec =
    ((1 : Matrix ι ι ℝ) ⊗ₖ ((1 / 2 : ℝ) • 1 - A) + ((1 / 2 : ℝ) • 1 - A) ⊗ₖ 1).mulVec Ξ.vec := by
  rw [Matrix.add_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_one, mul_one, one_mul, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, lyapunov, Matrix.vec_add]

open scoped Kronecker in
/-- Suppose that `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = 0` has only the solution `Ξ = 0`, and let
`B = I/2 - A`. Then `I ⊗ B + B ⊗ I` is invertible, and the solution of
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = Sig` is given by `vec(Ξ) = (I ⊗ B + B ⊗ I)⁻¹ vec(Sig)`. -/
theorem vec_eq_inv_mulVec_of_lyapunov {A : Matrix ι ι ℝ}
    (h0 : ∀ Δ : Matrix ι ι ℝ, lyapunov A Δ = 0 → Δ = 0) :
    IsUnit ((1 : Matrix ι ι ℝ) ⊗ₖ ((1 / 2 : ℝ) • 1 - A) + ((1 / 2 : ℝ) • 1 - A) ⊗ₖ 1) ∧
      ∀ Ξ Sig : Matrix ι ι ℝ, lyapunov A Ξ = Sig → Ξ.vec =
        ((1 : Matrix ι ι ℝ) ⊗ₖ ((1 / 2 : ℝ) • 1 - A) +
          ((1 / 2 : ℝ) • 1 - A) ⊗ₖ 1)⁻¹.mulVec Sig.vec := by
  have h1 : IsUnit ((1 : Matrix ι ι ℝ) ⊗ₖ ((1 / 2 : ℝ) • 1 - A) +
      ((1 / 2 : ℝ) • 1 - A) ⊗ₖ 1) := by
    refine Matrix.mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero
      (Matrix.mulVecLin _)).2 fun w hw ↦ ?_)
    obtain ⟨Δ, rfl⟩ := Matrix.vec_bijective.2 w
    rw [Matrix.mulVecLin_apply, ← vec_lyapunov, Matrix.vec_eq_zero_iff] at hw
    rw [h0 Δ hw, Matrix.vec_zero]
  refine ⟨h1, fun Ξ Sig h ↦ ?_⟩
  rw [← h, vec_lyapunov, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h1), Matrix.one_mulVec]

end RWSD
