module

public import RWSD.Model
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! # Matrices acting on Euclidean spaces

Elementary properties of the product `mulVec B x` of a real matrix and a vector, where the vectors
are elements of Euclidean spaces and `‖B‖` is the operator norm. -/

public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

namespace RWSD

variable {ι κ τ : Type*} [Fintype ι]

@[simp]
theorem mulVec_apply (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (a : κ) :
    mulVec B x a = ∑ j, B a j * x j := rfl

@[simp]
theorem mulVec_ofLp (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (mulVec B x).ofLp = B.mulVec x.ofLp := rfl

theorem mulVec_add (B : Matrix κ ι ℝ) (x y : EuclideanSpace ℝ ι) :
    mulVec B (x + y) = mulVec B x + mulVec B y := by
  ext a
  simp [mul_add, Finset.sum_add_distrib]

theorem mulVec_sub (B : Matrix κ ι ℝ) (x y : EuclideanSpace ℝ ι) :
    mulVec B (x - y) = mulVec B x - mulVec B y := by
  ext a
  simp [mul_sub, Finset.sum_sub_distrib]

theorem mulVec_smul (B : Matrix κ ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    mulVec B (c • x) = c • mulVec B x := by
  ext a
  simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem mulVec_zero (B : Matrix κ ι ℝ) : mulVec B (0 : EuclideanSpace ℝ ι) = 0 := by
  ext a
  simp

theorem mulVec_sum (B : Matrix κ ι ℝ) (s : Finset τ) (x : τ → EuclideanSpace ℝ ι) :
    mulVec B (∑ i ∈ s, x i) = ∑ i ∈ s, mulVec B (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem add_mulVec (B C : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVec (B + C) x = mulVec B x + mulVec C x := by
  ext a
  simp [add_mul, Finset.sum_add_distrib]

theorem sub_mulVec (B C : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVec (B - C) x = mulVec B x - mulVec C x := by
  ext a
  simp [sub_mul, Finset.sum_sub_distrib]

theorem smul_mulVec (c : ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVec (c • B) x = c • mulVec B x := by
  ext a
  simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem zero_mulVec (x : EuclideanSpace ℝ ι) : mulVec (0 : Matrix κ ι ℝ) x = 0 := by
  ext a
  simp

@[simp]
theorem one_mulVec [DecidableEq ι] (x : EuclideanSpace ℝ ι) :
    mulVec (1 : Matrix ι ι ℝ) x = x := by
  apply WithLp.ofLp_injective
  simp

theorem mulVec_mulVec [Fintype κ] (B : Matrix τ κ ℝ) (C : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVec B (mulVec C x) = mulVec (B * C) x := by
  apply WithLp.ofLp_injective
  simp

variable [Fintype κ]

theorem continuous_mulVec (B : Matrix κ ι ℝ) : Continuous (mulVec B) := by
  classical
  exact LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin B)

theorem measurable_mulVec (B : Matrix κ ι ℝ) : Measurable (mulVec B) :=
  (continuous_mulVec B).measurable

variable [DecidableEq ι]

theorem norm_mulVec_le (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖mulVec B x‖ ≤ ‖B‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec B x

/-- The product with a matrix as a continuous linear map. -/
@[expose] noncomputable def mulVecCLM (B : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)

@[simp]
theorem mulVecCLM_apply (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    mulVecCLM B x = mulVec B x := rfl

/-- The entries of a matrix are bounded by its operator norm. -/
theorem abs_entry_le_norm (B : Matrix κ ι ℝ) (a : κ) (j : ι) : |B a j| ≤ ‖B‖ := by
  have h := norm_mulVec_le B (PiLp.single 2 j (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_trans (le_of_eq ?_)
    (PiLp.norm_apply_le (mulVec B (PiLp.single 2 j (1 : ℝ))) a)) h
  rw [mulVec_apply]
  simp

/-- The operator norm is bounded by the sum of the absolute values of the entries. -/
theorem norm_le_sum_abs (B : Matrix κ ι ℝ) : ‖B‖ ≤ ∑ a, ∑ j, |B a j| := by
  have h0 : 0 ≤ ∑ a, ∑ j, |B a j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x ↦ ?_
  change ‖mulVec B x‖ ≤ _
  calc ‖mulVec B x‖ ≤ ∑ a, ‖mulVec B x a‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ a, (∑ j, |B a j|) * ‖x‖ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [mulVec_apply, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs]
        gcongr
        exact PiLp.norm_apply_le x j
    _ = (∑ a, ∑ j, |B a j|) * ‖x‖ := by rw [Finset.sum_mul]

omit [DecidableEq ι] in
/-- The limit of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {F : α → Matrix ι ι ℝ}
    {Ξ : Matrix ι ι ℝ} (h : Tendsto F l (𝓝 Ξ)) (hF : ∀ᶠ s in l, (F s).PosSemidef) :
    Ξ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine tendsto_nhds_unique ((continuous_id.matrix_conjTranspose.tendsto Ξ).comp h) ?_
    refine h.congr' ?_
    filter_upwards [hF] with s hs using hs.1.symm
  · have h1 : Continuous fun M : Matrix ι ι ℝ ↦ star x ⬝ᵥ (M.mulVec x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ge_of_tendsto ((h1.tendsto Ξ).comp h) ?_
    filter_upwards [hF] with s hs using hs.dotProduct_mulVec_nonneg x

end RWSD
