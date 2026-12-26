module

public import RWSD.Linear.ComplexEigenspace
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # The decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u` and the restriction to a subspace

Let `A` be a real `d × d` matrix. We prove the decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u` of the
manuscript and the properties of the corresponding projections `P_s`, `P_c`, `P_u`.

* The space `spectralSubspace A s` is invariant under `A`. The spaces for two disjoint sets `s` and
  `t` have the intersection `{0}`, the space for `s ∪ t` is the sum of the spaces for `s` and `t`,
  and the space for `s = ℝ` is `ℝ^d`.
* `exists_isSpectralProjections`: the projections `P_s`, `P_c`, `P_u` exist. They are unique by
  `IsSpectralProjections.unique`, and they commute with `A` by `IsSpectralProjections.commute`.
* Let `B` be the matrix whose rows are an orthonormal basis of a subspace `E`. Then `B Bᵀ = I`, and
  `Bᵀ B x = x` for `x ∈ E`. If the matrix `P` commutes with `A` and has its values in `E`, then
  `B P A = (B A Bᵀ) (B P)`; see `basisMatrix_mul_mul_eq`.
* `mem_eigenvalues_of_mem_eigenvalues_restrictMatrix`: every eigenvalue `z` of the restriction of
  `A` to `spectralSubspace A s` is an eigenvalue of `A` with `Re z ∈ s`. -/

public section

open Set

namespace RWSD

variable {d : ℕ}

/-- Two matrices are equal if their products with all vectors are equal. -/
theorem ext_mulVec {ι κ : Type*} [Fintype ι] {B C : Matrix κ ι ℝ}
    (h : ∀ x, mulVec B x = mulVec C x) : B = C := by
  classical
  exact Matrix.toEuclideanLin.injective (LinearMap.ext h)

/-! ### The spectral subspaces -/

/-- The space `spectralSubspace A s` is invariant under `A`. -/
theorem mulVec_mem_spectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) {x : Vec d}
    (hx : x ∈ spectralSubspace A s) : mulVec A x ∈ spectralSubspace A s := by
  rw [mem_spectralSubspace_iff, complexify_mulVec]
  exact toLin'_mem_complexSpectralSubspace (mem_spectralSubspace_iff.1 hx)

/-- If `s` and `t` are disjoint, then `spectralSubspace A s ∩ spectralSubspace A t = {0}`. -/
theorem disjoint_spectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) {s t : Set ℝ}
    (hst : Disjoint s t) : Disjoint (spectralSubspace A s) (spectralSubspace A t) := by
  refine Submodule.disjoint_def.2 fun x hs ht ↦ complexify_injective ?_
  rw [map_zero]
  exact Submodule.disjoint_def.1 (disjoint_complexSpectralSubspace A hst) _
    (mem_spectralSubspace_iff.1 hs) (mem_spectralSubspace_iff.1 ht)

/-- The space for the union of `s` and `t` is the sum of the spaces for `s` and `t`. -/
theorem spectralSubspace_union (A : Matrix (Fin d) (Fin d) ℝ) (s t : Set ℝ) :
    spectralSubspace A (s ∪ t) = spectralSubspace A s ⊔ spectralSubspace A t := by
  simp only [spectralSubspace, mem_union, iSup_or, iSup_sup_eq]

/-- The real generalised eigenspaces of `A` span `ℝ^d`. -/
theorem spectralSubspace_univ (A : Matrix (Fin d) (Fin d) ℝ) : spectralSubspace A univ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ mem_spectralSubspace_iff.2 ?_
  rw [complexSpectralSubspace_univ]
  exact Submodule.mem_top

/-- We have `ℝ^d = spectralSubspace A s ⊕ spectralSubspace A sᶜ`. -/
theorem isCompl_spectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    IsCompl (spectralSubspace A s) (spectralSubspace A sᶜ) :=
  ⟨disjoint_spectralSubspace A disjoint_compl_right, codisjoint_iff.2 (by
    rw [← spectralSubspace_union, union_compl_self, spectralSubspace_univ])⟩

/-- Every vector is a sum of vectors in `E_s`, `E_c` and `E_u`. -/
theorem exists_mem_spectralSubspace_add_eq (A : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    ∃ a ∈ spectralSubspace A (Iio (1 / 2)), ∃ b ∈ spectralSubspace A {1 / 2},
      ∃ c ∈ spectralSubspace A (Ioi (1 / 2)), a + b + c = x := by
  have hx : x ∈ spectralSubspace A (Iio (1 / 2) ∪ {1 / 2} ∪ Ioi (1 / 2)) := by
    rw [Iio_union_right, Iic_union_Ioi, spectralSubspace_univ]
    exact Submodule.mem_top
  rw [spectralSubspace_union, spectralSubspace_union] at hx
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  exact ⟨a, ha, b, hb, c, hc, rfl⟩

/-- The decomposition of a vector in `ℝ^d = E_s ⊕ E_c ⊕ E_u` is unique. -/
theorem eq_of_mem_spectralSubspace_of_add_eq {A : Matrix (Fin d) (Fin d) ℝ} {a a' b b' c c' : Vec d}
    (ha : a ∈ spectralSubspace A (Iio (1 / 2))) (hb : b ∈ spectralSubspace A {1 / 2})
    (hc : c ∈ spectralSubspace A (Ioi (1 / 2))) (ha' : a' ∈ spectralSubspace A (Iio (1 / 2)))
    (hb' : b' ∈ spectralSubspace A {1 / 2}) (hc' : c' ∈ spectralSubspace A (Ioi (1 / 2)))
    (h : a + b + c = a' + b' + c') : a = a' ∧ b = b' ∧ c = c' := by
  have h1 : Disjoint (spectralSubspace A (Iio (1 / 2)))
      (spectralSubspace A {1 / 2} ⊔ spectralSubspace A (Ioi (1 / 2))) := by
    rw [← spectralSubspace_union, union_comm, Ioi_union_left]
    exact disjoint_spectralSubspace A (Iio_disjoint_Ici le_rfl)
  have h2 : Disjoint (spectralSubspace A {1 / 2}) (spectralSubspace A (Ioi (1 / 2))) :=
    disjoint_spectralSubspace A (disjoint_singleton_left.2 self_notMem_Ioi)
  have h3 := Submodule.disjoint_iff_add_eq_zero.1 h1 (sub_mem ha ha')
    (Submodule.add_mem_sup (sub_mem hb hb') (sub_mem hc hc')) (by
      rw [← sub_eq_zero] at h
      rw [← h]
      abel)
  have h4 := Submodule.disjoint_iff_add_eq_zero.1 h2 (sub_mem hb hb') (sub_mem hc hc') h3.2
  exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h4.1, sub_eq_zero.1 h4.2⟩

/-! ### The projections -/

/-- The matrix of the projection onto `spectralSubspace A s` along `spectralSubspace A sᶜ`. -/
@[expose] noncomputable def spectralProjection (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm
    ((spectralSubspace A s).projection (spectralSubspace A sᶜ) (isCompl_spectralSubspace A s))

/-- The product of `spectralProjection A s` with a vector is the value of the projection. -/
theorem mulVec_spectralProjection (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) (x : Vec d) :
    mulVec (spectralProjection A s) x =
      (spectralSubspace A s).projection (spectralSubspace A sᶜ) (isCompl_spectralSubspace A s) x :=
  LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) x

/-- The projection has its values in `spectralSubspace A s`. -/
theorem mulVec_spectralProjection_mem (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) (x : Vec d) :
    mulVec (spectralProjection A s) x ∈ spectralSubspace A s := by
  rw [mulVec_spectralProjection]
  exact Submodule.projection_apply_mem _ x

/-- The projection is the identity on `spectralSubspace A s`. -/
theorem mulVec_spectralProjection_eq_self {A : Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ} {x : Vec d}
    (hx : x ∈ spectralSubspace A s) : mulVec (spectralProjection A s) x = x := by
  rw [mulVec_spectralProjection]
  exact Submodule.projection_apply_of_mem_left _ hx

/-- If `s` and `t` are disjoint, then the projection for `s` is zero on `spectralSubspace A t`. -/
theorem mulVec_spectralProjection_eq_zero {A : Matrix (Fin d) (Fin d) ℝ} {s t : Set ℝ} {x : Vec d}
    (hst : Disjoint s t) (hx : x ∈ spectralSubspace A t) :
    mulVec (spectralProjection A s) x = 0 := by
  rw [mulVec_spectralProjection]
  refine Submodule.projection_apply_of_mem_right _ ?_
  rw [← union_eq_self_of_subset_left hst.subset_compl_left, spectralSubspace_union]
  exact Submodule.mem_sup_left hx

/-- The projections `P_s`, `P_c`, `P_u` that belong to `ℝ^d = E_s ⊕ E_c ⊕ E_u` exist. -/
theorem exists_isSpectralProjections (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ, IsSpectralProjections A Ps Pc Pu := by
  refine ⟨spectralProjection A (Iio (1 / 2)), spectralProjection A {1 / 2},
    spectralProjection A (Ioi (1 / 2)), mulVec_spectralProjection_mem A _,
    mulVec_spectralProjection_mem A _, mulVec_spectralProjection_mem A _, ext_mulVec fun x ↦ ?_⟩
  have hsc : Disjoint (Iio (1 / 2 : ℝ)) {1 / 2} := disjoint_singleton_right.2 self_notMem_Iio
  have hcu : Disjoint {(1 / 2 : ℝ)} (Ioi (1 / 2)) := disjoint_singleton_left.2 self_notMem_Ioi
  have hsu : Disjoint (Iio (1 / 2 : ℝ)) (Ioi (1 / 2)) :=
    (Iio_disjoint_Ici le_rfl).mono_right Ioi_subset_Ici_self
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := exists_mem_spectralSubspace_add_eq A x
  simp only [add_mulVec, mulVec_add, one_mulVec, mulVec_spectralProjection_eq_self ha,
    mulVec_spectralProjection_eq_self hb, mulVec_spectralProjection_eq_self hc,
    mulVec_spectralProjection_eq_zero hsc hb, mulVec_spectralProjection_eq_zero hsu hc,
    mulVec_spectralProjection_eq_zero hsc.symm ha, mulVec_spectralProjection_eq_zero hcu hc,
    mulVec_spectralProjection_eq_zero hsu.symm ha, mulVec_spectralProjection_eq_zero hcu.symm hb,
    add_zero, zero_add]

/-- For every `x` we have `x = P_s x + P_c x + P_u x`. -/
theorem IsSpectralProjections.mulVec_add_add {A Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSpectralProjections A Ps Pc Pu) (x : Vec d) :
    mulVec Ps x + mulVec Pc x + mulVec Pu x = x := by
  rw [← add_mulVec, ← add_mulVec, h.add_eq_one, one_mulVec]

/-- The projections `P_s`, `P_c`, `P_u` are uniquely determined by `A`. -/
theorem IsSpectralProjections.unique {A Ps Pc Pu Ps' Pc' Pu' : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSpectralProjections A Ps Pc Pu) (h' : IsSpectralProjections A Ps' Pc' Pu') :
    Ps' = Ps ∧ Pc' = Pc ∧ Pu' = Pu := by
  have H (x : Vec d) := eq_of_mem_spectralSubspace_of_add_eq (h'.mem_stable x)
    (h'.mem_center x) (h'.mem_unstable x) (h.mem_stable x) (h.mem_center x) (h.mem_unstable x)
    ((h'.mulVec_add_add x).trans (h.mulVec_add_add x).symm)
  exact ⟨ext_mulVec fun x ↦ (H x).1, ext_mulVec fun x ↦ (H x).2.1, ext_mulVec fun x ↦ (H x).2.2⟩

/-- The projections `P_s`, `P_c`, `P_u` commute with `A`. -/
theorem IsSpectralProjections.commute {A Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSpectralProjections A Ps Pc Pu) : Commute A Ps ∧ Commute A Pc ∧ Commute A Pu := by
  have H (x : Vec d) := eq_of_mem_spectralSubspace_of_add_eq
    (mulVec_mem_spectralSubspace A _ (h.mem_stable x))
    (mulVec_mem_spectralSubspace A _ (h.mem_center x))
    (mulVec_mem_spectralSubspace A _ (h.mem_unstable x)) (h.mem_stable (mulVec A x))
    (h.mem_center (mulVec A x)) (h.mem_unstable (mulVec A x))
    (by rw [← mulVec_add, ← mulVec_add, h.mulVec_add_add, h.mulVec_add_add])
  simp only [mulVec_mulVec] at H
  exact ⟨ext_mulVec fun x ↦ (H x).1, ext_mulVec fun x ↦ (H x).2.1, ext_mulVec fun x ↦ (H x).2.2⟩

/-- The projections `P_s`, `P_c`, `P_u` are the identity on `E_s`, `E_c` and `E_u`. -/
theorem IsSpectralProjections.mulVec_eq_self {A Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSpectralProjections A Ps Pc Pu) :
    (∀ x ∈ spectralSubspace A (Iio (1 / 2)), mulVec Ps x = x) ∧
      (∀ x ∈ spectralSubspace A {1 / 2}, mulVec Pc x = x) ∧
        ∀ x ∈ spectralSubspace A (Ioi (1 / 2)), mulVec Pu x = x := by
  have H (x : Vec d) {a b c : Vec d} (ha : a ∈ spectralSubspace A (Iio (1 / 2)))
      (hb : b ∈ spectralSubspace A {1 / 2}) (hc : c ∈ spectralSubspace A (Ioi (1 / 2)))
      (hx : x = a + b + c) := eq_of_mem_spectralSubspace_of_add_eq (h.mem_stable x) (h.mem_center x)
    (h.mem_unstable x) ha hb hc ((h.mulVec_add_add x).trans hx)
  exact ⟨fun x hx ↦ (H x hx (zero_mem _) (zero_mem _) (by simp)).1,
    fun x hx ↦ (H x (zero_mem _) hx (zero_mem _) (by simp)).2.1,
    fun x hx ↦ (H x (zero_mem _) (zero_mem _) hx (by simp)).2.2⟩

/-! ### Orthonormal bases of subspaces -/

section BasisMatrix

variable {ι : Type*} [Fintype ι]

/-- If the rows of `B` are an orthonormal basis `b` of a subspace, then `Bᵀ y = ∑ i, y i • b i`. -/
theorem mulVec_basisMatrix_transpose {E : Submodule ℝ (Vec d)} (b : OrthonormalBasis ι ℝ E)
    (y : EuclideanSpace ℝ ι) :
    mulVec (basisMatrix b).transpose y = ∑ i, y i • (b i : Vec d) := by
  ext j
  simp [basisMatrix, mul_comm]

/-- If the rows of `B` are an orthonormal basis of the subspace `E`, then `Bᵀ y ∈ E` for all `y`. -/
theorem mulVec_basisMatrix_transpose_mem {E : Submodule ℝ (Vec d)} (b : OrthonormalBasis ι ℝ E)
    (y : EuclideanSpace ℝ ι) : mulVec (basisMatrix b).transpose y ∈ E := by
  rw [mulVec_basisMatrix_transpose]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b i).2

/-- If the rows of `B` are an orthonormal basis of `spectralSubspace A s`, then for every complex
vector `y` the product `Bᵀ y` belongs to the sum `W(s)` of the generalised eigenspaces `V(z)` with
`Re z ∈ s`. -/
theorem basisMatrix_transpose_map_mulVec_mem {A : Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ}
    (b : OrthonormalBasis ι ℝ (spectralSubspace A s)) (y : ι → ℂ) :
    ((basisMatrix b).transpose.map (algebraMap ℝ ℂ)).mulVec y ∈ complexSpectralSubspace A s := by
  have h : ((basisMatrix b).transpose.map (algebraMap ℝ ℂ)).mulVec y =
      ∑ i, y i • complexify (b i : Vec d) := by
    ext j
    simp [basisMatrix, Matrix.mulVec, dotProduct, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_spectralSubspace_iff.1 (b i).2)

variable [DecidableEq ι]

/-- If the rows of `B` are an orthonormal basis of a subspace, then `B Bᵀ = I`. -/
theorem basisMatrix_mul_transpose {E : Submodule ℝ (Vec d)} (b : OrthonormalBasis ι ℝ E) :
    basisMatrix b * (basisMatrix b).transpose = 1 := by
  ext i j
  rw [Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal i j, Submodule.coe_inner,
    PiLp.inner_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- If the rows of `B` are an orthonormal basis of the subspace `E`, then `Bᵀ B x = x` for all
`x ∈ E`. -/
theorem basisMatrix_transpose_mulVec {E : Submodule ℝ (Vec d)} (b : OrthonormalBasis ι ℝ E)
    {x : Vec d} (hx : x ∈ E) : mulVec (basisMatrix b).transpose (mulVec (basisMatrix b) x) = x := by
  have h : mulVec (basisMatrix b).transpose (b.repr ⟨x, hx⟩) = x := by
    rw [mulVec_basisMatrix_transpose]
    have h1 := congrArg (Subtype.val : E → Vec d) (b.sum_repr ⟨x, hx⟩)
    rwa [Submodule.coe_sum] at h1
  rw [← h, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, basisMatrix_mul_transpose,
    Matrix.mul_one]

/-- If the rows of `B` are an orthonormal basis of the subspace `E` and the columns of `P` belong to
`E`, then `Bᵀ B P = P`. -/
theorem basisMatrix_transpose_mul_mul {κ : Type*} [Fintype κ] {P : Matrix (Fin d) κ ℝ}
    {E : Submodule ℝ (Vec d)} (b : OrthonormalBasis ι ℝ E) (hP : ∀ x, mulVec P x ∈ E) :
    (basisMatrix b).transpose * (basisMatrix b * P) = P :=
  ext_mulVec fun x ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, basisMatrix_transpose_mulVec b (hP x)]

/-- Let the rows of `B` be an orthonormal basis of `E`. If the matrix `P` commutes with `A` and has
its values in `E`, then `B P A = (B A Bᵀ) (B P)`. -/
theorem basisMatrix_mul_mul_eq {A P : Matrix (Fin d) (Fin d) ℝ} {E : Submodule ℝ (Vec d)}
    (b : OrthonormalBasis ι ℝ E) (hP : ∀ x, mulVec P x ∈ E) (hAP : Commute A P) :
    basisMatrix b * P * A = restrictMatrix A b * (basisMatrix b * P) := by
  rw [restrictMatrix, Matrix.mul_assoc _ _ (basisMatrix b * P), basisMatrix_transpose_mul_mul b hP,
    Matrix.mul_assoc, Matrix.mul_assoc, hAP.eq]

/-- Let the rows of `B` be an orthonormal basis of `E`. If `E` is invariant under `A`, then
`A Bᵀ = Bᵀ (B A Bᵀ)`. -/
theorem mul_basisMatrix_transpose {A : Matrix (Fin d) (Fin d) ℝ} {E : Submodule ℝ (Vec d)}
    (b : OrthonormalBasis ι ℝ E) (hA : ∀ x ∈ E, mulVec A x ∈ E) :
    A * (basisMatrix b).transpose = (basisMatrix b).transpose * restrictMatrix A b := by
  rw [restrictMatrix, Matrix.mul_assoc, basisMatrix_transpose_mul_mul b fun x ↦ ?_]
  rw [← mulVec_mulVec]
  exact hA _ (mulVec_basisMatrix_transpose_mem b x)

/-- Every eigenvalue `z` of the restriction of `A` to `spectralSubspace A s` is an eigenvalue of `A`
and satisfies `Re z ∈ s`. -/
theorem mem_eigenvalues_of_mem_eigenvalues_restrictMatrix {A : Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ}
    (b : OrthonormalBasis ι ℝ (spectralSubspace A s)) {z : ℂ}
    (hz : z ∈ eigenvalues (restrictMatrix A b)) : z ∈ eigenvalues A ∧ z.re ∈ s := by
  rw [eigenvalues, ← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  have hyz : ((restrictMatrix A b).map (algebraMap ℝ ℂ)).mulVec y = z • y := hy.apply_eq_smul
  -- `w = Bᵀ y` is an eigenvector of `A` for the eigenvalue `z`
  set w : Fin d → ℂ := ((basisMatrix b).transpose.map (algebraMap ℝ ℂ)).mulVec y with hw
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : ((basisMatrix b).map (algebraMap ℝ ℂ)).mulVec w = y := by
      rw [hw, Matrix.mulVec_mulVec, ← Matrix.map_mul, basisMatrix_mul_transpose]
      simp
    exact hy.2 (by rw [← h1, h0, Matrix.mulVec_zero])
  have hwz : (A.map (algebraMap ℝ ℂ)).mulVec w = z • w := by
    rw [hw, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      mul_basisMatrix_transpose b fun x ↦ mulVec_mem_spectralSubspace A s, Matrix.map_mul,
      ← Matrix.mulVec_mulVec, hyz, Matrix.mulVec_smul]
  have hwe : Module.End.HasEigenvector (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z w :=
    ⟨Module.End.mem_eigenspace_iff.2 hwz, hw0⟩
  refine ⟨?_, ?_⟩
  · rw [eigenvalues, ← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector hwe
  · by_contra hzs
    exact hw0 (Submodule.disjoint_def.1
      (disjoint_complexGenEigenspace_complexSpectralSubspace hzs) w
      (Module.End.eigenspace_le_maxGenEigenspace hwe.1) (basisMatrix_transpose_map_mulVec_mem b y))

end BasisMatrix

end RWSD
