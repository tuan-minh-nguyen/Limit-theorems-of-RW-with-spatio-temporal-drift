module

public import RWSD.Model
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The spectral decomposition of `ℝ^d`

Let `A` be a real `d × d` matrix. For Theorem 1.3 of the manuscript we need the decomposition
`ℝ^d = E_s ⊕ E_c ⊕ E_u`, where `E_s`, `E_c` and `E_u` are the sums of the real generalised
eigenspaces `E(z)` for the eigenvalues `z` with `Re z < 1/2`, `Re z = 1/2` and `Re z > 1/2`.

* `genEigenspace A z` is the real generalised eigenspace `E(z)`: the real vectors in `V(z) + V(z̄)`,
  where `V(z)` is the generalised eigenspace of `A` in `ℂ^d`. If `z` is not an eigenvalue, it is
  zero.
* `spectralSubspace A s` is the sum of the spaces `E(z)` with `Re z ∈ s`. Hence
  `E_s = spectralSubspace A (Iio (1/2))`, `E_c = spectralSubspace A {1/2}` and
  `E_u = spectralSubspace A (Ioi (1/2))`.
* `IsSpectralProjections A Ps Pc Pu`: the matrices `Ps`, `Pc`, `Pu` are the projections that belong
  to the decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u`.
* `basisMatrix b` is the matrix whose rows are the vectors of an orthonormal basis `b` of a
  subspace. The coordinates of a vector `x` of the subspace are the entries of `basisMatrix b x`,
  and the restriction of `A` to an invariant subspace has the matrix `restrictMatrix A b`. -/

@[expose] public section

open Set
open scoped ComplexConjugate

namespace RWSD

variable {d : ℕ}

/-- A vector in `ℝ^d` as a vector in `ℂ^d`. -/
def complexify : Vec d →ₗ[ℝ] (Fin d → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

/-- The generalised eigenspace `V(z)` of the real matrix `A` in `ℂ^d`. -/
noncomputable def complexGenEigenspace (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    Submodule ℂ (Fin d → ℂ) :=
  Module.End.maxGenEigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z

/-- The real generalised eigenspace `E(z)`: the real vectors in `V(z) + V(z̄)`. -/
noncomputable def genEigenspace (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) : Submodule ℝ (Vec d) :=
  ((complexGenEigenspace A z ⊔ complexGenEigenspace A (conj z)).restrictScalars ℝ).comap complexify

/-- The sum of the real generalised eigenspaces `E(z)` with `Re z ∈ s`. -/
noncomputable def spectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    Submodule ℝ (Vec d) :=
  ⨆ (z : ℂ) (_ : z.re ∈ s), genEigenspace A z

/-- The matrices `Ps`, `Pc`, `Pu` are the projections that belong to the decomposition
`ℝ^d = E_s ⊕ E_c ⊕ E_u`: for every `x` we have `x = Ps x + Pc x + Pu x` with `Ps x ∈ E_s`,
`Pc x ∈ E_c` and `Pu x ∈ E_u`. -/
structure IsSpectralProjections (A Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ) : Prop where
  mem_stable : ∀ x, mulVec Ps x ∈ spectralSubspace A (Iio (1 / 2))
  mem_center : ∀ x, mulVec Pc x ∈ spectralSubspace A {1 / 2}
  mem_unstable : ∀ x, mulVec Pu x ∈ spectralSubspace A (Ioi (1 / 2))
  add_eq_one : Ps + Pc + Pu = 1

variable {E : Submodule ℝ (Vec d)} {ι : Type*} [Fintype ι]

/-- The matrix whose rows are the vectors of an orthonormal basis of a subspace `E` of `ℝ^d`. -/
noncomputable def basisMatrix (b : OrthonormalBasis ι ℝ E) : Matrix ι (Fin d) ℝ :=
  fun i j ↦ (b i : Vec d) j

/-- The matrix of the restriction of `A` to the invariant subspace `E` in the orthonormal basis `b`.
Its entries are `⟪b i, A (b j)⟫`. -/
noncomputable def restrictMatrix (A : Matrix (Fin d) (Fin d) ℝ) (b : OrthonormalBasis ι ℝ E) :
    Matrix ι ι ℝ :=
  basisMatrix b * A * (basisMatrix b).transpose

end RWSD
