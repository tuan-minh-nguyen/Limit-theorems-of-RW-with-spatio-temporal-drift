module

public import RWSD.Model
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The matrices in the linear case

* `Phi A n` is the product `Φ(n) = ∏_{j=1}^{n-1} (I + A/j)` of Section 3 of the manuscript.
* `lyapunov A Ξ` is the matrix `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ)` in the Lyapunov equation of Theorem 1.2.
* `jordanMatrix m lam` is the complex matrix in Jordan form whose blocks are `lam r I + N`, where
  `N` is the nilpotent matrix of size `m r` with ones on the superdiagonal. The rows and columns are
  indexed by the pairs `⟨r, i⟩` with `i : Fin (m r)`, so that `i` runs from `0` to `m r - 1`.
* `logScale m n` is the diagonal matrix with the entries `(log n)^(m_r - 1/2), …, (log n)^(1/2)` in
  the block `r`. In the row `⟨r, i⟩` the exponent is `coIndex i + 1/2`, where
  `coIndex i = m_r - 1 - i`.
* `criticalMatrix m lam K` is the matrix `𝒱` of Theorem 1.3, where `K` stands for the matrix
  `Q⁻¹ P_c Σ P_cᵀ (Q⁻¹)*`. -/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The products `Φ(n) = ∏_{j=1}^{n-1} (I + A/j)`, with `Φ(0) = Φ(1) = I`. -/
noncomputable def Phi (A : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | n + 1 => (1 + (n : ℝ)⁻¹ • A) * Phi A n

/-- The matrix `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ)`. -/
noncomputable def lyapunov (A Ξ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) - A) * Ξ + Ξ * ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) - A.transpose)

section Jordan

variable {R : ℕ} {m : Fin R → ℕ}

/-- The number `m - 1 - i` of rows below the row `i` of a block of size `m`. -/
def coIndex {k : ℕ} (i : Fin k) : ℕ := k - 1 - i

/-- The last index of a block that contains the index `i`. -/
def blockLast {k : ℕ} (i : Fin k) : Fin k := ⟨k - 1, by have := i.isLt; omega⟩

/-- The Jordan block `z I + N` of size `k`, where `N` has ones on the superdiagonal. -/
def jordanBlock (k : ℕ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦ if i = j then z else if (i : ℕ) + 1 = j then 1 else 0

/-- The matrix in Jordan form with the blocks `lam r I + N` of size `m r`. -/
def jordanMatrix (m : Fin R → ℕ) (lam : Fin R → ℂ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  Matrix.blockDiagonal' fun r ↦ jordanBlock (m r) (lam r)

/-- The diagonal matrix with the entries `(log n)^(m_r - 1/2), …, (log n)^(3/2), (log n)^(1/2)` in
the block `r`. -/
noncomputable def logScale (m : Fin R → ℕ) (n : ℕ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  Matrix.diagonal fun q ↦ ((Real.log n ^ ((coIndex q.2 : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- The matrix `𝒱` of Theorem 1.3 of the manuscript: with `p = m_r - i` and `q = m_s - j` for the
indices `i, j` counted from one, its entry is `(-1)^(p+q) / (p! q! (p+q+1))` times the entry of `K`
at the last indices of the blocks `r` and `s` if `lam r = lam' s`, and `0` otherwise. In the theorem
`lam' = lam`. -/
noncomputable def criticalMatrix (m : Fin R → ℕ) (lam lam' : Fin R → ℂ)
    (K : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  open scoped Classical in
  fun a b ↦ if lam a.1 = lam' b.1 then
    (-1) ^ (coIndex a.2 + coIndex b.2) /
      ((coIndex a.2).factorial * (coIndex b.2).factorial * (coIndex a.2 + coIndex b.2 + 1) : ℂ) *
        K ⟨a.1, blockLast a.2⟩ ⟨b.1, blockLast b.2⟩
  else 0

end Jordan

end RWSD
