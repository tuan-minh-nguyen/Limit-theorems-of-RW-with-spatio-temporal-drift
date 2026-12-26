module

public import RWSD.Linear.SpectralSubspace
public import RWSD.MulVec
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Generalised eigenspaces of a real matrix in `ℝ^d` and in `ℂ^d`

Let `A` be a real `d × d` matrix, and let `V(z)` be its generalised eigenspace in `ℂ^d` for `z ∈ ℂ`.
For a set `s` of real numbers let `W(s)` be the sum of the spaces `V(z)` with `Re z ∈ s`; this is
`complexSpectralSubspace A s`. The main result is `mem_spectralSubspace_iff`: a vector `x ∈ ℝ^d`
belongs to `spectralSubspace A s` if and only if it belongs to `W(s)` as a vector in `ℂ^d`.

Since `A` is real, the complex conjugation of the coordinates commutes with `A` and maps `V(z)` to
`V(z̄)`. Hence the real part of a vector in `V(z)` belongs to `V(z) + V(z̄)`, and the real part of a
vector in `W(s)` belongs to `spectralSubspace A s`.

The spaces `V(z)` are independent and they span `ℂ^d`. Therefore `W(s)` and `W(t)` have the
intersection `{0}` if `s` and `t` are disjoint, and `W(ℝ) = ℂ^d`. -/

public section

open Set
open scoped ComplexConjugate

namespace RWSD

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ} {z : ℂ}

/-! ### Real and complex vectors -/

/-- The real part of a vector in `ℂ^d`, taken in every coordinate. -/
@[expose] def rePart : (Fin d → ℂ) →ₗ[ℝ] Vec d where
  toFun v := WithLp.toLp 2 fun i ↦ (v i).re
  map_add' v w := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp

@[simp]
theorem complexify_apply (x : Vec d) (i : Fin d) : complexify x i = (x i : ℂ) := rfl

@[simp]
theorem rePart_apply (v : Fin d → ℂ) (i : Fin d) : rePart v i = (v i).re := rfl

@[simp]
theorem rePart_complexify (x : Vec d) : rePart (complexify x) = x := by
  ext i
  simp

theorem complexify_injective : Function.Injective (complexify : Vec d →ₗ[ℝ] (Fin d → ℂ)) :=
  Function.LeftInverse.injective rePart_complexify

/-- The real part of `v` is `(v + v̄) / 2`. -/
theorem complexify_rePart (v : Fin d → ℂ) :
    complexify (rePart v) = (2⁻¹ : ℂ) • (v + star v) := by
  ext i
  rw [complexify_apply, rePart_apply, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul,
    Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- For a real vector `x` the product `A x` is the same in `ℝ^d` and in `ℂ^d`. -/
theorem complexify_mulVec (A : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    complexify (mulVec A x) = Matrix.toLin' (A.map (algebraMap ℝ ℂ)) (complexify x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-! ### Complex conjugation -/

/-- The complex conjugation commutes with a real matrix. -/
theorem star_toLin'_map (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℂ) :
    star (Matrix.toLin' (A.map (algebraMap ℝ ℂ)) v) =
      Matrix.toLin' (A.map (algebraMap ℝ ℂ)) (star v) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- The conjugate of `(A - z)^k v` is `(A - z̄)^k v̄`. -/
theorem star_toLin'_map_sub_pow (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) (k : ℕ) (v : Fin d → ℂ) :
    star (((Matrix.toLin' (A.map (algebraMap ℝ ℂ)) - z • 1) ^ k) v) =
      ((Matrix.toLin' (A.map (algebraMap ℝ ℂ)) - conj z • 1) ^ k) (star v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, LinearMap.sub_apply,
      LinearMap.sub_apply, star_sub, star_toLin'_map, LinearMap.smul_apply, LinearMap.smul_apply,
      star_smul]
    rfl

/-- The complex conjugation maps `V(z)` to `V(z̄)`. -/
theorem star_mem_complexGenEigenspace {v : Fin d → ℂ} (hv : v ∈ complexGenEigenspace A z) :
    star v ∈ complexGenEigenspace A (conj z) := by
  rw [complexGenEigenspace, Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  exact ⟨k, by rw [← star_toLin'_map_sub_pow, hk, star_zero]⟩

/-- The real part of a vector in `V(z)` belongs to `E(z)`. -/
theorem rePart_mem_genEigenspace {v : Fin d → ℂ} (hv : v ∈ complexGenEigenspace A z) :
    rePart v ∈ genEigenspace A z := by
  rw [genEigenspace, Submodule.mem_comap, Submodule.restrictScalars_mem, complexify_rePart]
  exact Submodule.smul_mem _ _ (Submodule.add_mem_sup hv (star_mem_complexGenEigenspace hv))

/-! ### Sums of generalised eigenspaces -/

/-- The sum `W(s)` of the generalised eigenspaces `V(z)` in `ℂ^d` with `Re z ∈ s`. -/
@[expose] noncomputable def complexSpectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    Submodule ℂ (Fin d → ℂ) :=
  ⨆ (z : ℂ) (_ : z.re ∈ s), complexGenEigenspace A z

theorem complexGenEigenspace_le_complexSpectralSubspace (hz : z.re ∈ s) :
    complexGenEigenspace A z ≤ complexSpectralSubspace A s :=
  le_iSup₂_of_le z hz le_rfl

/-- The real part of a vector in `W(s)` belongs to `spectralSubspace A s`. -/
theorem rePart_mem_spectralSubspace {v : Fin d → ℂ} (hv : v ∈ complexSpectralSubspace A s) :
    rePart v ∈ spectralSubspace A s := by
  rw [complexSpectralSubspace, iSup_subtype'] at hv
  refine Submodule.iSup_induction _ (motive := fun v ↦ rePart v ∈ spectralSubspace A s) hv
    (fun z v hv ↦ ?_) (by simp) fun v w hv hw ↦ ?_
  · exact le_iSup₂ (f := fun (z : ℂ) (_ : z.re ∈ s) ↦ genEigenspace A z) z.1 z.2
      (rePart_mem_genEigenspace hv)
  · rw [map_add]
    exact add_mem hv hw

/-- A vector `x ∈ ℝ^d` belongs to `spectralSubspace A s` if and only if it belongs to the sum `W(s)`
of the complex generalised eigenspaces `V(z)` with `Re z ∈ s`. -/
theorem mem_spectralSubspace_iff {x : Vec d} :
    x ∈ spectralSubspace A s ↔ complexify x ∈ complexSpectralSubspace A s := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ rePart_complexify x ▸ rePart_mem_spectralSubspace hx⟩
  have h : spectralSubspace A s ≤
      ((complexSpectralSubspace A s).restrictScalars ℝ).comap complexify := by
    refine iSup₂_le fun z hz ↦ Submodule.comap_mono ((Submodule.restrictScalars_le ℝ).2 ?_)
    exact sup_le (complexGenEigenspace_le_complexSpectralSubspace hz)
      (complexGenEigenspace_le_complexSpectralSubspace (by rwa [Complex.conj_re]))
  exact h hx

/-- The generalised eigenspaces `V(z)` span `ℂ^d`. -/
theorem complexSpectralSubspace_univ (A : Matrix (Fin d) (Fin d) ℝ) :
    complexSpectralSubspace A univ = ⊤ := by
  simp only [complexSpectralSubspace, mem_univ, iSup_pos]
  exact Module.End.iSup_maxGenEigenspace_eq_top _

/-- If `s` and `t` are disjoint, then `W(s) ∩ W(t) = {0}`. -/
theorem disjoint_complexSpectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) {s t : Set ℝ}
    (hst : Disjoint s t) :
    Disjoint (complexSpectralSubspace A s) (complexSpectralSubspace A t) :=
  (Module.End.independent_maxGenEigenspace _).disjoint_biSup_biSup (hst.preimage Complex.re)

/-- If `Re z ∉ s`, then `V(z) ∩ W(s) = {0}`. -/
theorem disjoint_complexGenEigenspace_complexSpectralSubspace (hz : z.re ∉ s) :
    Disjoint (complexGenEigenspace A z) (complexSpectralSubspace A s) :=
  (disjoint_complexSpectralSubspace A (disjoint_singleton_left.2 hz)).mono_left
    (complexGenEigenspace_le_complexSpectralSubspace (mem_singleton _))

/-- The space `W(s)` is invariant under `A`. -/
theorem toLin'_mem_complexSpectralSubspace {v : Fin d → ℂ}
    (hv : v ∈ complexSpectralSubspace A s) :
    Matrix.toLin' (A.map (algebraMap ℝ ℂ)) v ∈ complexSpectralSubspace A s := by
  have h : complexSpectralSubspace A s ≤
      (complexSpectralSubspace A s).comap (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) :=
    iSup₂_le fun z hz v hv ↦ complexGenEigenspace_le_complexSpectralSubspace hz
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) z hv)
  exact h hv

end RWSD
