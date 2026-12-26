module

public import RWSD.Linear.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # The eigenvalues of a real matrix and the growth of its powers

Let `A` be a real square matrix. If all eigenvalues of `A` have real parts less than `a`, then
`‖e^{sA}‖ ≤ C e^{as}` for all `s ≥ 0`; with `s = log n` this gives `‖n^A‖ ≤ C n^a`.

For the proof we work in a finite-dimensional normed algebra over `ℂ`. If `(M - z)^N X = 0`, then
`e^{sM} X = e^{sz} ∑_{j<N} s^j / j! (M - z)^j X`, and the norm of the right-hand side is at most
`C e^{as}` if `Re z < a`. Since the generalized eigenspaces of the multiplication by `M` span the
algebra, this estimate holds for all `X`, in particular for `X = 1`. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- If `(M - z)^N X = 0`, then `e^{sM} X = e^{sz} ∑_{j<N} s^j / j! (M - z)^j X`. -/
theorem exp_smul_mul_eq_of_pow_mul_eq_zero [CompleteSpace 𝔸] {M X : 𝔸} {z : ℂ} {N : ℕ}
    (hX : (M - algebraMap ℂ 𝔸 z) ^ N * X = 0) (s : ℂ) :
    NormedSpace.exp (s • M) * X = Complex.exp (s * z) •
      ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * s ^ j) • ((M - algebraMap ℂ 𝔸 z) ^ j * X) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  set Y : 𝔸 := M - algebraMap ℂ 𝔸 z with hY
  have h1 : s • M = algebraMap ℂ 𝔸 (s * z) + s • Y := by
    rw [hY, smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    abel
  have h2 : NormedSpace.exp (s • M) = Complex.exp (s * z) • NormedSpace.exp (s • Y) := by
    rw [h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def, Complex.exp_eq_exp_ℂ]
  have h3 : HasSum (fun j : ℕ ↦ ((j.factorial : ℂ)⁻¹ • (s • Y) ^ j) * X)
      (NormedSpace.exp (s • Y) * X) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • Y)).mul_right X
  have h4 : ∀ j ∉ Finset.range N, ((j.factorial : ℂ)⁻¹ • (s • Y) ^ j) * X = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [smul_pow, smul_mul_assoc, smul_mul_assoc, pow_add Y, mul_assoc, hX]
    simp
  have h5 := h3.unique (hasSum_sum_of_ne_finset_zero h4)
  rw [h2, smul_mul_assoc, h5]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, smul_mul_assoc, smul_mul_assoc, smul_smul]

/-- If `(M - z)^N X = 0` and `Re z < a`, then `‖e^{sM} X‖ ≤ C e^{as}` for all `s ≥ 0`. -/
theorem exists_norm_exp_smul_mul_le [CompleteSpace 𝔸] {M X : 𝔸} {z : ℂ} {N : ℕ} {a : ℝ}
    (hX : (M - algebraMap ℂ 𝔸 z) ^ N * X = 0) (hz : z.re < a) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp ((s : ℂ) • M) * X‖ ≤ C * Real.exp (a * s) := by
  set Y : 𝔸 := M - algebraMap ℂ 𝔸 z with hY
  set δ : ℝ := a - z.re with hδ
  have hδ0 : 0 < δ := sub_pos.2 hz
  refine ⟨∑ j ∈ Finset.range N, (δ ^ j)⁻¹ * ‖Y ^ j * X‖, fun s hs ↦ ?_⟩
  rw [exp_smul_mul_eq_of_pow_mul_eq_zero hX, norm_smul, Complex.norm_exp]
  have h1 : ((s : ℂ) * z).re = s * z.re := by simp
  have h2 : ‖∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * (s : ℂ) ^ j) • (Y ^ j * X)‖ ≤
      Real.exp (δ * s) * ∑ j ∈ Finset.range N, (δ ^ j)⁻¹ * ‖Y ^ j * X‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 := Real.pow_div_factorial_le_exp (δ * s) (by positivity) j
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs]
    calc ((j.factorial : ℝ))⁻¹ * s ^ j = (δ * s) ^ j / (j.factorial : ℝ) * (δ ^ j)⁻¹ := by
          rw [mul_pow]
          field_simp
      _ ≤ Real.exp (δ * s) * (δ ^ j)⁻¹ := by gcongr
  calc Real.exp ((s : ℂ) * z).re *
        ‖∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * (s : ℂ) ^ j) • (Y ^ j * X)‖
      ≤ Real.exp (s * z.re) *
        (Real.exp (δ * s) * ∑ j ∈ Finset.range N, (δ ^ j)⁻¹ * ‖Y ^ j * X‖) := by
        rw [h1]
        gcongr
    _ = (∑ j ∈ Finset.range N, (δ ^ j)⁻¹ * ‖Y ^ j * X‖) * Real.exp (a * s) := by
        have h4 : a * s = s * z.re + δ * s := by rw [hδ]; ring
        rw [h4, Real.exp_add]
        ring

/-- Let `M` be an element of a finite-dimensional normed algebra over `ℂ` whose spectrum is
contained in the half-plane `{z | Re z < a}`. Then `‖e^{sM}‖ ≤ C e^{as}` for all `s ≥ 0`. -/
theorem exists_norm_exp_smul_le_of_spectrum [FiniteDimensional ℂ 𝔸] {M : 𝔸} {a : ℝ}
    (hM : ∀ z ∈ spectrum ℂ M, z.re < a) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((s : ℂ) • M)‖ ≤ C * Real.exp (a * s) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℂ 𝔸
  let S : Submodule ℂ 𝔸 :=
    { carrier := {X | ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
        ‖NormedSpace.exp ((s : ℂ) • M) * X‖ ≤ C * Real.exp (a * s)}
      zero_mem' := ⟨0, fun s _ ↦ by simp⟩
      add_mem' := by
        rintro X Y ⟨C, hC⟩ ⟨D, hD⟩
        refine ⟨C + D, fun s hs ↦ ?_⟩
        rw [mul_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hC s hs) (hD s hs))
      smul_mem' := by
        rintro c X ⟨C, hC⟩
        refine ⟨‖c‖ * C, fun s hs ↦ ?_⟩
        rw [mul_smul_comm, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg c) }
  have h1 : ∀ z : ℂ, Module.End.maxGenEigenspace (Algebra.lmul ℂ 𝔸 M) z ≤ S := by
    intro z X hX
    rw [Module.End.mem_maxGenEigenspace] at hX
    obtain ⟨N, hN⟩ := hX
    have h2 : (M - algebraMap ℂ 𝔸 z) ^ N * X = 0 := by
      have h3 : (Algebra.lmul ℂ 𝔸 M - z • (1 : Module.End ℂ 𝔸)) ^ N =
          Algebra.lmul ℂ 𝔸 ((M - algebraMap ℂ 𝔸 z) ^ N) := by
        rw [map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [h3] at hN
      exact hN
    by_cases hz : z ∈ spectrum ℂ M
    · exact exists_norm_exp_smul_mul_le h2 (hM z hz)
    · rw [spectrum.notMem_iff] at hz
      have h4 : IsUnit ((M - algebraMap ℂ 𝔸 z) ^ N) := by
        rw [← neg_sub]
        exact hz.neg.pow N
      rw [(h4.mul_right_eq_zero).1 h2]
      exact S.zero_mem
  have h2 : (1 : 𝔸) ∈ S := by
    have h3 : (⊤ : Submodule ℂ 𝔸) ≤ S := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top (Algebra.lmul ℂ 𝔸 M)]
      exact iSup_le h1
    exact h3 Submodule.mem_top
  obtain ⟨C, hC⟩ := h2
  exact ⟨C, fun s hs ↦ by simpa using hC s hs⟩

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The eigenvalues of a real matrix -/

/-- The set of the eigenvalues of a real matrix is finite. -/
theorem finite_eigenvalues (A : Matrix ι ι ℝ) : (eigenvalues A).Finite :=
  Matrix.finite_spectrum _

/-- If `c < λ_min(A)`, then every eigenvalue of `A` has a real part greater than `c`. -/
theorem lt_re_of_lt_lambdaMin {A : Matrix ι ι ℝ} {c : ℝ} (h : c < lambdaMin A) :
    ∀ z ∈ eigenvalues A, c < z.re := fun z hz ↦
  h.trans_le (csInf_le ((finite_eigenvalues A).image _).bddBelow ⟨z, hz, rfl⟩)

/-- If `λ_max(A) < c`, then every eigenvalue of `A` has a real part less than `c`. -/
theorem re_lt_of_lambdaMax_lt {A : Matrix ι ι ℝ} {c : ℝ} (h : lambdaMax A < c) :
    ∀ z ∈ eigenvalues A, z.re < c := fun z hz ↦
  (le_csSup ((finite_eigenvalues A).image _).bddAbove ⟨z, hz, rfl⟩).trans_lt h

/-- The eigenvalues of `-A` are the negatives of the eigenvalues of `A`. -/
theorem mem_eigenvalues_neg {A : Matrix ι ι ℝ} {z : ℂ} :
    z ∈ eigenvalues (-A) ↔ -z ∈ eigenvalues A := by
  have h : (-A).map (algebraMap ℝ ℂ) = -(A.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp
  rw [eigenvalues, eigenvalues, h, ← spectrum.neg_eq, Set.mem_neg]

/-- If the real parts of all eigenvalues are less than `c`, then they are less than some
`a ∈ (c₀, c)`. -/
theorem exists_lt_of_re_lt {A : Matrix ι ι ℝ} {c₀ c : ℝ} (h0 : c₀ < c)
    (h : ∀ z ∈ eigenvalues A, z.re < c) :
    ∃ a : ℝ, c₀ < a ∧ a < c ∧ ∀ z ∈ eigenvalues A, z.re < a := by
  have h1 : ∀ᶠ a in 𝓝[<] c, ∀ z ∈ eigenvalues A, z.re < a :=
    (eventually_all_finite (finite_eigenvalues A)).2 fun z hz ↦
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (h z hz))
  have h2 : ∀ᶠ a in 𝓝[<] c, c₀ < a := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h0)
  have h3 : ∀ᶠ a in 𝓝[<] c, a < c := self_mem_nhdsWithin
  obtain ⟨a, ha1, ha2, ha3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨a, ha2, ha3, ha1⟩

/-- If the real parts of all eigenvalues are greater than `c`, then they are greater than some
`b > c`. -/
theorem exists_gt_of_lt_re {A : Matrix ι ι ℝ} {c : ℝ} (h : ∀ z ∈ eigenvalues A, c < z.re) :
    ∃ b : ℝ, c < b ∧ ∀ z ∈ eigenvalues A, b < z.re := by
  have h1 : ∀ᶠ b in 𝓝[>] c, ∀ z ∈ eigenvalues A, b < z.re :=
    (eventually_all_finite (finite_eigenvalues A)).2 fun z hz ↦
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (h z hz))
  have h3 : ∀ᶠ b in 𝓝[>] c, c < b := self_mem_nhdsWithin
  obtain ⟨b, hb1, hb2⟩ := (h1.and h3).exists
  exact ⟨b, hb2, hb1⟩

/-! ### The growth of the exponential and of the powers -/

/-- The complexification of the exponential of a real matrix. -/
theorem map_exp_smul (s : ℝ) (A : Matrix ι ι ℝ) :
    (NormedSpace.exp (s • A)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((s : ℂ) • A.map (algebraMap ℝ ℂ)) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have h1 : Continuous ((algebraMap ℝ ℂ).mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) :=
    continuous_id.matrix_map (continuous_algebraMap ℝ ℂ)
  have h2 := NormedSpace.map_exp ((algebraMap ℝ ℂ).mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ)
    h1 (s • A)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h2
  rw [h2]
  congr 1
  ext i j
  simp

/-- The operator norm of a real matrix is bounded by a multiple of the norm of the corresponding
complex matrix. -/
theorem exists_norm_le_norm_map (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ B : Matrix ι ι ℝ, ‖B‖ ≤ c * ‖B.map (algebraMap ℝ ℂ)‖ := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℝ := Complex.reLm.mapMatrix
  obtain ⟨c, hc0, hc⟩ := (LinearMap.toContinuousLinearMap L).bound
  refine ⟨c, hc0.le, fun B ↦ ?_⟩
  have h : LinearMap.toContinuousLinearMap L (B.map (algebraMap ℝ ℂ)) = B := by
    ext i j
    simp [L]
  simpa only [h] using hc (B.map (algebraMap ℝ ℂ))

/-- If the eigenvalues of `A` have real parts less than `a`, then `‖e^{sA}‖ ≤ C e^{as}` for all
`s ≥ 0`. -/
theorem exists_norm_exp_smul_le {A : Matrix ι ι ℝ} {a : ℝ} (ha : ∀ z ∈ eigenvalues A, z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A)‖ ≤ C * Real.exp (a * s) := by
  obtain ⟨C, hC⟩ := exists_norm_exp_smul_le_of_spectrum ha
  obtain ⟨c, hc0, hc⟩ := exists_norm_le_norm_map ι
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 0 le_rfl)
    simpa using h1
  refine ⟨c * C, by positivity, fun s hs ↦ (hc _).trans ?_⟩
  rw [map_exp_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s hs) hc0

/-- If the eigenvalues of `A` have real parts greater than `b`, then `‖e^{-sA}‖ ≤ C e^{-bs}` for
all `s ≥ 0`. -/
theorem exists_norm_exp_neg_smul_le {A : Matrix ι ι ℝ} {b : ℝ}
    (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp ((-s) • A)‖ ≤ C * Real.exp (-b * s) := by
  have h1 : ∀ z ∈ eigenvalues (-A), z.re < -b := by
    intro z hz
    have h2 := hb _ (mem_eigenvalues_neg.1 hz)
    rw [Complex.neg_re] at h2
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_smul_le h1
  refine ⟨C, hC0, fun s hs ↦ ?_⟩
  rw [neg_smul, ← smul_neg]
  exact hC s hs

/-- If the eigenvalues of `A` have real parts less than `a`, then `‖n^A‖ ≤ C n^a` for all
`n ≥ 1`. -/
theorem exists_norm_natPow_le {A : Matrix ι ι ℝ} {a : ℝ} (ha : ∀ z ∈ eigenvalues A, z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖natPow n A‖ ≤ C * (n : ℝ) ^ a := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_smul_le ha
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log n)]
  exact hC _ (Real.log_nonneg hn1)

/-- If the eigenvalues of `A` have real parts greater than `b`, then `‖n^(-A)‖ ≤ C n^(-b)` for all
`n ≥ 1`. -/
theorem exists_norm_natPow_neg_le {A : Matrix ι ι ℝ} {b : ℝ} (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖natPow n (-A)‖ ≤ C * (n : ℝ) ^ (-b) := by
  refine exists_norm_natPow_le fun z hz ↦ ?_
  have h2 := hb _ (mem_eigenvalues_neg.1 hz)
  rw [Complex.neg_re] at h2
  linarith

end RWSD
