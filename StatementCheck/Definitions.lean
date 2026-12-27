module

public import RWSD

/-! # The definitions of the project and their usual forms

The theorems of this file are not used in the proofs of the main results. They confirm that the
definitions of the library have the intended meaning, and they are used in the files
`Theorems.lean` and `Lemmas.lean`, where the statements of the paper are written out in terms of
Mathlib.

* `isGreatest_lambdaMax` and `isLeast_lambdaMin`: the numbers `λ_max(A)` and `λ_min(A)` are the
  largest and the smallest real part of the eigenvalues of `A`.
* `sqrtMatrix_eq`: the matrix `Sig^(1/2)` is the only positive semidefinite square root of `Sig`.
* `genEigenspace_eq_ker`: the real generalised eigenspace `E(z)` consists of the vectors `x ∈ ℝ^d`
  with `((A - z) (A - z̄))^d x = 0`, and `spectralSubspace_eq` is the corresponding description of
  the spaces `E_s`, `E_c` and `E_u`.
* `existsUnique_isSpectralProjections`: the projections `P_s`, `P_c` and `P_u` exist and are
  unique.
* `exists_homeomorph_skorokhodSpace` and `skorokhodSpace_conditions`: the type `SkorokhodSpace T F`
  is the space of the functions on `[0, T]` that are right-continuous and have left limits, with
  Skorokhod's topology. -/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial RWSD
open scoped ComplexConjugate Matrix.Norms.L2Operator Topology

namespace StatementCheck

/-! ### Eigenvalues -/

section Eigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_re_eigenvalues (A : Matrix ι ι ℝ) :
    (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))).Finite :=
  (finite_eigenvalues A).image _

/-- The number `λ_max(A)` is the largest real part of the eigenvalues of `A`. -/
theorem isGreatest_lambdaMax [Nonempty ι] (A : Matrix ι ι ℝ) :
    IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) (lambdaMax A) := by
  have h1 : (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))).Nonempty :=
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _).image _
  exact ⟨h1.csSup_mem (finite_re_eigenvalues A),
    fun x hx ↦ le_csSup (finite_re_eigenvalues A).bddAbove hx⟩

/-- The number `λ_min(A)` is the smallest real part of the eigenvalues of `A`. -/
theorem isLeast_lambdaMin [Nonempty ι] (A : Matrix ι ι ℝ) :
    IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) (lambdaMin A) := by
  have h1 : (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))).Nonempty :=
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _).image _
  exact ⟨h1.csInf_mem (finite_re_eigenvalues A),
    fun x hx ↦ csInf_le (finite_re_eigenvalues A).bddBelow hx⟩

theorem lambdaMax_eq {A : Matrix ι ι ℝ} {l : ℝ}
    (h : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) l) : lambdaMax A = l :=
  h.csSup_eq

theorem lambdaMin_eq {A : Matrix ι ι ℝ} {l : ℝ}
    (h : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) l) : lambdaMin A = l :=
  h.csInf_eq

end Eigenvalues

variable {d : ℕ}

/-! ### The square root -/

/-- The matrix `Sig^(1/2)` is the only positive semidefinite matrix whose square is `Sig`. -/
theorem sqrtMatrix_eq {Sig root : Matrix (Fin d) (Fin d) ℝ} (h1 : root.PosSemidef)
    (h2 : root * root = Sig) : sqrtMatrix Sig = root := by
  open scoped MatrixOrder in
  exact CFC.sqrt_unique h2 (Matrix.nonneg_iff_posSemidef.2 h1)

/-! ### The real generalised eigenspaces -/

/-- `(X - z) (X - z̄) = (X - Re z)² + (Im z)²`. -/
theorem X_sub_C_mul_X_sub_C_conj (z : ℂ) : (X - C z) * (X - C (conj z)) =
    ((X - C z.re) ^ 2 + C (z.im ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ) := by
  have h1 : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have h2 : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h3 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← C_pow, Complex.I_sq, C_neg, C_1]
  rw [h2]
  nth_rw 1 [h1]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
    Complex.coe_algebraMap, C_add, C_sub, C_mul, C_pow]
  linear_combination -(C (z.im : ℂ)) ^ 2 * h3

/-- The sum `V(z) + V(z̄)` of the generalised eigenspaces in `ℂ^d` is the kernel of
`((A - z) (A - z̄))^d`. -/
theorem complexGenEigenspace_sup_conj (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    complexGenEigenspace A z ⊔ complexGenEigenspace A (conj z) =
      LinearMap.ker (aeval (Matrix.toLin' (A.map (algebraMap ℝ ℂ)))
        (((X - C z) * (X - C (conj z))) ^ d)) := by
  set T : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (A.map (algebraMap ℝ ℂ)) with hT
  have hker : ∀ (w : ℂ) (k : ℕ), LinearMap.ker (aeval T ((X - C w) ^ k)) =
      T.genEigenspace w k := fun w k ↦ by
    rw [Module.End.genEigenspace_nat, map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have hV : ∀ w, complexGenEigenspace A w = LinearMap.ker (aeval T ((X - C w) ^ d)) := fun w ↦ by
    rw [hker]
    refine le_antisymm ?_ ((T.genEigenspace w).monotone le_top)
    have h1 := T.genEigenspace_le_genEigenspace_finrank w ⊤
    rwa [Module.finrank_fin_fun] at h1
  by_cases hz : conj z = z
  · rw [hz, sup_idem, ← pow_two, ← pow_mul, hV, hker, hker]
    refine le_antisymm ((T.genEigenspace z).monotone (by exact_mod_cast (by omega : d ≤ 2 * d))) ?_
    have h1 := T.genEigenspace_le_genEigenspace_finrank z ((2 * d : ℕ) : ℕ∞)
    rwa [Module.finrank_fin_fun] at h1
  · rw [hV, hV, mul_pow]
    refine sup_ker_aeval_eq_ker_aeval_mul_of_coprime T (IsCoprime.pow ?_)
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hz)).isUnit

/-- The real generalised eigenspace `E(z)` is the kernel of the real matrix
`((A - Re z)² + (Im z)²)^d = ((A - z) (A - z̄))^d`. -/
theorem genEigenspace_eq_ker (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    genEigenspace A z = LinearMap.ker (Matrix.toEuclideanLin
      (((A - z.re • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 +
        z.im ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d)) := by
  set M := ((A - z.re • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 +
    z.im ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d with hM
  have h1 : aeval (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (((X - C z) * (X - C (conj z))) ^ d) =
      Matrix.toLin' (M.map (algebraMap ℝ ℂ)) := by
    have h2 : aeval A (((X - C z.re) ^ 2 + C (z.im ^ 2) : ℝ[X]) ^ d) = M := by
      simp [hM, Algebra.algebraMap_eq_smul_one, smul_pow]
    have h3 : A.map (algebraMap ℝ ℂ) = (Algebra.ofId ℝ ℂ).mapMatrix A := rfl
    have h4 : M.map (algebraMap ℝ ℂ) = (Algebra.ofId ℝ ℂ).mapMatrix M := rfl
    change aeval (Matrix.toLinAlgEquiv' (A.map (algebraMap ℝ ℂ))) _ =
      Matrix.toLinAlgEquiv' (M.map (algebraMap ℝ ℂ))
    rw [X_sub_C_mul_X_sub_C_conj, ← Polynomial.map_pow, aeval_algHom_apply, aeval_map_algebraMap,
      h3, aeval_algHom_apply, h2, h4]
  ext x
  rw [genEigenspace, Submodule.mem_comap, Submodule.restrictScalars_mem,
    complexGenEigenspace_sup_conj, LinearMap.mem_ker, h1, ← complexify_mulVec, LinearMap.mem_ker]
  constructor
  · intro h
    exact complexify_injective (h.trans (map_zero _).symm)
  · intro h
    have h2 : mulVec M x = 0 := h
    rw [h2, map_zero]

/-- The spaces `E_s`, `E_c` and `E_u` in terms of the eigenvalues of `A` and of the real matrices
`((A - z) (A - z̄))^d`. -/
theorem spectralSubspace_eq (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    spectralSubspace A s = ⨆ (z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (_ : z.re ∈ s),
      LinearMap.ker (Matrix.toEuclideanLin
        (((A - z.re • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 +
          z.im ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d)) := by
  simp only [← genEigenspace_eq_ker]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_)
    (iSup₂_le fun z _ ↦ iSup_le fun hz ↦ le_iSup₂_of_le z hz le_rfl)
  by_cases h : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))
  · exact le_iSup₂_of_le z h (le_iSup_of_le hz le_rfl)
  · -- there are no generalised eigenvectors for `z` and `z̄`
    have h1 : complexGenEigenspace A z = ⊥ := by
      by_contra h2
      have h3 : Module.End.HasUnifEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z ⊤ := h2
      have h4 : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z :=
        h3.lt zero_lt_one
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at h4
      exact h h4
    have h5 : complexGenEigenspace A (conj z) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
      have h6 := star_mem_complexGenEigenspace hv
      rw [Complex.conj_conj, h1, Submodule.mem_bot, star_eq_zero] at h6
      exact h6
    refine fun x hx ↦ ?_
    rw [genEigenspace, h1, h5, sup_idem, Submodule.mem_comap, Submodule.restrictScalars_mem,
      Submodule.mem_bot] at hx
    rw [complexify_injective (hx.trans (map_zero _).symm)]
    exact Submodule.zero_mem _

/-- The projections `P_s`, `P_c` and `P_u` for the decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u` exist and
are unique. -/
theorem existsUnique_isSpectralProjections (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃! P : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      IsSpectralProjections A P.1 P.2.1 P.2.2 := by
  obtain ⟨Ps, Pc, Pu, h⟩ := exists_isSpectralProjections A
  refine ⟨(Ps, Pc, Pu), h, fun P hP ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.unique hP
  exact Prod.ext h1 (Prod.ext h2 h3)

/-! ### The Skorokhod space -/

/-- Let `D` be a topological space whose points are the functions on `[0, T]` that are
right-continuous and have left limits, and suppose that a set `O` is open if and only if for every
`x ∈ O` there is an `ε > 0` such that `O` contains every `y` with `|λ(t) - t| ≤ ε` and
`d(x(λ(t)), y(t)) ≤ ε` for all `t` and some increasing bijection `λ` of `[0, T]`. Then `D` is
homeomorphic to the Skorokhod space of the library. -/
theorem exists_homeomorph_skorokhodSpace {F D : Type*} [PseudoMetricSpace F] [TopologicalSpace D]
    {T : ℝ} {eval : D → Set.Icc (0 : ℝ) T → F} (h1 : Function.Injective eval)
    (h2 : Set.range eval = {x | ∀ t, ContinuousWithinAt x (Set.Ici t) t ∧
      ∃ y, Filter.Tendsto x (𝓝[<] t) (𝓝 y)})
    (h3 : ∀ O : Set D, IsOpen O ↔ ∀ x ∈ O, ∃ ε : ℝ, 0 < ε ∧ ∀ y,
      (∃ lam : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
        ∀ t, dist (eval x (lam t)) (eval y t) ≤ ε) → y ∈ O) :
    ∃ e : D ≃ₜ SkorokhodSpace T F, ∀ x t, e x t = eval x t := by
  have h4 : ∀ x : D, ∀ t, ContinuousWithinAt (eval x) (Set.Ici t) t ∧
      ∃ y, Filter.Tendsto (eval x) (𝓝[<] t) (𝓝 y) := fun x ↦ by
    have h5 : eval x ∈ Set.range eval := ⟨x, rfl⟩
    rwa [h2] at h5
  obtain ⟨f, hf⟩ : ∃ f : D → SkorokhodSpace T F, ∀ x t, f x t = eval x t :=
    ⟨fun x ↦ ⟨eval x, fun t ↦ (h4 x t).1, fun t ↦ (h4 x t).2⟩, fun _ _ ↦ rfl⟩
  have hf' : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ h1 (funext fun t ↦ by rw [← hf x t, hxy, hf y t]), fun z ↦ ?_⟩
    have h5 : ⇑z ∈ Set.range eval := by
      rw [h2]
      exact fun t ↦ ⟨z.continuousWithinAt_Ici t, z.exists_tendsto_Iio t⟩
    obtain ⟨x, hx⟩ := h5
    exact ⟨x, SkorokhodSpace.ext fun t ↦ by rw [hf, hx]⟩
  refine ⟨(Equiv.ofBijective f hf').toHomeomorph fun s ↦ ?_, hf⟩
  rw [h3, SkorokhodSpace.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨x, rfl⟩ := hf'.2 x
    obtain ⟨ε, hε, h5⟩ := h x hx
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hf'.2 y
    simp only [hf] at hy
    exact h5 y hy
  · intro h x hx
    obtain ⟨ε, hε, h5⟩ := h (f x) hx
    refine ⟨ε, hε, fun y hy ↦ h5 (f y) ?_⟩
    simp only [hf]
    exact hy

/-- The Skorokhod space of the library satisfies the conditions of the theorem
`exists_homeomorph_skorokhodSpace`. Hence there is such a space `D`, and it is determined by the
conditions up to a homeomorphism that preserves the values `x(t)`. -/
theorem skorokhodSpace_conditions (F : Type*) [PseudoMetricSpace F] (T : ℝ) :
    Function.Injective (fun (x : SkorokhodSpace T F) t ↦ x t) ∧
      Set.range (fun (x : SkorokhodSpace T F) t ↦ x t) = {x | ∀ t,
        ContinuousWithinAt x (Set.Ici t) t ∧ ∃ y, Filter.Tendsto x (𝓝[<] t) (𝓝 y)} ∧
      ∀ O : Set (SkorokhodSpace T F), IsOpen O ↔ ∀ x ∈ O, ∃ ε : ℝ, 0 < ε ∧ ∀ y,
        (∃ lam : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
          ∀ t, dist (x (lam t)) (y t) ≤ ε) → y ∈ O := by
  refine ⟨fun x y h ↦ SkorokhodSpace.ext fun t ↦ congrFun h t, ?_,
    fun O ↦ SkorokhodSpace.isOpen_iff⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩ t
    exact ⟨y.continuousWithinAt_Ici t, y.exists_tendsto_Iio t⟩
  · exact fun h ↦ ⟨⟨x, fun t ↦ (h t).1, fun t ↦ (h t).2⟩, rfl⟩

end StatementCheck
