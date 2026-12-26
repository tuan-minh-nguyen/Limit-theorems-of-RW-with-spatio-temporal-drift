module

public import RWSD.SDE.Semigroup
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Uniqueness in law for the limiting equation

Two weak solutions of the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with the drift
`F(x) = -x/2 + H(x)` and with the same initial law have the same finite-dimensional distributions.
Hence they have the same law on the product space of all functions from `[0, ∞)` to `ℝ^d`; see
`IsWeakSolution.map_eq_of_map_zero_eq`. The solutions may live on different probability spaces.

For the proof we show by induction on the number of the times `t_1 < … < t_k ≤ u` that the
expectations `𝔼[1_{X_{t_1} ∈ A_1, …, X_{t_k} ∈ A_k} f(X_u)]` depend only on the initial law. By the
Markov property such an expectation is equal to
`𝔼[1_{X_{t_1} ∈ A_1, …, X_{t_{k-1}} ∈ A_{k-1}} f'(X_{t_k})]` with `f' = 1_{A_k} Q_{u - t_k} f`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RWSD

variable {d : ℕ}

/-! ### Finite-dimensional distributions -/

section FiniteDimensional

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {X B : ℝ≥0 → Ω → Vec d}
  {X' B' : ℝ≥0 → Ω' → Vec d} {A : ℝ≥0 → Set (Vec d)}

/-- The induction step: the Markov property at the time `m`, which is larger than all times in the
finite set `I`. -/
private theorem IsLimitSemigroup.integral_indicator_insert_mul_eq [NeZero d]
    [IsProbabilityMeasure P] (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (hA : ∀ i, MeasurableSet (A i))
    {I : Finset ℝ≥0} {m : ℝ≥0} (hI : ∀ i ∈ I, i < m) (t : ℝ≥0) {f : Vec d → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : ∀ y, |f y| ≤ K) :
    ∫ ω, {ω | ∀ i ∈ insert m I, X i ω ∈ A i}.indicator 1 ω * f (X (m + t) ω) ∂P =
      ∫ ω, {ω | ∀ i ∈ I, X i ω ∈ A i}.indicator 1 ω *
        (A m).indicator (fun y ↦ ∫ z, f z ∂(Q t y)) (X m ω) ∂P := by
  classical
  have hG : MeasurableSet[ℱ m] {ω | ∀ i ∈ insert m I, X i ω ∈ A i} := by
    simp only [Set.ofPred_forall]
    refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_insert.1 hi).elim (fun h ↦ h.le) fun h ↦ (hI i h).le
    exact ((h.measurable i).mono (ℱ.mono him) le_rfl) (hA i)
  have hG1 : Measurable[ℱ m] ({ω | ∀ i ∈ insert m I, X i ω ∈ A i}.indicator (1 : Ω → ℝ)) :=
    measurable_const.indicator hG
  have hG2 (ω : Ω) : |{ω | ∀ i ∈ insert m I, X i ω ∈ A i}.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
    rw [Set.indicator_apply]
    split_ifs <;> simp
  rw [hQ.integral_mul_eq hα hα1 hSig h m t hf hK hG1 hG2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.forall_mem_insert, Pi.one_apply]
  by_cases h1 : X m ω ∈ A m <;> by_cases h2 : ∀ i ∈ I, X i ω ∈ A i <;> simp [h1, h2]

/-- Let `X` and `X'` be weak solutions with the same initial law. If `I` is a finite set of times
with the upper bound `u`, then the expectations of `1_{X_i ∈ A_i for all i ∈ I} f(X_u)` and of
`1_{X'_i ∈ A_i for all i ∈ I} f(X'_u)` agree. -/
private theorem IsLimitSemigroup.integral_indicator_mul_eq_of_map_zero_eq [NeZero d]
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosDef) (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    (h' : IsWeakSolution P' ℱ' (limitDrift α) (sqrtMatrix Sig) X' B')
    (h0 : P.map (X 0) = P'.map (X' 0)) (hA : ∀ i, MeasurableSet (A i)) (I : Finset ℝ≥0) :
    ∀ u : ℝ≥0, (∀ i ∈ I, i ≤ u) → ∀ f : Vec d → ℝ, Measurable f → ∀ K : ℝ, (∀ y, |f y| ≤ K) →
      ∫ ω, {ω | ∀ i ∈ I, X i ω ∈ A i}.indicator 1 ω * f (X u ω) ∂P =
        ∫ ω, {ω | ∀ i ∈ I, X' i ω ∈ A i}.indicator 1 ω * f (X' u ω) ∂P' := by
  induction I using Finset.induction_on_max with
  | empty =>
    intro u _ f hf K _
    have hX : Measurable (X u) := (h.measurable u).mono (ℱ.le u) le_rfl
    have hX' : Measurable (X' u) := (h'.measurable u).mono (ℱ'.le u) le_rfl
    have h1 := hQ.map_add_eq hα hα1 hSig h 0 u
    have h2 := hQ.map_add_eq hα hα1 hSig h' 0 u
    rw [zero_add] at h1 h2
    have h3 : ∫ ω, f (X u ω) ∂P = ∫ ω, f (X' u ω) ∂P' := by
      rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable, h1, h0, ← h2,
        integral_map hX'.aemeasurable hf.aestronglyMeasurable]
    simpa using h3
  | insert m I hI ih =>
    intro u hu f hf K hK
    obtain ⟨t, rfl⟩ := exists_add_of_le (hu m (Finset.mem_insert_self m I))
    have := hQ.isMarkovKernel t
    rw [hQ.integral_indicator_insert_mul_eq hα hα1 hSig h hA hI t hf hK,
      hQ.integral_indicator_insert_mul_eq hα hα1 hSig h' hA hI t hf hK]
    exact ih m (fun i hi ↦ (hI i hi).le) _
      (hf.stronglyMeasurable.integral_kernel.measurable.indicator (hA m)) K fun y ↦ by
        rw [← Real.norm_eq_abs]
        exact (norm_indicator_le_norm_self _ y).trans (abs_integral_le_of_abs_le hK)

/-- The restriction of a process `Z` to a finite set `I` of times belongs to the box `∏ S_i` if and
only if `Z_i ∈ A_i` for all `i ∈ I`, where `A` is an extension of the family `S` to all times. -/
private theorem preimage_restrict_univ_pi {Ω E : Type*} (Z : ℝ≥0 → Ω → E) {I : Finset ℝ≥0}
    {S : I → Set E} {A : ℝ≥0 → Set E} (hA : ∀ (i : ℝ≥0) (hi : i ∈ I), A i = S ⟨i, hi⟩) :
    (fun ω ↦ I.restrict (Z · ω)) ⁻¹' Set.univ.pi S = {ω | ∀ i ∈ I, Z i ω ∈ A i} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_univ_pi, Subtype.forall, Finset.restrict, Set.mem_ofPred_eq]
  exact forall₂_congr fun i hi ↦ by rw [hA i hi]

/-- Two weak solutions with the same initial law have the same finite-dimensional distributions. -/
private theorem IsLimitSemigroup.map_restrict_eq_of_map_zero_eq [NeZero d]
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosDef) (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    (h' : IsWeakSolution P' ℱ' (limitDrift α) (sqrtMatrix Sig) X' B')
    (h0 : P.map (X 0) = P'.map (X' 0)) (I : Finset ℝ≥0) :
    P.map (fun ω ↦ I.restrict (X · ω)) = P'.map (fun ω ↦ I.restrict (X' · ω)) := by
  classical
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  have hX' (r : ℝ≥0) : Measurable (X' r) := (h'.measurable r).mono (ℱ'.le r) le_rfl
  have hm : Measurable fun ω ↦ I.restrict (X · ω) := measurable_pi_lambda _ fun i ↦ hX i
  have hm' : Measurable fun ω ↦ I.restrict (X' · ω) := measurable_pi_lambda _ fun i ↦ hX' i
  have hP := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  have hP' := Measure.isProbabilityMeasure_map (μ := P') hm'.aemeasurable
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ (by simp)
  rintro _ ⟨S, hS, rfl⟩
  have hSm (i : I) : MeasurableSet (S i) := hS i (Set.mem_univ i)
  -- the extension of the family `S` to all times
  let A : ℝ≥0 → Set (Vec d) := fun i ↦ if hi : i ∈ I then S ⟨i, hi⟩ else Set.univ
  have hA (i : ℝ≥0) : MeasurableSet (A i) := by
    by_cases hi : i ∈ I
    · simpa only [A, dif_pos hi] using hSm ⟨i, hi⟩
    · simp only [A, dif_neg hi, MeasurableSet.univ]
  have key := preimage_restrict_univ_pi X (S := S) (A := A) fun i hi ↦ dif_pos hi
  have key' := preimage_restrict_univ_pi X' (S := S) (A := A) fun i hi ↦ dif_pos hi
  have hG : MeasurableSet {ω | ∀ i ∈ I, X i ω ∈ A i} := key ▸ hm (.univ_pi hSm)
  have hG' : MeasurableSet {ω | ∀ i ∈ I, X' i ω ∈ A i} := key' ▸ hm' (.univ_pi hSm)
  have h1 := hQ.integral_indicator_mul_eq_of_map_zero_eq hα hα1 hSig h h' h0 hA I (I.sup id)
    (fun i hi ↦ Finset.le_sup (f := id) hi) (fun _ ↦ 1) measurable_const 1 (by simp)
  simp only [mul_one] at h1
  rw [integral_indicator_one hG, integral_indicator_one hG'] at h1
  rw [Measure.map_apply hm (.univ_pi hSm), Measure.map_apply hm' (.univ_pi hSm), key, key']
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

end FiniteDimensional

/-! ### Uniqueness in law -/

/-- **Uniqueness in law.** Suppose that the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with the
drift `F(x) = -x/2 + H(x)` has a weak solution for every initial law. If `X` and `X'` are weak
solutions, possibly on different probability spaces, and `X_0` and `X'_0` have the same law, then
the processes `X` and `X'` have the same law on the product space of all functions from `[0, ∞)` to
`ℝ^d`. -/
theorem IsWeakSolution.map_eq_of_map_zero_eq [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {X B : ℝ≥0 → Ω → Vec d}
    {X' B' : ℝ≥0 → Ω' → Vec d}
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    (h' : IsWeakSolution P' ℱ' (limitDrift α) (sqrtMatrix Sig) X' B')
    (h0 : P.map (X 0) = P'.map (X' 0)) :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ X' t ω) := by
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 hSig hex
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  have hX' (r : ℝ≥0) : Measurable (X' r) := (h'.measurable r).mono (ℱ'.le r) le_rfl
  have h1 := isProjectiveLimit_map (P := P) (X := X) (measurable_pi_lambda _ hX).aemeasurable
  have h2 := isProjectiveLimit_map (P := P') (X := X') (measurable_pi_lambda _ hX').aemeasurable
  simp_rw [← hQ.map_restrict_eq_of_map_zero_eq hα hα1 hSig h h' h0] at h2
  exact h1.unique h2

end RWSD
