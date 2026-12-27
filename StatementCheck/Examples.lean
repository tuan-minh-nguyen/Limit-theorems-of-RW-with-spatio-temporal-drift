module

public import StatementCheck.Definitions
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.Integration

/-! # Walks that satisfy the assumptions

The assumptions of the paper can be satisfied:

* `exists_nonlinearAssumption`: for all `d ≥ 1`, `0 < α < 1` and `β ≥ α` there is a walk that
  satisfies Assumptions 1 and 2 for the matrices `Sig = (L²/d) I` with a sufficiently large `L`;
* `exists_linearAssumption`: for all matrices `A` with `0 < λ_min(A) ≤ λ_max(A) < 1` and all
  positive definite matrices `Sig` there is a walk that satisfies Assumptions 1 and 3;
* `exists_linearAssumption_jordanBlock`: this includes the critical case of Theorem 1.2(c);
* `exists_linearAssumption_rotation`: it also includes the critical case of Theorem 1.3 with two
  eigenvalues that are not real, a complex matrix `Q` and real matrices `D_n`.

For the first walk we choose `L > 0` with `d L^α ≤ L`. If the walk is at the point `s` at the time
`n`, then it moves to `s ± L e_i` with the probabilities `(1 ± d H_i(s) / (L n^β)) / (2 d)` for
`i = 1, …, d`. These numbers are nonnegative, because `‖S_n‖ ≤ L n` and therefore
`d ‖H(S_n)‖ / n^β ≤ d L^α n^(α - β) ≤ L`. The matrix in Assumption 2 is `(L²/d) I`.

The second walk is `S_{n+1} = S_n + A S_n / n + ω_{n+1}`, where `ω_1, ω_2, …` are independent with
the law `N(0, Sig)`.

In Assumption 2 the matrix `Sig` cannot be arbitrary, since the drift is bounded by the conditional
second moments: `rpow_neg_le_trace_rpow` shows that `(tr Sig)^(1-α) ≥ 4^(-β)`. -/

public section

open Filter MeasureTheory ProbabilityTheory RWSD
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace StatementCheck

/-! ### Conditional expectations of functions of two variables -/

/-- If `S` is `ℋ`-measurable and `ξ` is independent of `ℋ`, then
`𝔼[g(S, ξ) | ℋ] = ∫ g(S, v) dν(v)`, where `ν` is the law of `ξ`. -/
theorem condExp_comp_of_indep {Ω E 𝒱 : Type*} [MeasurableSpace E] [MeasurableSpace 𝒱]
    {ℋ m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hℋ : ℋ ≤ m0) {ξ : Ω → 𝒱}
    (hξ : Measurable ξ) (hind : Indep (MeasurableSpace.comap ξ inferInstance) ℋ P) {S : Ω → E}
    (hS : Measurable[ℋ] S) {g : E × 𝒱 → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    P[fun ω ↦ g (S ω, ξ ω) | ℋ] =ᵐ[P] fun ω ↦ ∫ v, g (S ω, v) ∂(P.map ξ) := by
  have hν : IsProbabilityMeasure (P.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  have hS' : Measurable S := hS.mono hℋ le_rfl
  have hG : StronglyMeasurable fun s ↦ ∫ v, g (s, v) ∂(P.map ξ) :=
    hg.stronglyMeasurable.integral_prod_right'
  have hGC : ∀ s, |∫ v, g (s, v) ∂(P.map ξ)| ≤ C := fun s ↦ by
    have h1 := norm_integral_le_of_norm_le_const (μ := P.map ξ) (f := fun v ↦ g (s, v)) (C := C)
      (ae_of_all _ fun v ↦ hC _)
    simpa using h1
  have hbdd : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f P := fun hf hfC ↦
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hfC)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hℋ
    (hbdd (hg.comp (hS'.prodMk hξ)) fun ω ↦ hC _)
    (fun _ _ _ ↦ (hbdd (hG.measurable.comp hS') fun ω ↦ hGC _).integrableOn) (fun A hA _ ↦ ?_)
    (hG.comp_measurable hS).aestronglyMeasurable).symm
  -- the integral over the set `A` in terms of the law of `((𝟙_A, S), ξ)`
  set W : Ω → ℝ × E := fun ω ↦ (A.indicator (fun _ ↦ 1) ω, S ω) with hW
  have hWm : Measurable[ℋ] W := (measurable_const.indicator hA).prodMk hS
  have hWm' : Measurable W := hWm.mono hℋ le_rfl
  have h1 : IndepFun W ξ P := (indep_of_indep_of_le_right hind hWm.comap_le).symm
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hWm'.aemeasurable hξ.aemeasurable).1 h1
  have hA' := hℋ _ hA
  have hgm : Measurable fun x : (ℝ × E) × 𝒱 ↦ x.1.1 * g (x.1.2, x.2) := by fun_prop
  have hind1 : ∀ (f : Ω → ℝ) ω, A.indicator f ω = (W ω).1 * f ω := fun f ω ↦ by
    by_cases hω : ω ∈ A <;> simp [hW, hω]
  have hWP : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hWm'.aemeasurable
  have hint : Integrable (fun x : (ℝ × E) × 𝒱 ↦ x.1.1 * g (x.1.2, x.2))
      ((P.map W).prod (P.map ξ)) := by
    rw [← h2]
    refine (integrable_map_measure hgm.aestronglyMeasurable
      (hWm'.prodMk hξ).aemeasurable).2 ?_
    refine (hbdd (f := A.indicator fun ω ↦ g (S ω, ξ ω))
      ((hg.comp (hS'.prodMk hξ)).indicator hA') fun ω ↦ ?_).congr
      (ae_of_all _ fun ω ↦ hind1 _ ω)
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact hC _
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact (abs_nonneg _).trans (hC (S ω, ξ ω))
  calc ∫ ω in A, ∫ v, g (S ω, v) ∂(P.map ξ) ∂P
      = ∫ ω, (W ω).1 * ∫ v, g ((W ω).2, v) ∂(P.map ξ) ∂P := by
        rw [← integral_indicator hA']
        exact integral_congr_ae (ae_of_all _ fun ω ↦ hind1 _ ω)
    _ = ∫ w, ∫ v, w.1 * g (w.2, v) ∂(P.map ξ) ∂(P.map W) := by
        rw [integral_map hWm'.aemeasurable
          (hint.1.integral_prod_right' : AEStronglyMeasurable (fun w : ℝ × E ↦
            ∫ v, w.1 * g (w.2, v) ∂(P.map ξ)) (P.map W))]
        simp only [integral_const_mul]
    _ = ∫ x, x.1.1 * g (x.1.2, x.2) ∂((P.map W).prod (P.map ξ)) := (integral_prod _ hint).symm
    _ = ∫ ω, (W ω).1 * g (S ω, ξ ω) ∂P := by
        rw [← h2, integral_map (hWm'.prodMk hξ).aemeasurable hgm.aestronglyMeasurable]
    _ = ∫ ω in A, g (S ω, ξ ω) ∂P := by
        rw [← integral_indicator hA']
        exact integral_congr_ae (ae_of_all _ fun ω ↦ (hind1 (fun ω ↦ g (S ω, ξ ω)) ω).symm)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-! ### One step of the first walk -/

/-- For `v = (i, u)` the step is `L e_i` if `u ≤ (1 + d b_i / L) / 2`, and `-L e_i` otherwise. -/
@[expose] noncomputable def signStep (L : ℝ) (b : Vec d) (v : Fin d × ℝ) : Vec d :=
  WithLp.toLp 2 fun a ↦ if v.1 = a then (if v.2 ≤ (1 + d * b a / L) / 2 then L else -L) else 0

/-- The law of `(i, u)`: the variables are independent, `i` is uniformly distributed on
`{0, …, d-1}`, and `u` is uniformly distributed on `[0, 1]`. -/
@[expose] noncomputable def signLaw (d : ℕ) : Measure (Fin d × ℝ) :=
  ((d : ℝ≥0∞)⁻¹ • Measure.count).prod (volume.restrict (Set.Icc 0 1))

theorem signStep_apply (L : ℝ) (b : Vec d) (v : Fin d × ℝ) (a : Fin d) : signStep L b v a =
    if v.1 = a then (if v.2 ≤ (1 + d * b a / L) / 2 then L else -L) else 0 := rfl

theorem norm_signStep {L : ℝ} (hL : 0 < L) (b : Vec d) (v : Fin d × ℝ) : ‖signStep L b v‖ = L := by
  have h1 : ∑ a, ‖signStep L b v a‖ ^ 2 = L ^ 2 := by
    rw [Finset.sum_eq_single v.1]
    · rw [signStep_apply, if_pos rfl]
      split_ifs <;> simp
    · intro a _ ha
      rw [signStep_apply, if_neg ha.symm]
      simp
    · simp
  rw [EuclideanSpace.norm_eq, h1, Real.sqrt_sq hL.le]

theorem abs_signStep_apply_le {L : ℝ} (hL : 0 < L) (b : Vec d) (v : Fin d × ℝ) (a : Fin d) :
    |signStep L b v a| ≤ L := by
  have h := PiLp.norm_apply_le (signStep L b v) a
  rwa [norm_signStep hL, Real.norm_eq_abs] at h

theorem measurable_signStep_apply (L : ℝ) (a : Fin d) :
    Measurable fun x : Vec d × (Fin d × ℝ) ↦ signStep L x.1 x.2 a := by
  have h1 : Measurable fun x : Vec d × (Fin d × ℝ) ↦ x.1 a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp measurable_fst
  have h2 : Measurable fun x : Vec d × (Fin d × ℝ) ↦ x.2.1 := measurable_fst.comp measurable_snd
  have h3 : Measurable fun x : Vec d × (Fin d × ℝ) ↦ x.2.2 := measurable_snd.comp measurable_snd
  have h4 : MeasurableSet {x : Vec d × (Fin d × ℝ) | x.2.1 = a} := h2 (MeasurableSet.singleton a)
  have h5 : MeasurableSet {x : Vec d × (Fin d × ℝ) | x.2.2 ≤ (1 + d * x.1 a / L) / 2} :=
    measurableSet_le h3 (by fun_prop)
  simp only [signStep_apply]
  exact Measurable.ite h4 (Measurable.ite h5 measurable_const measurable_const) measurable_const

theorem measurable_signStep_right (L : ℝ) (b : Vec d) (a : Fin d) :
    Measurable fun v ↦ signStep L b v a :=
  (measurable_signStep_apply L a).comp measurable_prodMk_left

theorem measurable_signStep (L : ℝ) :
    Measurable fun x : Vec d × (Fin d × ℝ) ↦ signStep L x.1 x.2 :=
  (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_lambda _ fun a ↦ measurable_signStep_apply L a)

instance isProbabilityMeasure_restrict :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem isProbabilityMeasure_signLaw (hd : 0 < d) : IsProbabilityMeasure (signLaw d) := by
  have h1 : IsProbabilityMeasure ((d : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d))) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ]
    simp only [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)
  unfold signLaw
  infer_instance

theorem integral_signLaw {f : Fin d × ℝ → ℝ} (hd : 0 < d) (hf : Measurable f) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) :
    ∫ v, f v ∂(signLaw d) = (d : ℝ)⁻¹ * ∑ i, ∫ u in Set.Icc 0 1, f (i, u) := by
  have h1 := isProbabilityMeasure_signLaw hd
  have h2 : Integrable f (signLaw d) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  rw [signLaw] at h2 ⊢
  rw [integral_prod _ h2, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Finset.mul_sum]

theorem integral_ite_le {L p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ u in Set.Icc (0 : ℝ) 1, (if u ≤ p then L else -L) = L * (2 * p - 1) := by
  have h1 : ∀ u : ℝ, (if u ≤ p then L else -L) =
      (Set.Iic p).indicator (fun _ ↦ 2 * L) u - L := fun u ↦ by
    by_cases h : u ≤ p
    · rw [if_pos h, Set.indicator_of_mem (Set.mem_Iic.2 h)]
      ring
    · rw [if_neg h, Set.indicator_of_notMem (fun h1 ↦ h (Set.mem_Iic.1 h1))]
      ring
  have h2 : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hp.2⟩⟩
  simp only [h1]
  rw [integral_sub ((integrable_const _).indicator measurableSet_Iic) (integrable_const _),
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, h2,
    setIntegral_const, setIntegral_const, Real.volume_real_Icc_of_le hp.1,
    Real.volume_real_Icc_of_le zero_le_one]
  simp only [smul_eq_mul]
  ring

/-- The mean of the step is the vector `b`. -/
theorem integral_signStep (hd : 0 < d) {L : ℝ} (hL : 0 < L) {b : Vec d} (hb : ∀ a, |d * b a| ≤ L)
    (a : Fin d) : ∫ v, signStep L b v a ∂(signLaw d) = b a := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [integral_signLaw hd (measurable_signStep_right L b a) fun v ↦ abs_signStep_apply_le hL b v a,
    Finset.sum_eq_single a]
  · have h1 := abs_le.1 (hb a)
    have h2 : (1 + d * b a / L) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h3 : -1 ≤ d * b a / L := by
        rw [le_div_iff₀ hL]
        linarith [h1.1]
      have h4 : d * b a / L ≤ 1 := by
        rw [div_le_iff₀ hL]
        linarith [h1.2]
      constructor <;> linarith
    simp only [signStep_apply, if_true]
    rw [integral_ite_le h2]
    field_simp
    ring
  · intro i _ hi
    simp [signStep_apply, hi]
  · simp

/-- The second moments of the step form the matrix `(L²/d) I`. -/
theorem integral_signStep_mul (hd : 0 < d) {L : ℝ} (hL : 0 < L) (b : Vec d) (a a' : Fin d) :
    ∫ v, signStep L b v a * signStep L b v a' ∂(signLaw d) =
      ((L ^ 2 / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) a a' := by
  have hC : ∀ v, |signStep L b v a * signStep L b v a'| ≤ L * L := fun v ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_signStep_apply_le hL b v a) (abs_signStep_apply_le hL b v a')
      (abs_nonneg _) hL.le
  rw [integral_signLaw hd (f := fun v ↦ signStep L b v a * signStep L b v a')
    ((measurable_signStep_right L b a).mul (measurable_signStep_right L b a')) hC]
  rcases eq_or_ne a a' with rfl | h
  · rw [Finset.sum_eq_single a]
    · have h1 : ∀ u, signStep L b (a, u) a * signStep L b (a, u) a = L ^ 2 := fun u ↦ by
        simp only [signStep_apply, if_true]
        split_ifs <;> ring
      simp only [h1]
      simp
      ring
    · intro i _ hi
      simp [signStep_apply, hi]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      have h1 : ∀ u, signStep L b (i, u) a * signStep L b (i, u) a' = 0 := fun u ↦ by
        simp only [signStep_apply]
        rcases eq_or_ne i a with rfl | hi
        · simp [h]
        · simp [hi]
      simp [h1]

/-! ### The first walk -/

/-- The walk with `S_0 = 0` and the steps `S_{n+1} - S_n = signStep L (H(S_n) / n^β) ξ_{n+1}`. -/
@[expose] noncomputable def signWalk (α β L : ℝ) (ξ : ℕ → Ω → Fin d × ℝ) : ℕ → Ω → Vec d
  | 0, _ => 0
  | n + 1, ω => signWalk α β L ξ n ω +
      signStep L (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) (ξ (n + 1) ω)

/-- The increments of the walk. -/
@[expose] noncomputable def signIncrement (α β L : ℝ) (ξ : ℕ → Ω → Fin d × ℝ) : ℕ → Ω → Vec d
  | 0, _ => 0
  | n + 1, ω => signStep L (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) (ξ (n + 1) ω)

theorem walk_signIncrement (α β L : ℝ) (ξ : ℕ → Ω → Fin d × ℝ) (n : ℕ) (ω : Ω) :
    walk (signIncrement α β L ξ) n ω = signWalk α β L ξ n ω := by
  induction n with
  | zero => rw [walk_zero, signWalk]
  | succ n ih => rw [walk_succ, ih, signWalk, signIncrement]

theorem norm_signWalk_le (α β : ℝ) {L : ℝ} (hL : 0 < L) (ξ : ℕ → Ω → Fin d × ℝ) (n : ℕ) (ω : Ω) :
    ‖signWalk α β L ξ n ω‖ ≤ L * n := by
  induction n with
  | zero => simp [signWalk]
  | succ n ih =>
    rw [signWalk]
    refine (norm_add_le _ _).trans ?_
    rw [norm_signStep hL]
    push_cast
    linarith

/-- The conditional drift is at most `L / d`. -/
theorem abs_mul_drift_le {α β L : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hL : 0 < L)
    (hdL : d * L ^ α ≤ L) (ξ : ℕ → Ω → Fin d × ℝ) (n : ℕ) (ω : Ω) (a : Fin d) :
    |d * (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) a| ≤ L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [signWalk, driftField_zero, hL.le]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ‖driftField α (signWalk α β L ξ n ω)‖ ≤ L ^ α * (n : ℝ) ^ β := by
      rw [norm_driftField hα]
      calc ‖signWalk α β L ξ n ω‖ ^ α ≤ (L * n) ^ α := by
            gcongr
            exact norm_signWalk_le α β hL ξ n ω
        _ = L ^ α * (n : ℝ) ^ α := Real.mul_rpow hL.le (by linarith)
        _ ≤ L ^ α * (n : ℝ) ^ β := by gcongr
    have h2 : ‖((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)‖ ≤ L ^ α := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h1
    have h3 := (PiLp.norm_apply_le (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) a).trans
      h2
    rw [Real.norm_eq_abs] at h3
    rw [abs_mul, Nat.abs_cast]
    calc (d : ℝ) * |(((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) a| ≤ d * L ^ α := by
          gcongr
      _ ≤ L := hdL

theorem measurable_signWalk (α β L : ℝ) {ξ : ℕ → Ω → Fin d × ℝ}
    (hξ : ∀ i, StronglyMeasurable (ξ i)) (n : ℕ) :
    Measurable[Filtration.natural ξ hξ n] (signWalk α β L ξ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable[Filtration.natural ξ hξ (n + 1)] (signWalk α β L ξ n) :=
      ih.mono ((Filtration.natural ξ hξ).mono (Nat.le_succ n)) le_rfl
    have h2 : Measurable[Filtration.natural ξ hξ (n + 1)] (ξ (n + 1)) :=
      (Filtration.stronglyAdapted_natural hξ (n + 1)).measurable
    exact h1.add ((measurable_signStep L).comp
      ((Measurable.const_smul (M := ℝ) ((measurable_driftField α).comp h1) _).prodMk h2))

theorem measurable_signIncrement (α β L : ℝ) {ξ : ℕ → Ω → Fin d × ℝ}
    (hξ : ∀ i, StronglyMeasurable (ξ i)) (n : ℕ) :
    Measurable[Filtration.natural ξ hξ n] (signIncrement α β L ξ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    have h1 : Measurable[Filtration.natural ξ hξ (n + 1)] (signWalk α β L ξ n) :=
      (measurable_signWalk α β L hξ n).mono ((Filtration.natural ξ hξ).mono (Nat.le_succ n)) le_rfl
    have h2 : Measurable[Filtration.natural ξ hξ (n + 1)] (ξ (n + 1)) :=
      (Filtration.stronglyAdapted_natural hξ (n + 1)).measurable
    exact (measurable_signStep L).comp
      ((Measurable.const_smul (M := ℝ) ((measurable_driftField α).comp h1) _).prodMk h2)

/-- **Assumptions 1 and 2 can be satisfied.** Let `d ≥ 1` and `0 < α ≤ β`, and let `L` be a positive
number with `d L^α ≤ L`. There is a walk that satisfies the assumptions for `Sig = (L²/d) I`. If
`α < 1`, then every `L ≥ d^(1/(1-α))` is admissible, see `mul_rpow_le_of_le`. -/
theorem exists_nonlinearAssumption (d_pos : 1 ≤ d) {α β L : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hL : 0 < L) (hdL : d * L ^ α ≤ L) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n)),
      MomentAssumption P X ∧
        NonlinearAssumption P (history X hX) X α β ((L ^ 2 / d) • 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast d_pos
  have hprob := isProbabilityMeasure_signLaw (d := d) d_pos
  obtain ⟨Ω, m0, P, ξ, hξ, hlaw, hind, hP⟩ := exists_iid ℕ (signLaw d)
  have hξ' : ∀ i, StronglyMeasurable (ξ i) := fun i ↦ (hξ i).stronglyMeasurable
  set X := signIncrement α β L ξ with hXdef
  have hX : ∀ n, Measurable (X n) := fun n ↦
    (measurable_signIncrement α β L hξ' n).mono ((Filtration.natural ξ hξ').le n) le_rfl
  have hle : ∀ n, history X hX n ≤ Filtration.natural ξ hξ' n := fun n ↦
    iSup₂_le fun k hk ↦ ((measurable_signIncrement α β L hξ' k).mono
      ((Filtration.natural ξ hξ').mono (Finset.mem_Icc.1 hk).2) le_rfl).comap_le
  -- the drift is measurable with respect to the history of the walk
  have hD : ∀ n, Measurable[history X hX n]
      fun ω ↦ ((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω) := fun n ↦ by
    have h1 : Measurable[history X hX n] (signWalk α β L ξ n) := by
      have h2 := measurable_walk_history hX (le_refl n)
      rwa [show walk X n = signWalk α β L ξ n from funext (walk_signIncrement α β L ξ n)] at h2
    exact Measurable.const_smul (M := ℝ) ((measurable_driftField α).comp h1) _
  -- `ξ_{n+1}` is independent of `ξ_1, …, ξ_n`
  have hindep : ∀ n, Indep (MeasurableSpace.comap (ξ (n + 1)) inferInstance)
      (Filtration.natural ξ hξ' n) P := fun n ↦ by
    have h1 : Indep (⨆ k ∈ ({n + 1} : Set ℕ), MeasurableSpace.comap (ξ k) inferInstance)
        (⨆ k ∈ {k | k ≤ n}, MeasurableSpace.comap (ξ k) inferInstance) P :=
      indep_iSup_of_disjoint (fun k ↦ (hξ k).comap_le) hind (by simp)
    rwa [iSup_singleton] at h1
  -- conditional expectations of functions of the step
  have hcond : ∀ (n : ℕ) {f : Vec d → ℝ}, Measurable f → (∀ b v, |f (signStep L b v)| ≤ L + L * L) →
      P[fun ω ↦ f (X (n + 1) ω) | history X hX n] =ᵐ[P] fun ω ↦ ∫ v, f (signStep L
        (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) v) ∂(signLaw d) := by
    intro n f hf hfL
    have h1 := condExp_comp_of_indep ((history X hX).le n) (hξ (n + 1))
      (indep_of_indep_of_le_right (hindep n) (hle n)) (hD n) (g := fun x ↦ f (signStep L x.1 x.2))
      (hf.comp (measurable_signStep L)) (C := L + L * L) fun x ↦ hfL _ _
    rwa [(hlaw (n + 1)).map_eq] at h1
  have hcoord : ∀ a : Fin d, Measurable fun x : Vec d ↦ x a := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
  have hLL : 0 ≤ L * L := by positivity
  have hXi : ∀ n, Integrable (X n) P := fun n ↦ by
    refine (integrable_const L).mono' (hX n).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    cases n with
    | zero => simp [hXdef, signIncrement, hL.le]
    | succ n => exact (norm_signStep hL _ _).le
  -- the conditional drift
  have hdrift : ∀ n, P[X (n + 1) | history X hX n] =ᵐ[P]
      fun ω ↦ ((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω) := by
    intro n
    have h1 : ∀ a : Fin d, ∀ᵐ ω ∂P, (P[X (n + 1) | history X hX n]) ω a =
        (((n : ℝ) ^ β)⁻¹ • driftField α (signWalk α β L ξ n ω)) a := by
      intro a
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_condExp_comm (m := history X hX n)
        (hXi (n + 1))
      filter_upwards [h2, hcond n (hcoord a) fun b v ↦
        (abs_signStep_apply_le hL b v a).trans (by linarith)] with ω h3 h4
      calc (P[X (n + 1) | history X hX n]) ω a
          = (P[fun ω ↦ X (n + 1) ω a | history X hX n]) ω := h3
        _ = _ := h4
        _ = _ := integral_signStep d_pos hL (abs_mul_drift_le hα hαβ hL hdL ξ n ω) a
    filter_upwards [ae_all_iff.2 h1] with ω hω
    ext a
    exact hω a
  refine ⟨Ω, m0, P, hP, X, hX, ⟨?_, 3, by norm_num, ?_⟩, ⟨?_, fun n _ ↦ ?_,
    fun n _ a b ↦ ?_⟩⟩
  · -- `𝔼[X_1] = 0`
    have h1 : ∫ ω, X 1 ω ∂P = ∫ ω, (P[X (0 + 1) | history X hX 0]) ω ∂P :=
      (integral_condExp ((history X hX).le 0)).symm
    rw [h1, integral_congr_ae (hdrift 0)]
    simp [signWalk, driftField_zero]
  · -- the third moments
    refine lt_of_le_of_lt (iSup₂_le fun n hn ↦ ?_) (ENNReal.ofReal_lt_top (r := L ^ (3 : ℝ)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : ∀ ω, ‖X (k + 1) ω‖ₑ ^ (3 : ℝ) = ENNReal.ofReal (L ^ (3 : ℝ)) := fun ω ↦ by
      rw [← ofReal_norm, show ‖X (k + 1) ω‖ = L from norm_signStep hL _ _,
        ENNReal.ofReal_rpow_of_nonneg hL.le (by norm_num)]
    simp [h1]
  · exact Matrix.PosDef.one.smul (by positivity)
  · filter_upwards [hdrift n] with ω hω
    rw [hω, walk_signIncrement]
  · filter_upwards [hcond n ((hcoord a).mul (hcoord b)) fun b' v ↦ by
      rw [Pi.mul_apply, abs_mul]
      have h1 := mul_le_mul (abs_signStep_apply_le hL b' v a) (abs_signStep_apply_le hL b' v b)
        (abs_nonneg _) hL.le
      linarith] with ω hω
    exact hω.trans (integral_signStep_mul d_pos hL _ a b)

/-- The condition on `L` in the previous theorem holds for all `L ≥ d^(1/(1-α))`. -/
theorem mul_rpow_le_of_le (d_pos : 1 ≤ d) {α L : ℝ} (hα1 : α < 1)
    (hL : (d : ℝ) ^ (1 / (1 - α)) ≤ L) : d * L ^ α ≤ L := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast d_pos
  have h1 : 0 < 1 - α := by linarith
  have hL0 : 0 < L := (Real.rpow_pos_of_pos hd0 _).trans_le hL
  have h2 : (d : ℝ) ≤ L ^ (1 - α) := by
    calc (d : ℝ) = ((d : ℝ) ^ (1 / (1 - α))) ^ (1 - α) := by
          rw [← Real.rpow_mul hd0.le, one_div_mul_cancel h1.ne', Real.rpow_one]
      _ ≤ L ^ (1 - α) := by gcongr
  calc d * L ^ α ≤ L ^ (1 - α) * L ^ α := by gcongr
    _ = L := by rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]

/-! ### The second walk -/

/-- The walk with `S_0 = 0` and `S_{n+1} = S_n + A S_n / n + ω_{n+1}`. -/
@[expose] noncomputable def gaussianWalk (A : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (ℕ → Vec d) → Vec d
  | 0, _ => 0
  | n + 1, ω => gaussianWalk A n ω + ((n : ℝ)⁻¹ • mulVec A (gaussianWalk A n ω) + ω (n + 1))

/-- The increments of the walk. -/
@[expose] noncomputable def gaussianIncrement (A : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → (ℕ → Vec d) → Vec d
  | 0, _ => 0
  | n + 1, ω => (n : ℝ)⁻¹ • mulVec A (gaussianWalk A n ω) + ω (n + 1)

theorem walk_gaussianIncrement (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : ℕ → Vec d) :
    walk (gaussianIncrement A) n ω = gaussianWalk A n ω := by
  induction n with
  | zero => rw [walk_zero, gaussianWalk]
  | succ n ih => rw [walk_succ, ih, gaussianWalk, gaussianIncrement]

/-- The noise of the walk is the sequence `ω_1, ω_2, …`. -/
theorem noise_gaussianIncrement (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (ω : ℕ → Vec d) :
    noise (gaussianIncrement A) (linearDrift A (gaussianIncrement A)) (n + 1) ω = ω (n + 1) := by
  rw [noise_succ, linearDrift, walk_gaussianIncrement, gaussianIncrement, add_sub_cancel_left]

theorem measurable_gaussianWalk (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Measurable[GaussianScheme.filtration d n] (gaussianWalk A n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable[GaussianScheme.filtration d (n + 1)] (gaussianWalk A n) :=
      ih.mono ((GaussianScheme.filtration d).mono (Nat.le_succ n)) le_rfl
    exact h1.add ((Measurable.const_smul (M := ℝ) ((measurable_mulVec A).comp h1) _).add
      (GaussianScheme.measurable_coord le_rfl))

theorem measurable_gaussianIncrement (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Measurable[GaussianScheme.filtration d n] (gaussianIncrement A n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    have h1 : Measurable[GaussianScheme.filtration d (n + 1)] (gaussianWalk A n) :=
      (measurable_gaussianWalk A n).mono ((GaussianScheme.filtration d).mono (Nat.le_succ n)) le_rfl
    exact (Measurable.const_smul (M := ℝ) ((measurable_mulVec A).comp h1) _).add
      (GaussianScheme.measurable_coord le_rfl)

/-- `∑_{k ≤ n} (n/k)^a ≤ n / (1 - a)` for `0 ≤ a < 1`. -/
theorem sum_div_rpow_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / k) ^ a ≤ n / (1 - a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / k) ^ a
      = (n : ℝ) ^ a * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.div_rpow hn0.le (Nat.cast_nonneg k), Real.rpow_neg (Nat.cast_nonneg k),
          div_eq_mul_inv]
    _ ≤ (n : ℝ) ^ a * ((n : ℝ) ^ (1 - a) / (1 - a)) := by
        gcongr
        exact sum_rpow_neg_le ha0 ha1 n
    _ = n / (1 - a) := by
        rw [← mul_div_assoc, ← Real.rpow_add hn0]
        simp

/-- **Assumptions 1 and 3 can be satisfied** for every positive definite matrix `Sig` and every
matrix `A` with `0 < λ_min(A) ≤ λ_max(A) < 1`. -/
theorem exists_linearAssumption {A Sig : Matrix (Fin d) (Fin d) ℝ} (hA : 0 < lambdaMin A)
    (hA1 : lambdaMax A < 1) (hSig : Sig.PosDef) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n)),
      MomentAssumption P X ∧ LinearAssumption P (history X hX) X A Sig := by
  set γ : Measure (Vec d) := multivariateGaussian 0 Sig with hγ
  set P : Measure (ℕ → Vec d) := GaussianScheme.law γ Sig with hP
  set X := gaussianIncrement A with hXdef
  have hX : ∀ n, Measurable (X n) := fun n ↦
    (measurable_gaussianIncrement A n).mono ((GaussianScheme.filtration d).le n) le_rfl
  have hle : ∀ n, history X hX n ≤ GaussianScheme.filtration d n := fun n ↦
    iSup₂_le fun k hk ↦ ((measurable_gaussianIncrement A k).mono
      ((GaussianScheme.filtration d).mono (Finset.mem_Icc.1 hk).2) le_rfl).comap_le
  have hpos := lt_re_of_lt_lambdaMin hA
  have hDm : ∀ n, Measurable[history X hX n] (linearDrift A X n) := fun n ↦
    Measurable.const_smul (M := ℝ)
      ((measurable_mulVec A).comp (measurable_walk_history hX le_rfl)) _
  -- conditional expectations of functions of the noise
  have hcond : ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : Vec d → E}, StronglyMeasurable f →
        P[fun ω ↦ f (ω (n + 1)) | history X hX n] =ᵐ[P] fun _ ↦ ∫ w, f w ∂γ := by
    intro n E _ _ _ f hf
    rw [← GaussianScheme.integral_comp_coord_succ γ Sig hf n]
    exact condExp_indep_eq (measurable_pi_apply (n + 1)).comap_le ((history X hX).le n)
      (hf.comp_measurable (comap_measurable fun ω : ℕ → Vec d ↦ ω (n + 1)))
      (indep_of_indep_of_le_right (GaussianScheme.indep_coord_succ γ Sig n) (hle n))
  have hγ0 : ∫ w : Vec d, w ∂γ = 0 := by simp [hγ]
  -- the fourth moments
  obtain ⟨K, hK, hK1⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n, eLpNorm (X (n + 1)) ((4 : ℝ≥0) : ℝ≥0∞) P ≤ K := by
    set K₀ := eLpNorm (fun w : Vec d ↦ w) ((4 : ℝ≥0) : ℝ≥0∞) γ with hK₀
    have hK₀1 : K₀ ≠ ∞ :=
      (IsGaussian.memLp_id γ ((4 : ℝ≥0) : ℝ≥0∞) ENNReal.coe_ne_top).eLpNorm_ne_top
    have hωm : ∀ n, AEStronglyMeasurable (fun ω : ℕ → Vec d ↦ ω n) P := fun n ↦
      (measurable_pi_apply n).aestronglyMeasurable
    have hω : ∀ n, eLpNorm (fun ω : ℕ → Vec d ↦ ω (n + 1)) ((4 : ℝ≥0) : ℝ≥0∞) P = K₀ := fun n ↦
      eLpNorm_comp_measurePreserving (g := fun w : Vec d ↦ w)
        measurable_id.aestronglyMeasurable (GaussianScheme.measurePreserving_coord_succ γ Sig n)
    -- the bound `‖S_n‖₄ ≤ C n / (1 - a) ‖ω_1‖₄`
    set a := max 0 ((1 + lambdaMax A) / 2) with ha
    have ha0 : 0 ≤ a := le_max_left _ _
    have ha1 : a < 1 := max_lt one_pos (by linarith)
    have ha2 : lambdaMax A < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le hpos (re_lt_of_lambdaMax_lt ha2)
    have hS : ∀ n, eLpNorm (walk X n) ((4 : ℝ≥0) : ℝ≥0∞) P ≤
        ENNReal.ofReal (C * (n / (1 - a))) * K₀ := by
      intro n
      have h1 : walk X n = ∑ k ∈ Finset.Icc 1 n,
          fun ω : ℕ → Vec d ↦ mulVec (Phi A n * (Phi A k)⁻¹) (ω k) := by
        funext ω
        have h2 := mulVec_walk_eq_sum (X := X) (A := A) (R := 1) (A' := A) (by simp) hpos n ω
        rw [one_mulVec] at h2
        rw [h2, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
        rw [Matrix.mul_one, noise_gaussianIncrement]
      rw [h1]
      have h4 : (1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast (by norm_num : (1 : ℝ≥0) ≤ 4)
      have h5 : ∀ k ∈ Finset.Icc 1 n, AEStronglyMeasurable
          (fun ω : ℕ → Vec d ↦ mulVec (Phi A n * (Phi A k)⁻¹) (ω k)) P := fun k _ ↦
        ((measurable_mulVec (Phi A n * (Phi A k)⁻¹)).comp
          (measurable_pi_apply k)).aestronglyMeasurable
      refine (eLpNorm_sum_le h5 h4).trans ?_
      calc ∑ k ∈ Finset.Icc 1 n, eLpNorm (fun ω : ℕ → Vec d ↦
              mulVec (Phi A n * (Phi A k)⁻¹) (ω k)) ((4 : ℝ≥0) : ℝ≥0∞) P
          ≤ ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (C * ((n : ℝ) / k) ^ a) * K₀ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
            rw [← hω j]
            refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun ω ↦ ?_) _
            refine (norm_mulVec_le _ _).trans ?_
            gcongr
            exact hC (j + 1) n hk1 hkn
        _ = ENNReal.ofReal (C * ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / k) ^ a) * K₀ := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
              Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact sum_div_rpow_le ha0 ha1 n
    have h1a : 0 < 1 - a := by linarith
    refine ⟨ENNReal.ofReal (‖A‖ * (C / (1 - a))) * K₀ + K₀,
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀1, hK₀1⟩, fun n ↦ ?_⟩
    have h1 : X (n + 1) = linearDrift A X n + fun ω ↦ ω (n + 1) := by
      funext ω
      rw [Pi.add_apply, linearDrift, walk_gaussianIncrement]
      rfl
    rw [h1]
    refine (eLpNorm_add_le ((hDm n).mono ((history X hX).le n) le_rfl).aestronglyMeasurable
      (hωm _) (by norm_num)).trans (add_le_add ?_ (hω n).le)
    have h2 : eLpNorm (linearDrift A X n) ((4 : ℝ≥0) : ℝ≥0∞) P ≤
        ENNReal.ofReal ((n : ℝ)⁻¹ * ‖A‖) * eLpNorm (walk X n) ((4 : ℝ≥0) : ℝ≥0∞) P := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun ω ↦ ?_) _
      rw [linearDrift, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      gcongr
      exact norm_mulVec_le A _
    refine h2.trans ((mul_le_mul_right (hS n) _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr ENNReal.ofReal ?_ * _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
      positivity
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      refine le_of_eq ?_
      field_simp
  have hXL : ∀ n, MemLp (X (n + 1)) ((4 : ℝ≥0) : ℝ≥0∞) P := fun n ↦
    ⟨(hX _).aestronglyMeasurable, (hK1 n).trans_lt hK.lt_top⟩
  have hm : MomentAssumption P X := by
    refine ⟨?_, 4, by norm_num, ?_⟩
    · have h1 : X 1 = fun ω ↦ ω (0 + 1) := by
        funext ω
        simp [hXdef, gaussianIncrement]
      rw [h1, GaussianScheme.integral_comp_coord_succ γ Sig (f := fun w ↦ w)
        measurable_id.stronglyMeasurable 0]
      exact hγ0
    · refine lt_of_le_of_lt (iSup₂_le fun n hn ↦ ?_) (ENNReal.rpow_lt_top_of_nonneg
        (NNReal.coe_nonneg 4) hK)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := X (k + 1)) (p := 4) (by norm_num)
      rw [show (4 : ℝ) = ((4 : ℝ≥0) : ℝ) by norm_num, ← h1]
      exact ENNReal.rpow_le_rpow (hK1 k) (NNReal.coe_nonneg 4)
  -- the conditional drift
  have hD : IsDrift P X hX (linearDrift A X) := by
    refine ⟨hDm, fun n ↦ ?_⟩
    have h1 : X (n + 1) = linearDrift A X n + fun ω ↦ ω (n + 1) := by
      funext ω
      rw [Pi.add_apply, linearDrift, walk_gaussianIncrement]
      rfl
    have h2 : Integrable (fun ω : ℕ → Vec d ↦ ω (n + 1)) P :=
      (GaussianScheme.measurePreserving_coord_succ γ Sig n).integrable_comp_of_integrable
        ((IsGaussian.memLp_two_id (μ := γ)).integrable one_le_two)
    have h3 : Integrable (linearDrift A X n) P := by
      have h4 := ((hXL n).integrable (by norm_num)).sub h2
      rwa [h1, add_sub_cancel_right] at h4
    have h4 : P[linearDrift A X n | history X hX n] = linearDrift A X n :=
      condExp_of_stronglyMeasurable ((history X hX).le n) (hDm n).stronglyMeasurable h3
    have h5 := hcond n (f := fun w : Vec d ↦ w) measurable_id.stronglyMeasurable
    rw [h1]
    filter_upwards [condExp_add h3 h2 (history X hX n), h5] with ω h6 h7
    rw [h6, Pi.add_apply, h4, h7, hγ0, add_zero]
  refine ⟨ℕ → Vec d, inferInstance, P, inferInstance, X, hX, hm, hA, hA1, hSig,
    fun n _ ↦ hD.condExp_eq n,
    fun n ω ↦ Matrix.of fun i j ↦ linearDrift A X n ω i * linearDrift A X n ω j,
    fun n _ i j ↦ ?_, fun n _ i j ↦ ?_, ?_⟩
  · -- measurability
    have h1 : ∀ i : Fin d, Measurable[history X hX n] fun ω ↦ linearDrift A X n ω i := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hDm n)
    exact (h1 i).mul (h1 j)
  · -- the conditional covariance matrix
    have h1 := hcond n (f := fun w : Vec d ↦ w i * w j)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).stronglyMeasurable)
    filter_upwards [h1, hD.condExp_noise_mul hm n i j] with ω h2 h3
    have h4 : (fun ω : ℕ → Vec d ↦ noise X (linearDrift A X) (n + 1) ω i *
        noise X (linearDrift A X) (n + 1) ω j) = fun ω ↦ ω (n + 1) i * ω (n + 1) j := by
      funext ω
      rw [noise_gaussianIncrement]
    rw [h4, h2, GaussianScheme.integral_mul_eq hSig.posSemidef i j] at h3
    rw [h3]
    simp
  · -- `𝔼‖ℰ_n‖ ≤ d² 𝔼‖A S_n / n‖² → 0`
    have h1 := hD.tendsto_integral_linearDrift_sq hm hpos hA1
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp (h1.const_mul ((d : ℝ) * d) |>.trans
      (by rw [mul_zero]))
    rw [ENNReal.ofReal_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have h3 : Integrable (fun ω ↦ d * d * ‖linearDrift A X n ω‖ ^ 2) P :=
      ((hD.memLp_two_drift hm n).integrable_norm_pow two_ne_zero).const_mul _
    rw [Function.comp_apply, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_le_sum_abs _).trans ?_)
    calc ∑ i : Fin d, ∑ j : Fin d, |linearDrift A X n ω i * linearDrift A X n ω j|
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖linearDrift A X n ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, sq]
          exact mul_le_mul (PiLp.norm_apply_le (linearDrift A X n ω) i)
            (PiLp.norm_apply_le (linearDrift A X n ω) j) (abs_nonneg _) (norm_nonneg _)
      _ = d * d * ‖linearDrift A X n ω‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-! ### The critical case -/

/-- The hypotheses of Theorem 1.2(c) can be satisfied for every `d ≥ 1` and every positive definite
matrix `Sig`: the matrix `A = I/2 + N` has the Jordan form in the theorem with `Q = I`, and there is
a walk that satisfies Assumptions 1 and 3. The matrices `D_n` are real in this case. -/
theorem exists_linearAssumption_jordanBlock (d_pos : 1 ≤ d) {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosDef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.map (algebraMap ℝ ℂ) = jordanBlock d (1 / 2) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n)),
        MomentAssumption P X ∧ LinearAssumption P (history X hX) X A Sig := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
    if i = j then 1 / 2 else if (i : ℕ) + 1 = j then 1 else 0
  have h1 : A.map (algebraMap ℝ ℂ) = jordanBlock d (1 / 2) := by
    ext i j
    change ((if i = j then 1 / 2 else if (i : ℕ) + 1 = j then 1 else 0 : ℝ) : ℂ) = _
    rw [jordanBlock]
    split_ifs <;> simp
  -- the only eigenvalue is `1/2`
  have h2 : ∀ z ∈ eigenvalues A, z.re = 1 / 2 := fun z hz ↦ by
    have h3 : ¬ IsUnit (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - A.map (algebraMap ℝ ℂ)) :=
      spectrum.mem_iff.1 hz
    have h4 : (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z -
        A.map (algebraMap ℝ ℂ)).BlockTriangular id := fun i j hij ↦ by
      have h5 : (j : ℕ) < i := hij
      have h6 : i ≠ j := fun h ↦ by simp [h] at h5
      rw [h1, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, if_neg h6, jordanBlock, if_neg h6,
        if_neg (by omega), sub_zero]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular h4, isUnit_iff_ne_zero,
      not_not, Finset.prod_eq_zero_iff] at h3
    obtain ⟨i, -, h5⟩ := h3
    rw [h1, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, jordanBlock, if_pos rfl,
      sub_eq_zero] at h5
    have h6 : z = 1 / 2 := h5
    rw [h6]
    norm_num
  obtain ⟨z, hz, h3⟩ := (isLeast_lambdaMin A).1
  obtain ⟨w, hw, h4⟩ := (isGreatest_lambdaMax A).1
  exact ⟨A, h1, exists_linearAssumption (by rw [← h3, h2 z hz]; norm_num)
    (by rw [← h4, h2 w hw]; norm_num) hSig⟩

/-- The matrix with the eigenvalues `1/2 + i` and `1/2 - i`. -/
private noncomputable def rotationMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1; 1, 1 / 2]

private theorem re_eq_of_mem_eigenvalues_rotationMatrix {z : ℂ}
    (hz : z ∈ eigenvalues rotationMatrix) : z.re = 1 / 2 := by
  have h1 : ¬ IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      rotationMatrix.map (algebraMap ℝ ℂ)) := spectrum.mem_iff.1 hz
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at h1
  simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, rotationMatrix, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false,
    Algebra.algebraMap_self, RingHom.id_apply, Complex.coe_algebraMap] at h1
  push_cast at h1
  have h2 : (z - 1 / 2 - Complex.I) * (z - 1 / 2 + Complex.I) = 0 := by
    linear_combination h1 - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 := congrArg Complex.re h3
    simp only [Complex.sub_re, Complex.I_re, Complex.zero_re] at h4
    norm_num at h4
    linarith
  · have h4 := congrArg Complex.re h3
    simp only [Complex.sub_re, Complex.add_re, Complex.I_re, Complex.zero_re] at h4
    norm_num at h4
    linarith

/-- The hypotheses of Theorem 1.3 can be satisfied with eigenvalues that are not real. The matrix
`A` with the rows `(1/2, -1)` and `(1, 1/2)` has the eigenvalues `1/2 + i` and `1/2 - i`. Hence
`E_c = ℝ²`, and the matrix `A_c` has a Jordan form with two blocks of size one and a complex matrix
`Q`. The matrices `D_n = (log n)^(1/2) I` are real. For every positive definite matrix `Sig` there
is a walk that satisfies Assumptions 1 and 3. -/
theorem exists_linearAssumption_rotation {Sig : Matrix (Fin 2) (Fin 2) ℝ} (hSig : Sig.PosDef) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A = !![1 / 2, -1; 1, 1 / 2] ∧
      (∃ (bc : OrthonormalBasis (Σ _ : Fin 2, Fin 1) ℝ (spectralSubspace A {1 / 2}))
        (lam : Fin 2 → ℂ) (Q Q' : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℂ),
        (∀ r, (lam r).im ≠ 0) ∧
        IsCriticalJordanForm (restrictMatrix A bc) (fun _ ↦ 1) lam Q Q' ∧
        ∀ n : ℕ, Q * logScale (fun _ ↦ 1) n * Q' = (Real.log n ^ (1 / 2 : ℝ) •
          (1 : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)).map (algebraMap ℝ ℂ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → Vec 2) (hX : ∀ n, Measurable (X n)),
        MomentAssumption P X ∧ LinearAssumption P (history X hX) X A Sig := by
  refine ⟨rotationMatrix, rfl, ?_, ?_⟩
  · -- the subspaces `E_s` and `E_u` are trivial
    have h1 {s : Set ℝ} (hs : (1 / 2 : ℝ) ∉ s) : spectralSubspace rotationMatrix s = ⊥ := by
      rw [spectralSubspace_eq]
      refine (iSup₂_eq_bot).2 fun z hz ↦ iSup_eq_bot.2 fun h ↦ absurd h ?_
      rwa [re_eq_of_mem_eigenvalues_rotationMatrix hz]
    have h2 : spectralSubspace rotationMatrix {1 / 2} = ⊤ := by
      obtain ⟨Ps, Pc, Pu, hP⟩ := exists_isSpectralProjections rotationMatrix
      refine Submodule.eq_top_iff'.2 fun x ↦ ?_
      have h3 := hP.mem_stable x
      have h4 := hP.mem_unstable x
      rw [h1 (by simp), Submodule.mem_bot] at h3 h4
      have h5 : mulVec (Ps + Pc + Pu) x = x := by rw [hP.add_eq_one, one_mulVec]
      rw [add_mulVec, add_mulVec, h3, h4, zero_add, add_zero] at h5
      rw [← h5]
      exact hP.mem_center x
    -- the standard basis
    set e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 := Equiv.sigmaUnique (Fin 2) fun _ ↦ Fin 1 with he
    set bc : OrthonormalBasis (Σ _ : Fin 2, Fin 1) ℝ (spectralSubspace rotationMatrix {1 / 2}) :=
      ((EuclideanSpace.basisFun (Fin 2) ℝ).map
        (LinearIsometryEquiv.ofTop (Vec 2) _ h2).symm).reindex e.symm with hbc
    have h3 : restrictMatrix rotationMatrix bc = rotationMatrix.submatrix e e := by
      have h4 (i : Σ _ : Fin 2, Fin 1) (j : Fin 2) :
          basisMatrix bc i j = if e i = j then 1 else 0 := by
        have h5 : (bc i : Vec 2) = EuclideanSpace.single (e i) 1 := by
          rw [hbc, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply, Equiv.symm_symm,
            EuclideanSpace.basisFun_apply]
          rfl
        rw [basisMatrix, h5, PiLp.single_apply]
        simp only [eq_comm]
      ext i j
      simp [restrictMatrix, Matrix.mul_apply, h4]
    -- the matrix `Q` with the eigenvectors `(1, -i)` and `(1, i)`, and its inverse
    set Q : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℂ :=
      fun i r ↦ if i.1 = 0 then 1 else if r.1 = 0 then -Complex.I else Complex.I with hQ
    set Q' : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℂ :=
      fun r i ↦ if i.1 = 0 then 1 / 2 else if r.1 = 0 then Complex.I / 2 else -Complex.I / 2
      with hQ'
    have hsum {M : Type} [AddCommMonoid M] (f : (Σ _ : Fin 2, Fin 1) → M) :
        ∑ q, f q = f ⟨0, 0⟩ + f ⟨1, 0⟩ := by
      rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have hmul : Q * Q' = 1 := by
      ext ⟨i, i'⟩ ⟨j, j'⟩
      rw [Matrix.mul_apply, hsum]
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        norm_num [hQ, hQ', Complex.ext_iff]
    refine ⟨bc, ![1 / 2 + Complex.I, 1 / 2 - Complex.I], Q, Q', fun r ↦ ?_,
      ⟨hmul, mul_eq_one_comm.1 hmul, ?_, fun r ↦ ?_⟩, fun n ↦ ?_⟩
    · fin_cases r <;> simp
    · have h4 : jordanMatrix (fun _ : Fin 2 ↦ 1) ![1 / 2 + Complex.I, 1 / 2 - Complex.I] =
          Matrix.diagonal fun q ↦ ![1 / 2 + Complex.I, 1 / 2 - Complex.I] q.1 := by
        ext ⟨i, i'⟩ ⟨j, j'⟩
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
          simp [jordanMatrix, jordanBlock, Matrix.blockDiagonal'_apply]
      rw [h3, h4]
      ext ⟨i, i'⟩ ⟨j, j'⟩
      rw [Matrix.mul_apply, hsum, Matrix.mul_diagonal, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
        norm_num [hQ, hQ', he, rotationMatrix, Equiv.sigmaUnique, Complex.ext_iff]
    · fin_cases r <;> simp
    · have h4 : logScale (fun _ : Fin 2 ↦ 1) n =
          ((Real.log n ^ (1 / 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Σ _ : Fin 2, Fin 1) _ ℂ) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, logScale]
        congr 1
        funext q
        have h5 : coIndex q.2 = 0 := by
          simp only [coIndex]
          omega
        simp [h5]
      rw [h4, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul]
      ext i j
      by_cases h5 : i = j <;> simp [h5]
  · -- the walk
    have hne : Nonempty (Fin 2) := ⟨0⟩
    obtain ⟨z, hz, h1⟩ := (isLeast_lambdaMin rotationMatrix).1
    obtain ⟨w, hw, h2⟩ := (isGreatest_lambdaMax rotationMatrix).1
    exact exists_linearAssumption
      (by rw [← h1, re_eq_of_mem_eigenvalues_rotationMatrix hz]; norm_num)
      (by rw [← h2, re_eq_of_mem_eigenvalues_rotationMatrix hw]; norm_num) hSig

/-! ### A restriction in Assumption 2 -/

/-- Assumption 2 restricts the matrix `Sig`. The conditional second moment `tr Sig` of `X_{n+1}` is
at least the square `‖S_n‖^(2α) / n^(2β)` of the norm of the conditional mean. For `n = 2` we obtain
`tr Sig ≤ 𝔼[‖S_2‖²] ≤ (4^β tr Sig)^(1/α)`. Hence there is no walk that satisfies Assumptions 1 and 2
if `(tr Sig)^(1-α) < 4^(-β)`. -/
theorem rpow_neg_le_trace_rpow (d_pos : 1 ≤ d) {Ω : Type*} {𝒜 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)}
    {Sig : Matrix (Fin d) (Fin d) ℝ} {α β : ℝ} (hα : 0 < α) (hm : MomentAssumption P X)
    (h : NonlinearAssumption P (history X hX) X α β Sig) :
    (4 : ℝ) ^ (-β) ≤ Sig.trace ^ (1 - α) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have ht : 0 < Sig.trace := h.posDef.trace_pos
  -- the bound for `‖S_2‖`
  have h1 : ∀ᵐ ω ∂P, ‖walk X 2 ω‖ ^ 2 ≤ (4 ^ β * Sig.trace) ^ α⁻¹ := by
    have h2 : 0 ≤ᵐ[P] P[fun ω ↦ ‖noise X (nonlinearDrift α β X) (2 + 1) ω‖ ^ 2 | history X hX 2] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    filter_upwards [h2, h.condExp_norm_noise_sq hm one_le_two] with ω h3 h4
    rw [h4] at h3
    have h5 : ‖nonlinearDrift α β X 2 ω‖ ^ 2 = (4 ^ β)⁻¹ * (‖walk X 2 ω‖ ^ 2) ^ α := by
      have h6 : ((2 : ℝ) ^ β) ^ 2 = 4 ^ β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two]
        norm_num
      have h7 : (‖walk X 2 ω‖ ^ α) ^ 2 = (‖walk X 2 ω‖ ^ 2) ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_mul (norm_nonneg _), mul_comm]
      rw [nonlinearDrift, norm_smul, norm_driftField hα, Real.norm_of_nonneg (by positivity),
        mul_pow, inv_pow, Nat.cast_ofNat, h6, h7]
    rw [Real.le_rpow_inv_iff_of_pos (sq_nonneg _) (by positivity) hα, ← inv_mul_le_iff₀
      (by positivity), ← h5]
    exact sub_nonneg.1 h3
  -- the lower bound for `𝔼[‖S_2‖²]`
  have h2 : Sig.trace ≤ ∫ ω, ‖walk X 2 ω‖ ^ 2 ∂P := by
    rw [← integral_condExp ((history X hX).le 1)]
    calc Sig.trace = ∫ _, Sig.trace ∂P := by simp
      _ ≤ ∫ ω, (P[fun ω ↦ ‖walk X 2 ω‖ ^ 2 | history X hX 1]) ω ∂P := by
        refine integral_mono_ae (integrable_const _) integrable_condExp ?_
        filter_upwards [h.condExp_norm_walk_sq hα hm le_rfl] with ω hω
        rw [hω]
        have h3 : 0 ≤ ‖walk X 1 ω‖ ^ 2 + 2 * ((((1 : ℕ) : ℝ) ^ β)⁻¹ * ‖walk X 1 ω‖ ^ (α + 1)) := by
          positivity
        linarith
  have h3 : Sig.trace ≤ (4 ^ β * Sig.trace) ^ α⁻¹ := by
    refine h2.trans ?_
    calc ∫ ω, ‖walk X 2 ω‖ ^ 2 ∂P ≤ ∫ _, (4 ^ β * Sig.trace) ^ α⁻¹ ∂P :=
          integral_mono_ae ((hm.memLp_two_walk hX 2).integrable_norm_pow two_ne_zero)
            (integrable_const _) h1
      _ = (4 ^ β * Sig.trace) ^ α⁻¹ := by simp
  rw [Real.le_rpow_inv_iff_of_pos ht.le (by positivity) hα] at h3
  rw [Real.rpow_neg (by norm_num), Real.rpow_sub ht, Real.rpow_one, inv_le_iff_one_le_mul₀
    (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
  exact h3

end StatementCheck
