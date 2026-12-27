module

public import RWSD.Nonlinear.Critical.TestFunctions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # The conditional increments of a test function

Let `f` be a test function and let `(G n j)` be a diffusion scheme. We show that

`𝔼[f(G_{j+1}) - f(G_j) | ℱ_j] = ℒ f(G_j) / (j+1) + η_{j+1}`,

where for every `ε > 0` the errors satisfy `𝔼‖η_{j+1}‖ ≤ ε / (j+1) + c_j` with a convergent series
`∑ c_j` that does not depend on the row. This is the main step in the proof of Lemma 2.6 of the
manuscript: `f(G_{j+1})` is expanded at `G_j` by Taylor's formula, and the conditional expectations
of the terms of the first and the second order are computed. -/

public section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem summable_inv_sq : Summable fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹) ^ 2 := by
  refine (summable_add_one_rpow one_lt_two).congr fun j ↦ ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]

theorem summable_inv_mul : Summable fun j : ℕ ↦ ((j : ℝ) * (j + 1))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (summable_inv_sq.mul_left 2)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### The expansion -/

/-- The expansion of `f(x + a + b)` at `x`, where `b` is the martingale part of the increment and
`v` is an approximation of the drift part `a`. -/
theorem IsTestFunction.exists_norm_expansion_le {f : Vec d → F} (hf : IsTestFunction f) {C : ℝ}
    (hC1 : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hC2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ x v a b : Vec d,
    ‖f (x + (a + b)) - f x - fderiv ℝ f x v - (fderiv ℝ f x b +
        (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) x a b + fderiv ℝ (fderiv ℝ f) x b a)) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x b b‖ ≤
      C * ‖a - v‖ + C / 2 * ‖a‖ ^ 2 + (ε * ‖a + b‖ ^ 2 +
        2 * C * {y : Vec d | η < ‖y‖}.indicator (fun y ↦ ‖y‖ ^ 2) (a + b)) := by
  obtain ⟨η, hη, h1⟩ := hf.exists_norm_taylor_sub_le hC2 hε
  refine ⟨η, hη, fun x v a b ↦ ?_⟩
  have h2 := h1 x (a + b)
  set B := fderiv ℝ (fderiv ℝ f) x with hB
  set A := fderiv ℝ f x with hA
  have e1 : f (x + (a + b)) - f x - A v - (A b + (1 / 2 : ℝ) • (B a b + B b a)) -
      (1 / 2 : ℝ) • B b b = A (a - v) + (1 / 2 : ℝ) • B a a +
        (f (x + (a + b)) - f x - A (a + b) - (1 / 2 : ℝ) • B (a + b) (a + b)) := by
    simp only [map_add, map_sub, add_apply, smul_add]
    abel
  have h3 : ‖A (a - v)‖ ≤ C * ‖a - v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC1 x)
  have h4 : ‖(1 / 2 : ℝ) • B a a‖ ≤ C / 2 * ‖a‖ ^ 2 := by
    have h5 : ‖B a a‖ ≤ C * ‖a‖ * ‖a‖ :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr; exact hC2 x)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4)) h2)

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ}
  {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d} [CompleteSpace F]

/-! ### The terms of the first and the second order -/

/-- The term of the first order: `𝔼[⟨∇f(G_j), b_j⟩ | ℱ_j] = 0`. -/
theorem condExp_fderiv_noiseStep [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {f : Vec d → F} (hf : IsTestFunction f) {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    Integrable (fun ω ↦ fderiv ℝ f (G n j ω) (noiseStep U n j ω)) P ∧
      P[fun ω ↦ fderiv ℝ f (G n j ω) (noiseStep U n j ω) | 𝓕 n j] =ᵐ[P] 0 := by
  obtain ⟨C, hC0, -, hC1, -⟩ := hf.exists_bound
  have hc := hf.contDiff.continuous_fderiv two_ne_zero
  have hb := (h.memLp_two_noiseStep hn hj).integrable one_le_two
  have hc2 : Continuous fun p : Vec d × Vec d ↦ fderiv ℝ f p.1 p.2 :=
    (hc.comp continuous_fst).clm_apply continuous_snd
  have hint : Integrable (fun ω ↦ fderiv ℝ f (G n j ω) (noiseStep U n j ω)) P := by
    refine (hb.norm.const_mul C).mono' (hc2.comp_aestronglyMeasurable
      ((h.measurable' hj).prodMk (h.measurable_noiseStep' hj)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC1 _)
  refine ⟨hint, ?_⟩
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := P)
    (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] F))
    (hc.comp_stronglyMeasurable (h.measurable n j hj).stronglyMeasurable) hint hb
  filter_upwards [h1, h.condExp_noiseStep hn hj] with ω h2 h3
  refine h2.trans ?_
  rw [h3, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The mixed terms of the second order: `𝔼[a_jᵀ ∇²f(G_j) b_j | ℱ_j] = 0`, because `a_j` is
`ℱ_j`-measurable and `𝔼[b_j | ℱ_j] = 0`. -/
theorem condExp_fderiv_fderiv_driftStep_noiseStep [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) {f : Vec d → F} (hf : IsTestFunction f) {n j : ℕ}
    (hn : 1 ≤ n) (hj : n ≤ j) :
    Integrable (fun ω ↦
      fderiv ℝ (fderiv ℝ f) (G n j ω) (driftStep G U n j ω) (noiseStep U n j ω) +
        fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (driftStep G U n j ω)) P ∧
      P[fun ω ↦ fderiv ℝ (fderiv ℝ f) (G n j ω) (driftStep G U n j ω) (noiseStep U n j ω) +
        fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (driftStep G U n j ω) | 𝓕 n j]
          =ᵐ[P] 0 := by
  obtain ⟨C, hC0, -, -, hC2⟩ := hf.exists_bound
  have hc := continuous_fderiv_fderiv hf.contDiff
  have ha := h.memLp_two_driftStep hn hj
  have hb := h.memLp_two_noiseStep hn hj
  -- the linear map `b ↦ aᵀ ∇²f(x) b + bᵀ ∇²f(x) a`
  set T : Vec d × Vec d → Vec d →L[ℝ] F := fun p ↦
    fderiv ℝ (fderiv ℝ f) p.1 p.2 + (fderiv ℝ (fderiv ℝ f) p.1).flip p.2 with hT
  have hTc : Continuous T :=
    ((hc.comp continuous_fst).clm_apply continuous_snd).add
      (((ContinuousLinearMap.flipₗᵢ ℝ (Vec d) (Vec d) F).continuous.comp
        (hc.comp continuous_fst)).clm_apply continuous_snd)
  have hTb : ∀ p, ‖T p‖ ≤ 2 * C * ‖p.2‖ := fun p ↦ by
    have h1 : ‖fderiv ℝ (fderiv ℝ f) p.1 p.2‖ ≤ C * ‖p.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC2 _)
    have h2 : ‖(fderiv ℝ (fderiv ℝ f) p.1).flip p.2‖ ≤ C * ‖p.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [ContinuousLinearMap.opNorm_flip]
        gcongr
        exact hC2 _)
    linarith [norm_add_le (fderiv ℝ (fderiv ℝ f) p.1 p.2)
      ((fderiv ℝ (fderiv ℝ f) p.1).flip p.2)]
  have hTm : StronglyMeasurable[𝓕 n j] fun ω ↦ T (G n j ω, driftStep G U n j ω) :=
    hTc.comp_stronglyMeasurable
      ((h.measurable n j hj).prodMk (h.measurable_driftStep hn hj)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ T (G n j ω, driftStep G U n j ω) (noiseStep U n j ω)) P := by
    refine ((ha.norm.integrable_mul hb.norm).const_mul (2 * C)).mono'
      ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
        ((hTm.mono ((𝓕 n).le j)).aestronglyMeasurable.prodMk
          (h.measurable_noiseStep' hj).aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Pi.mul_apply, ← mul_assoc]
    gcongr
    exact hTb _
  refine ⟨hint, ?_⟩
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := P)
    (ContinuousLinearMap.id ℝ (Vec d →L[ℝ] F)) hTm hint (hb.integrable one_le_two)
  filter_upwards [h1, h.condExp_noiseStep hn hj] with ω h2 h3
  refine h2.trans ?_
  rw [h3, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The main term of the second order: the conditional expectation of
`⟨b_j, ∇²f(G_j) b_j⟩ - tr(Sig ∇²f(G_j)) / (j+1)` is at most `C (1 + ‖G_j‖)² / (j (j+1))`. -/
theorem exists_norm_condExp_fderiv_fderiv_noiseStep_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) {f : Vec d → F} (hf : IsTestFunction f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ j ≥ n,
      Integrable (fun ω ↦ fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (noiseStep U n j ω) -
        ((j : ℝ) + 1)⁻¹ • ∑ a, ∑ b, Sig a b • fderiv ℝ (fderiv ℝ f) (G n j ω)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) P ∧
      ∀ᵐ ω ∂P, ‖(P[fun ω ↦
        fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (noiseStep U n j ω) -
        ((j : ℝ) + 1)⁻¹ • ∑ a, ∑ b, Sig a b • fderiv ℝ (fderiv ℝ f) (G n j ω)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) | 𝓕 n j]) ω‖ ≤
        C * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖) ^ 2 := by
  obtain ⟨C, hC0, -, -, hC2⟩ := hf.exists_bound
  obtain ⟨K, hK0, hK⟩ := h.condExp_noise_mul
  have hc := continuous_fderiv_fderiv hf.contDiff
  refine ⟨(Fintype.card (Fin d × Fin d)) * (K * C), by positivity, fun n hn j hj ↦ ?_⟩
  -- the entries of the second derivative at `G_j`
  set D : Fin d × Fin d → Ω → F := fun p ω ↦ fderiv ℝ (fderiv ℝ f) (G n j ω)
    (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) with hD
  have hDm : ∀ p, StronglyMeasurable[𝓕 n j] (D p) := fun p ↦
    ((hc.clm_apply continuous_const).clm_apply continuous_const).comp_stronglyMeasurable
      (h.measurable n j hj).stronglyMeasurable
  have hDb : ∀ p ω, ‖D p ω‖ ≤ C := fun p ω ↦ by
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    simp only [PiLp.norm_single, norm_one, mul_one]
    exact hC2 _
  set V : Fin d × Fin d → Ω → ℝ := fun p ω ↦
    U n (j + 1) ω p.1 * U n (j + 1) ω p.2 - Sig p.1 p.2 with hV
  have hUU : ∀ p : Fin d × Fin d,
      Integrable (fun ω ↦ U n (j + 1) ω p.1 * U n (j + 1) ω p.2) P := fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) p.1).comp_memLp' (h.memLp_two_noise hn hj)).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) p.2).comp_memLp' (h.memLp_two_noise hn hj))
  have hVi : ∀ p, Integrable (V p) P := fun p ↦ (hUU p).sub (integrable_const _)
  have hVD : ∀ p, Integrable (fun ω ↦ V p ω • D p ω) P := fun p ↦
    (hVi p).smul_bdd C ((hDm p).mono ((𝓕 n).le j)).aestronglyMeasurable (ae_of_all _ (hDb p))
  have e1 : (fun ω ↦ fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (noiseStep U n j ω) -
        ((j : ℝ) + 1)⁻¹ • ∑ a, ∑ b, Sig a b • fderiv ℝ (fderiv ℝ f) (G n j ω)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) =
      ((j : ℝ) + 1)⁻¹ • ∑ p, fun ω ↦ V p ω • D p ω := by
    funext ω
    have h1 : (√((j : ℝ) + 1))⁻¹ * (√((j : ℝ) + 1))⁻¹ = ((j : ℝ) + 1)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [Pi.smul_apply, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [noiseStep, map_smul, smul_apply, smul_smul, h1]
    rw [clm_apply_apply_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ (sub_smul _ _ _).symm
  rw [e1]
  refine ⟨(integrable_finsetSum' _ fun p _ ↦ hVD p).smul _, ?_⟩
  have h2 : ∀ p, ∀ᵐ ω ∂P, ‖(P[fun ω ↦ V p ω • D p ω | 𝓕 n j]) ω‖ ≤
      K / j * (1 + ‖G n j ω‖ ^ 2) * C := by
    intro p
    have h3 := condExp_bilin_of_stronglyMeasurable_right (μ := P)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) (hDm p) (hVD p) (hVi p)
    filter_upwards [h3, condExp_sub (hUU p) (integrable_const (Sig p.1 p.2)) (𝓕 n j),
      hK n hn j hj p.1 p.2] with ω h4 h5 h6
    have h7 : (P[V p | 𝓕 n j]) ω =
        (P[fun ω ↦ U n (j + 1) ω p.1 * U n (j + 1) ω p.2 | 𝓕 n j]) ω - Sig p.1 p.2 := by
      refine h5.trans ?_
      rw [Pi.sub_apply, condExp_const ((𝓕 n).le j)]
    have h8 : (P[fun ω ↦ V p ω • D p ω | 𝓕 n j]) ω = (P[V p | 𝓕 n j]) ω • D p ω := h4
    rw [h8, h7, norm_smul, Real.norm_eq_abs]
    gcongr
    exact hDb p ω
  filter_upwards [condExp_smul (μ := P) ((j : ℝ) + 1)⁻¹ (∑ p, fun ω ↦ V p ω • D p ω) (𝓕 n j),
    condExp_finsetSum (μ := P) (s := Finset.univ) (f := fun p ω ↦ V p ω • D p ω)
      (fun p _ ↦ hVD p) (𝓕 n j), ae_all_iff.2 h2] with ω h3 h4 h5
  rw [h3, Pi.smul_apply, h4, Finset.sum_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((j : ℝ) + 1)⁻¹ * ‖∑ p, (P[fun ω ↦ V p ω • D p ω | 𝓕 n j]) ω‖
      ≤ ((j : ℝ) + 1)⁻¹ * ∑ _p : Fin d × Fin d, K / j * (1 + ‖G n j ω‖ ^ 2) * C := by
        gcongr
        exact norm_sum_le_of_le _ fun p _ ↦ h5 p
    _ = (Fintype.card (Fin d × Fin d)) * (K * C) * ((j : ℝ) * (j + 1))⁻¹ *
          (1 + ‖G n j ω‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv]
        ring
    _ ≤ (Fintype.card (Fin d × Fin d)) * (K * C) * ((j : ℝ) * (j + 1))⁻¹ *
          (1 + ‖G n j ω‖) ^ 2 := by
        gcongr
        nlinarith [norm_nonneg (G n j ω)]

/-! ### One step of the scheme -/

omit [CompleteSpace F] in
/-- The increments of a test function along the scheme are integrable. -/
theorem integrable_comp_sub [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {f : Vec d → F} (hf : IsTestFunction f) {n i j : ℕ} (hi : n ≤ i) (hj : n ≤ j) :
    Integrable (fun ω ↦ f (G n j ω) - f (G n i ω)) P := by
  obtain ⟨C, -, hC, -, -⟩ := hf.exists_bound
  have h1 : ∀ j, n ≤ j → Integrable (fun ω ↦ f (G n j ω)) P := fun j hj ↦
    Integrable.of_bound (hf.contDiff.continuous.comp_aestronglyMeasurable
      (h.measurable' hj).aestronglyMeasurable) C (ae_of_all _ fun ω ↦ hC _)
  exact (h1 j hj).sub (h1 i hi)

omit [CompleteSpace F] in
theorem integrable_generator [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {f : Vec d → F} (hf : IsTestFunction f) {n j : ℕ} (hn : 1 ≤ n)
    (hj : n ≤ j) : Integrable (fun ω ↦ generator α Sig f (G n j ω)) P := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_norm_generator_le Sig hα hα1
  have h1 : Integrable (fun ω ↦ C * (1 + ‖G n j ω‖)) P :=
    ((integrable_const _).add ((h.memLp_two hn hj).integrable one_le_two).norm).const_mul C
  exact h1.mono' ((hf.continuous_generator Sig hα).comp_aestronglyMeasurable
    (h.measurable' hj).aestronglyMeasurable) (ae_of_all _ fun ω ↦ hC _)

/-- The conditional increments of a test function: for every `ε > 0` the difference between
`𝔼[f(G_{j+1}) - f(G_j) | ℱ_j]` and `ℒ f(G_j) / (j+1)` has the `L¹` norm at most `ε / (j+1) + c_j`,
where `∑ c_j < ∞`. -/
theorem exists_integral_norm_condExp_sub_generator_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {f : Vec d → F}
    (hf : IsTestFunction f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧ ∀ n ≥ 1, ∀ j ≥ n,
      ∫ ω, ‖(P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
        ((j : ℝ) + 1)⁻¹ • generator α Sig f (G n j ω)‖ ∂P ≤ ε * ((j : ℝ) + 1)⁻¹ + c j := by
  obtain ⟨C, hC0, -, hC1, hC2⟩ := hf.exists_bound
  obtain ⟨Ka, hKa0, hKa⟩ := h.exists_integral_driftStep_sq_le hα hα1
  obtain ⟨Ki, hKi0, hKi⟩ := h.exists_integral_increment_sq_le hα hα1
  obtain ⟨Cr, hCr0, hCr⟩ := h.exists_norm_driftStep_sub_le
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.exists_integral_one_add_norm_sq_le
  obtain ⟨Cw, hCw0, hCw⟩ := h.exists_norm_condExp_fderiv_fderiv_noiseStep_le hf
  set ε₁ := ε / (Ki + 1) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨η, hη, hexp⟩ := hf.exists_norm_expansion_le hC1 hC2 hε₁0
  obtain ⟨c₀, hc₀, hc₀0, hc₀j⟩ := h.exists_integral_indicator_increment_le hα hα1 hη
  refine ⟨fun j ↦ (C * Cr + 1 / 2 * Cw) * K₁ * ((j : ℝ) * (j + 1))⁻¹ +
    C / 2 * Ka * (((j : ℝ) + 1)⁻¹) ^ 2 + 2 * C * c₀ j, ?_, fun j ↦ ?_, fun n hn j hj ↦ ?_⟩
  · exact ((summable_inv_mul.mul_left _).add (summable_inv_sq.mul_left _)).add (hc₀.mul_left _)
  · have := hc₀0 j
    positivity
  -- the terms of the expansion
  obtain ⟨hL₁, hL₁0⟩ := h.condExp_fderiv_noiseStep hf hn hj
  obtain ⟨hL₂, hL₂0⟩ := h.condExp_fderiv_fderiv_driftStep_noiseStep hf hn hj
  obtain ⟨hW, hW0⟩ := hCw n hn j hj
  have hY := h.integrable_comp_sub hf hj (hj.trans j.le_succ)
  have hg : Integrable (((j : ℝ) + 1)⁻¹ • fun ω ↦ generator α Sig f (G n j ω)) P :=
    (h.integrable_generator hα hα1 hf hn hj).smul _
  set L₁ : Ω → F := fun ω ↦ fderiv ℝ f (G n j ω) (noiseStep U n j ω) with hL₁def
  set L₂ : Ω → F := fun ω ↦
    fderiv ℝ (fderiv ℝ f) (G n j ω) (driftStep G U n j ω) (noiseStep U n j ω) +
      fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (driftStep G U n j ω) with hL₂def
  -- the terms that are linear in `b_j`
  set L : Ω → F := L₁ + (1 / 2 : ℝ) • L₂ with hLdef
  have hL : Integrable L P := hL₁.add (hL₂.smul _)
  have hL0 : P[L | 𝓕 n j] =ᵐ[P] 0 := by
    filter_upwards [condExp_add hL₁ (hL₂.smul (1 / 2 : ℝ)) (𝓕 n j),
      condExp_smul (1 / 2 : ℝ) L₂ (𝓕 n j), hL₁0, hL₂0] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Pi.zero_apply, smul_zero, add_zero]
  set W : Ω → F := fun ω ↦
    fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (noiseStep U n j ω) -
      ((j : ℝ) + 1)⁻¹ • ∑ a, ∑ b, Sig a b • fderiv ℝ (fderiv ℝ f) (G n j ω)
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) with hWdef
  set Y : Ω → F := fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) with hYdef
  set g : Ω → F := ((j : ℝ) + 1)⁻¹ • fun ω ↦ generator α Sig f (G n j ω) with hgdef
  set Z : Ω → F := Y - g - (L + (1 / 2 : ℝ) • W) with hZdef
  have hLW : Integrable (L + (1 / 2 : ℝ) • W) P := hL.add (hW.smul _)
  have hZ : Integrable Z P := (hY.sub hg).sub hLW
  -- the pointwise estimate of the remainder
  have i1 := h.integrable_one_add_norm_sq hn hj
  have i2 := (h.memLp_two_driftStep hn hj).integrable_norm_pow two_ne_zero
  have i4 := (h.memLp_two_increment hn hj).integrable_norm_pow two_ne_zero
  have hm : MeasurableSet {ω | η < ‖G n (j + 1) ω - G n j ω‖} :=
    measurableSet_lt measurable_const
      ((h.measurable' (hj.trans j.le_succ)).sub (h.measurable' hj)).norm
  have i5 := i4.indicator hm
  have hZle : ∀ ω, ‖Z ω‖ ≤ C * Cr * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖) ^ 2 +
      C / 2 * ‖driftStep G U n j ω‖ ^ 2 + ε₁ * ‖G n (j + 1) ω - G n j ω‖ ^ 2 +
      2 * C * {ω | η < ‖G n (j + 1) ω - G n j ω‖}.indicator
        (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖ ^ 2) ω := by
    intro ω
    have h1 := hexp (G n j ω) (((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)) (driftStep G U n j ω)
      (noiseStep U n j ω)
    rw [driftStep_add_noiseStep, add_sub_cancel] at h1
    have h2 : Z ω = f (G n (j + 1) ω) - f (G n j ω) -
        fderiv ℝ f (G n j ω) (((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)) - L ω - (1 / 2 : ℝ) •
          fderiv ℝ (fderiv ℝ f) (G n j ω) (noiseStep U n j ω) (noiseStep U n j ω) := by
      simp only [hZdef, hYdef, hgdef, hWdef, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        generator, map_smul, smul_add, smul_sub, smul_comm ((j : ℝ) + 1)⁻¹ (1 / 2 : ℝ)]
      abel
    have h3 : C * ‖driftStep G U n j ω - ((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)‖ ≤
        C * Cr * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖) ^ 2 := by
      calc _ ≤ C * (Cr * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖)) := by
            gcongr
            exact hCr n hn j hj ω
        _ ≤ C * (Cr * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖) ^ 2) := by
            gcongr
            exact le_self_pow₀ (by linarith [norm_nonneg (G n j ω)]) two_ne_zero
        _ = _ := by ring
    have h4 : {y : Vec d | η < ‖y‖}.indicator (fun y ↦ ‖y‖ ^ 2) (G n (j + 1) ω - G n j ω) =
        {ω | η < ‖G n (j + 1) ω - G n j ω‖}.indicator
          (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖ ^ 2) ω := rfl
    rw [h2, ← h4]
    exact h1.trans (by linarith)
  have hZint : ∫ ω, ‖Z ω‖ ∂P ≤ C * Cr * ((j : ℝ) * (j + 1))⁻¹ * K₁ +
      C / 2 * (Ka * (((j : ℝ) + 1)⁻¹) ^ 2) + ε₁ * (Ki * ((j : ℝ) + 1)⁻¹) + 2 * C * c₀ j := by
    refine (integral_mono hZ.norm (((i1.const_mul _).add (i2.const_mul _)).add
      (i4.const_mul _) |>.add (i5.const_mul _)) hZle).trans ?_
    rw [integral_add' (((i1.const_mul _).add (i2.const_mul _)).add (i4.const_mul _))
        (i5.const_mul _), integral_add' ((i1.const_mul _).add (i2.const_mul _)) (i4.const_mul _),
      integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    gcongr
    · exact hK₁ n hn j hj
    · exact hKa n hn j hj
    · exact hKi n hn j hj
    · exact hc₀j n hn j hj
  -- the conditional expectations
  have hdec : ∀ᵐ ω ∂P, ‖(P[Y | 𝓕 n j]) ω - g ω‖ ≤
      ‖(P[Z | 𝓕 n j]) ω‖ + 1 / 2 * (Cw * ((j : ℝ) * (j + 1))⁻¹) * (1 + ‖G n j ω‖) ^ 2 := by
    have hgm : P[g | 𝓕 n j] = g :=
      condExp_of_stronglyMeasurable ((𝓕 n).le j)
        (((hf.continuous_generator Sig hα).comp_stronglyMeasurable
          (h.measurable n j hj).stronglyMeasurable).const_smul _) hg
    have e1 : Y = Z + g + (L + (1 / 2 : ℝ) • W) := by
      rw [hZdef]
      abel
    filter_upwards [condExp_add (hZ.add hg) hLW (𝓕 n j), condExp_add hZ hg (𝓕 n j),
      condExp_add hL (hW.smul (1 / 2 : ℝ)) (𝓕 n j), condExp_smul (1 / 2 : ℝ) W (𝓕 n j), hL0, hW0]
      with ω h1 h2 h3 h4 h5 h6
    rw [e1, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, hgm, Pi.zero_apply,
      zero_add, Pi.smul_apply, add_right_comm, add_sub_cancel_right]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
    gcongr
  have i6 : Integrable (fun ω ↦ ‖(P[Z | 𝓕 n j]) ω‖) P := integrable_condExp.norm
  calc ∫ ω, ‖(P[Y | 𝓕 n j]) ω - ((j : ℝ) + 1)⁻¹ • generator α Sig f (G n j ω)‖ ∂P
      ≤ ∫ ω, (‖(P[Z | 𝓕 n j]) ω‖ +
          1 / 2 * (Cw * ((j : ℝ) * (j + 1))⁻¹) * (1 + ‖G n j ω‖) ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (i6.add (i1.const_mul _)) hdec
    _ = ∫ ω, ‖(P[Z | 𝓕 n j]) ω‖ ∂P +
          1 / 2 * (Cw * ((j : ℝ) * (j + 1))⁻¹) * ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P := by
        rw [integral_add i6 (i1.const_mul _), integral_const_mul]
    _ ≤ (C * Cr * ((j : ℝ) * (j + 1))⁻¹ * K₁ + C / 2 * (Ka * (((j : ℝ) + 1)⁻¹) ^ 2) +
          ε₁ * (Ki * ((j : ℝ) + 1)⁻¹) + 2 * C * c₀ j) +
          1 / 2 * (Cw * ((j : ℝ) * (j + 1))⁻¹) * K₁ := by
        gcongr
        · exact (integral_norm_condExp_le Z).trans hZint
        · exact hK₁ n hn j hj
    _ = ε₁ * Ki * ((j : ℝ) + 1)⁻¹ + ((C * Cr + 1 / 2 * Cw) * K₁ * ((j : ℝ) * (j + 1))⁻¹ +
          C / 2 * Ka * (((j : ℝ) + 1)⁻¹) ^ 2 + 2 * C * c₀ j) := by ring
    _ ≤ _ := by
        gcongr
        rw [hε₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end DiffusionScheme

end RWSD
