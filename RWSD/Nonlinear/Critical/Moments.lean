module

public import RWSD.Nonlinear.Basic
public import RWSD.Nonlinear.Critical.Clock

/-! # Moments of the increments of a diffusion scheme

Let `(G n j)` be a diffusion scheme. We write the increments as

`G_{j+1} - G_j = a_j + b_j`, where `b_j = U_{j+1} / √(j+1)` is the martingale part and
`a_j = (F(G_j) + R_j) / (j+1)` is the drift part.

This file contains the estimates `‖a_j‖ ≤ A (1 + ‖G_j‖) / (j+1)`, `𝔼‖a_j‖² ≤ K / (j+1)²` and
`𝔼‖b_j‖² ≤ K / (j+1)`, the estimate of `𝔼[‖U_{j+1}‖²; A]` for events `A` of the past, and the
truncated second moments of the increments, all with constants that do not depend on the row. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- `‖F(x)‖ ≤ 1 + 2 ‖x‖` for the drift `F(x) = -x/2 + H(x)`. -/
theorem DiffusionScheme.norm_limitDrift_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (x : Vec d) :
    ‖limitDrift α x‖ ≤ 1 + 2 * ‖x‖ := by
  have h1 : ‖-(1 / 2 : ℝ) • x‖ = 1 / 2 * ‖x‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  have h2 := norm_add_le (-(1 / 2 : ℝ) • x) (driftField α x)
  have h3 := norm_driftField_le hα hα1 x
  rw [limitDrift]
  linarith [norm_nonneg x]

/-- The drift `F(x) = -x/2 + H(x)` is continuous. -/
theorem DiffusionScheme.continuous_limitDrift {α : ℝ} (hα : 0 < α) :
    Continuous (limitDrift α : Vec d → Vec d) :=
  (continuous_const_smul _).add (continuous_driftField hα)

/-- The martingale part `b_j = U_{j+1} / √(j+1)` of the increment `G_{j+1} - G_j`. -/
noncomputable def noiseStep (U : ℕ → ℕ → Ω → Vec d) (n j : ℕ) (ω : Ω) : Vec d :=
  (√((j : ℝ) + 1))⁻¹ • U n (j + 1) ω

/-- The drift part `a_j = G_{j+1} - G_j - U_{j+1} / √(j+1)` of the increment `G_{j+1} - G_j`. -/
noncomputable def driftStep (G U : ℕ → ℕ → Ω → Vec d) (n j : ℕ) (ω : Ω) : Vec d :=
  G n (j + 1) ω - G n j ω - noiseStep U n j ω

theorem driftStep_add_noiseStep (G U : ℕ → ℕ → Ω → Vec d) (n j : ℕ) (ω : Ω) :
    driftStep G U n j ω + noiseStep U n j ω = G n (j + 1) ω - G n j ω :=
  sub_add_cancel _ _

theorem norm_noiseStep_sq (U : ℕ → ℕ → Ω → Vec d) (n j : ℕ) (ω : Ω) :
    ‖noiseStep U n j ω‖ ^ 2 = ((j : ℝ) + 1)⁻¹ * ‖U n (j + 1) ω‖ ^ 2 := by
  rw [noiseStep, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity)]

theorem norm_noiseStep_rpow (U : ℕ → ℕ → Ω → Vec d) (n j : ℕ) (ω : Ω) (p : ℝ) :
    ‖noiseStep U n j ω‖ ^ p = ((j : ℝ) + 1) ^ (-(p / 2)) * ‖U n (j + 1) ω‖ ^ p := by
  have h0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  rw [noiseStep, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul h0, Real.rpow_neg h0]
  congr 3
  ring

namespace DiffusionScheme

variable {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}
  {G U : ℕ → ℕ → Ω → Vec d}

/-! ### Measurability and integrability -/

theorem measurable' (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hj : n ≤ j) :
    Measurable (G n j) :=
  (h.measurable n j hj).mono ((𝓕 n).le j) le_rfl

theorem measurable_noise' (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hj : n ≤ j) :
    Measurable (U n (j + 1)) :=
  (h.measurable_noise n j hj).mono ((𝓕 n).le (j + 1)) le_rfl

theorem measurable_noiseStep (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hj : n ≤ j) :
    Measurable[𝓕 n (j + 1)] (noiseStep U n j) :=
  (measurable_const_smul (√((j : ℝ) + 1))⁻¹).comp (h.measurable_noise n j hj)

theorem measurable_noiseStep' (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hj : n ≤ j) :
    Measurable (noiseStep U n j) :=
  (h.measurable_noiseStep hj).mono ((𝓕 n).le (j + 1)) le_rfl

theorem measurable_driftStep (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hj : n ≤ j) :
    Measurable (driftStep G U n j) :=
  ((h.measurable' (hj.trans j.le_succ)).sub (h.measurable' hj)).sub (h.measurable_noiseStep' hj)

theorem memLp_two (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    MemLp (G n j) 2 P := by
  obtain ⟨K, -, hK⟩ := h.moment
  exact (memLp_two_iff_integrable_sq_norm (h.measurable' hj).aestronglyMeasurable).2
    (hK n hn j hj).1

theorem memLp_two_noise [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ}
    (hn : 1 ≤ n) (hj : n ≤ j) : MemLp (U n (j + 1)) 2 P := by
  obtain ⟨p, hp, K, -, hK⟩ := h.noise_moment
  have hp0 : 0 < p := by linarith
  have h1 : MemLp (U n (j + 1)) (ENNReal.ofReal p) P := by
    rw [← integrable_norm_rpow_iff (h.measurable_noise' hj).aestronglyMeasurable
      (by simpa using hp0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    exact (hK n hn j hj).1
  refine h1.mono_exponent ?_
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal hp.le

theorem memLp_two_noiseStep [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) : MemLp (noiseStep U n j) 2 P :=
  (h.memLp_two_noise hn hj).const_smul (√((j : ℝ) + 1))⁻¹

theorem memLp_two_driftStep [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) : MemLp (driftStep G U n j) 2 P :=
  ((h.memLp_two hn (hj.trans j.le_succ)).sub (h.memLp_two hn hj)).sub (h.memLp_two_noiseStep hn hj)

theorem memLp_two_increment (h : DiffusionScheme P 𝓕 α Sig G U)
    {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) : MemLp (fun ω ↦ G n (j + 1) ω - G n j ω) 2 P :=
  (h.memLp_two hn (hj.trans j.le_succ)).sub (h.memLp_two hn hj)

/-- `𝔼[b_j | ℱ_j] = 0`. -/
theorem condExp_noiseStep (h : DiffusionScheme P 𝓕 α Sig G U) {n j : ℕ} (hn : 1 ≤ n)
    (hj : n ≤ j) : P[noiseStep U n j | 𝓕 n j] =ᵐ[P] 0 := by
  filter_upwards [condExp_smul (μ := P) (√((j : ℝ) + 1))⁻¹ (U n (j + 1)) (𝓕 n j),
    h.condExp_noise n hn j hj] with ω h1 h2
  change (P[(√((j : ℝ) + 1))⁻¹ • U n (j + 1) | 𝓕 n j]) ω = 0
  rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]

/-! ### Estimates with constants that do not depend on the row -/

/-- `‖a_j - F(G_j) / (j+1)‖ ≤ C (1 + ‖G_j‖) / (j (j+1))`. -/
theorem exists_norm_driftStep_sub_le (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ j ≥ n, ∀ ω,
      ‖driftStep G U n j ω - ((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)‖ ≤
        C * ((j : ℝ) * (j + 1))⁻¹ * (1 + ‖G n j ω‖) := by
  obtain ⟨C, hC0, hC⟩ := h.recursion
  refine ⟨C, hC0, fun n hn j hj ω ↦ ?_⟩
  have h1 := hC n hn j hj ω
  rw [div_eq_mul_inv] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  rw [driftStep, noiseStep]
  abel

/-- `‖a_j‖ ≤ A (1 + ‖G_j‖) / (j+1)`. -/
theorem exists_norm_driftStep_le (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n ≥ 1, ∀ j ≥ n, ∀ ω,
      ‖driftStep G U n j ω‖ ≤ A * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_driftStep_sub_le
  refine ⟨2 + C, by positivity, fun n hn j hj ω ↦ ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hn.trans hj
  have h1 := hC n hn j hj ω
  have h2 : ‖((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)‖ ≤
      ((j : ℝ) + 1)⁻¹ * (2 * (1 + ‖G n j ω‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    linarith [norm_limitDrift_le hα hα1.le (G n j ω)]
  have h3 : ((j : ℝ) * (j + 1))⁻¹ ≤ ((j : ℝ) + 1)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith
  calc ‖driftStep G U n j ω‖
      ≤ ‖driftStep G U n j ω - ((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)‖ +
        ‖((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)‖ := by
        simpa using norm_add_le (driftStep G U n j ω - ((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω))
          (((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω))
    _ ≤ C * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) + ((j : ℝ) + 1)⁻¹ * (2 * (1 + ‖G n j ω‖)) := by
        refine add_le_add (h1.trans ?_) h2
        gcongr
    _ = (2 + C) * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) := by ring

/-- `𝔼(1 + ‖G_j‖)² ≤ K` for all rows. -/
theorem exists_integral_one_add_norm_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n, ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P ≤ K := by
  obtain ⟨K, hK0, hK⟩ := h.moment
  refine ⟨2 + 2 * K, by positivity, fun n hn j hj ↦ ?_⟩
  have h1 := (hK n hn j hj).1
  calc ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P ≤ ∫ ω, (2 + 2 * ‖G n j ω‖ ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
          ((integrable_const _).add (h1.const_mul 2)) (ae_of_all _ fun ω ↦ ?_)
        have := sq_nonneg (1 - ‖G n j ω‖)
        simp only
        linarith
    _ = 2 + 2 * ∫ ω, ‖G n j ω‖ ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (h1.const_mul 2), integral_const_mul]
        simp
    _ ≤ 2 + 2 * K := by linarith [(hK n hn j hj).2]

theorem integrable_one_add_norm_sq [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) : Integrable (fun ω ↦ (1 + ‖G n j ω‖) ^ 2) P :=
  ((memLp_const (1 : ℝ)).add (h.memLp_two hn hj).norm).integrable_sq

/-- `𝔼‖a_j‖² ≤ K / (j+1)²`. -/
theorem exists_integral_driftStep_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n,
      ∫ ω, ‖driftStep G U n j ω‖ ^ 2 ∂P ≤ K * (((j : ℝ) + 1)⁻¹) ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := h.exists_norm_driftStep_le hα hα1
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_one_add_norm_sq_le
  refine ⟨A ^ 2 * K, by positivity, fun n hn j hj ↦ ?_⟩
  calc ∫ ω, ‖driftStep G U n j ω‖ ^ 2 ∂P
      ≤ ∫ ω, (A * ((j : ℝ) + 1)⁻¹) ^ 2 * (1 + ‖G n j ω‖) ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
          ((h.integrable_one_add_norm_sq hn hj).const_mul _) (ae_of_all _ fun ω ↦ ?_)
        simp only
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hA n hn j hj ω) 2
    _ = (A * ((j : ℝ) + 1)⁻¹) ^ 2 * ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (A * ((j : ℝ) + 1)⁻¹) ^ 2 * K := by gcongr; exact hK n hn j hj
    _ = A ^ 2 * K * (((j : ℝ) + 1)⁻¹) ^ 2 := by ring

/-- For events `A` of the past we have `𝔼[‖U_{j+1}‖²; A] ≤ K (P(A) + 1/j)`. -/
theorem exists_setIntegral_noise_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n, ∀ A, MeasurableSet[𝓕 n j] A →
      ∫ ω in A, ‖U n (j + 1) ω‖ ^ 2 ∂P ≤ K * (P.real A + (j : ℝ)⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := h.condExp_noise_mul
  obtain ⟨K, hK0, hK⟩ := h.moment
  set S := ∑ a, |Sig a a| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨S + d * (C * (1 + K)), by positivity, fun n hn j hj A hA ↦ ?_⟩
  have hA' : MeasurableSet A := (𝓕 n).le j A hA
  have hU := h.memLp_two_noise hn hj
  have hUa : ∀ a, MemLp (fun ω ↦ U n (j + 1) ω a) 2 P := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hU
  have hint : ∀ a, Integrable (fun ω ↦ U n (j + 1) ω a * U n (j + 1) ω a) P := fun a ↦
    (hUa a).integrable_mul (hUa a)
  have hG := (hK n hn j hj).1
  have h1 : ∀ a, ∫ ω in A, U n (j + 1) ω a * U n (j + 1) ω a ∂P ≤
      |Sig a a| * P.real A + C * (1 + K) * (j : ℝ)⁻¹ := by
    intro a
    rw [← setIntegral_condExp ((𝓕 n).le j) (hint a) hA]
    have h3 : Integrable (fun ω ↦ C / j * (1 + ‖G n j ω‖ ^ 2)) P :=
      ((integrable_const _).add hG).const_mul _
    calc ∫ ω in A, (P[fun ω ↦ U n (j + 1) ω a * U n (j + 1) ω a | 𝓕 n j]) ω ∂P
        ≤ ∫ ω in A, (|Sig a a| + C / j * (1 + ‖G n j ω‖ ^ 2)) ∂P := by
          refine setIntegral_mono_ae integrable_condExp.integrableOn
            ((integrable_const _).add h3).integrableOn ?_
          filter_upwards [hC n hn j hj a a] with ω h4
          linarith [(abs_le.1 h4).2, le_abs_self (Sig a a)]
      _ = |Sig a a| * P.real A + ∫ ω in A, C / j * (1 + ‖G n j ω‖ ^ 2) ∂P := by
          rw [integral_add (integrable_const _).integrableOn h3.integrableOn]
          simp [mul_comm]
      _ ≤ |Sig a a| * P.real A + ∫ ω, C / j * (1 + ‖G n j ω‖ ^ 2) ∂P := by
          refine add_le_add le_rfl (setIntegral_le_integral h3 (ae_of_all _ fun ω ↦ ?_))
          simp only [Pi.zero_apply]
          positivity
      _ ≤ |Sig a a| * P.real A + C * (1 + K) * (j : ℝ)⁻¹ := by
          rw [integral_const_mul, integral_add (integrable_const _) hG]
          have h5 := (hK n hn j hj).2
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [div_eq_mul_inv, mul_assoc C, mul_assoc C, mul_comm (j : ℝ)⁻¹]
          gcongr
  have h2 : ∫ ω in A, ‖U n (j + 1) ω‖ ^ 2 ∂P =
      ∑ a, ∫ ω in A, U n (j + 1) ω a * U n (j + 1) ω a ∂P := by
    simp_rw [norm_sq_eq_sum_mul]
    exact integral_finsetSum _ fun a _ ↦ (hint a).integrableOn
  rw [h2]
  calc ∑ a, ∫ ω in A, U n (j + 1) ω a * U n (j + 1) ω a ∂P
      ≤ ∑ a, (|Sig a a| * P.real A + C * (1 + K) * (j : ℝ)⁻¹) :=
        Finset.sum_le_sum fun a _ ↦ h1 a
    _ = S * P.real A + d * (C * (1 + K)) * (j : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (S + d * (C * (1 + K))) * (P.real A + (j : ℝ)⁻¹) := by
        have h6 : 0 ≤ S * (j : ℝ)⁻¹ := by positivity
        have h7 : 0 ≤ d * (C * (1 + K)) * P.real A := by positivity
        linarith

/-- `𝔼‖b_j‖² ≤ K / (j+1)`. -/
theorem exists_integral_noiseStep_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n,
      ∫ ω, ‖noiseStep U n j ω‖ ^ 2 ∂P ≤ K * ((j : ℝ) + 1)⁻¹ := by
  obtain ⟨K, hK0, hK⟩ := h.exists_setIntegral_noise_sq_le
  refine ⟨2 * K, by positivity, fun n hn j hj ↦ ?_⟩
  have h1 := hK n hn j hj Set.univ MeasurableSet.univ
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hn.trans hj
  have h2 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj1
  rw [setIntegral_univ, probReal_univ] at h1
  simp_rw [norm_noiseStep_sq]
  rw [integral_const_mul, mul_comm]
  gcongr
  nlinarith

/-- `𝔼‖G_{j+1} - G_j‖² ≤ K / (j+1)`. -/
theorem exists_integral_increment_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n,
      ∫ ω, ‖G n (j + 1) ω - G n j ω‖ ^ 2 ∂P ≤ K * ((j : ℝ) + 1)⁻¹ := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.exists_integral_driftStep_sq_le hα hα1
  obtain ⟨K₂, hK₂0, hK₂⟩ := h.exists_integral_noiseStep_sq_le
  refine ⟨2 * K₁ + 2 * K₂, by positivity, fun n hn j hj ↦ ?_⟩
  have i1 := (h.memLp_two_driftStep hn hj).integrable_norm_pow two_ne_zero
  have i2 := (h.memLp_two_noiseStep hn hj).integrable_norm_pow two_ne_zero
  have hj0 : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  calc ∫ ω, ‖G n (j + 1) ω - G n j ω‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖driftStep G U n j ω‖ ^ 2 + 2 * ‖noiseStep U n j ω‖ ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity)
          ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ fun ω ↦ ?_)
        simp only
        rw [← driftStep_add_noiseStep G U n j ω]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (driftStep G U n j ω) (noiseStep U n j ω)) 2
        have h2 := sq_nonneg (‖driftStep G U n j ω‖ - ‖noiseStep U n j ω‖)
        linarith
    _ = 2 * ∫ ω, ‖driftStep G U n j ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖noiseStep U n j ω‖ ^ 2 ∂P := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (K₁ * (((j : ℝ) + 1)⁻¹) ^ 2) + 2 * (K₂ * ((j : ℝ) + 1)⁻¹) := by
        gcongr
        · exact hK₁ n hn j hj
        · exact hK₂ n hn j hj
    _ ≤ 2 * (K₁ * ((j : ℝ) + 1)⁻¹) + 2 * (K₂ * ((j : ℝ) + 1)⁻¹) := by
        gcongr
        exact pow_le_of_le_one (by positivity) hj0 two_ne_zero
    _ = (2 * K₁ + 2 * K₂) * ((j : ℝ) + 1)⁻¹ := by ring

/-! ### Truncated second moments -/

/-- If `‖a + b‖ > η`, then `‖a + b‖² ≤ 4 ‖a‖² + 4 (η/2)^(2-p) ‖b‖^p`. -/
private theorem norm_add_sq_le_of_lt {E : Type*} [SeminormedAddCommGroup E] {p η : ℝ} (hp : 2 < p)
    (hη : 0 < η) (a b : E) (hab : η < ‖a + b‖) :
    ‖a + b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * (η / 2) ^ (2 - p) * ‖b‖ ^ p := by
  have h1 := norm_add_le a b
  have h2 : 0 ≤ 4 * (η / 2) ^ (2 - p) * ‖b‖ ^ p := by positivity
  rcases le_total ‖b‖ ‖a‖ with hba | hba
  · have h3 : ‖a + b‖ ^ 2 ≤ (2 * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    linarith
  · have h3 : ‖a + b‖ ^ 2 ≤ (2 * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h4 : η / 2 < ‖b‖ := by linarith
    have h5 : 0 < ‖b‖ := by linarith
    have h6 : ‖b‖ ^ 2 ≤ (η / 2) ^ (2 - p) * ‖b‖ ^ p := by
      calc ‖b‖ ^ 2 = ‖b‖ ^ (2 - p) * ‖b‖ ^ p := by
            rw [← Real.rpow_add h5, sub_add_cancel, Real.rpow_two]
        _ ≤ (η / 2) ^ (2 - p) * ‖b‖ ^ p := by
            gcongr ?_ * _
            exact Real.rpow_le_rpow_of_nonpos (by positivity) h4.le (by linarith)
    have h7 : 0 ≤ ‖a‖ ^ 2 := by positivity
    linarith

/-- For every `η > 0` the truncated second moments `𝔼[‖G_{j+1} - G_j‖²; ‖G_{j+1} - G_j‖ > η]` are
bounded by the terms of a convergent series that does not depend on the row. -/
theorem exists_integral_indicator_increment_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℕ → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧ ∀ n ≥ 1, ∀ j ≥ n,
      ∫ ω, {ω | η < ‖G n (j + 1) ω - G n j ω‖}.indicator
        (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖ ^ 2) ω ∂P ≤ c j := by
  obtain ⟨p, hp, K, hK0, hK⟩ := h.noise_moment
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.exists_integral_driftStep_sq_le hα hα1
  refine ⟨fun j ↦ 4 * K₁ * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
    4 * (η / 2) ^ (2 - p) * K * ((j : ℝ) + 1) ^ (-(p / 2)), ?_, fun j ↦ by positivity,
    fun n hn j hj ↦ ?_⟩
  · exact ((summable_add_one_rpow one_lt_two).mul_left _).add
      ((summable_add_one_rpow (by linarith)).mul_left _)
  have i1 := (h.memLp_two_driftStep hn hj).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω ↦ ‖noiseStep U n j ω‖ ^ p) P := by
    simp_rw [norm_noiseStep_rpow]
    exact (hK n hn j hj).1.const_mul _
  calc ∫ ω, {ω | η < ‖G n (j + 1) ω - G n j ω‖}.indicator
        (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖ ^ 2) ω ∂P
      ≤ ∫ ω, (4 * ‖driftStep G U n j ω‖ ^ 2 +
          4 * (η / 2) ^ (2 - p) * ‖noiseStep U n j ω‖ ^ p) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_)
          ((i1.const_mul 4).add (i2.const_mul _)) (ae_of_all _ fun ω ↦ ?_)
        · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
        · by_cases hω : η < ‖G n (j + 1) ω - G n j ω‖
          · rw [Set.indicator_of_mem (show ω ∈ {ω | η < ‖G n (j + 1) ω - G n j ω‖} from hω)]
            rw [← driftStep_add_noiseStep G U n j ω] at hω ⊢
            exact norm_add_sq_le_of_lt hp hη _ _ hω
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | η < ‖G n (j + 1) ω - G n j ω‖} from hω)]
            positivity
    _ = 4 * ∫ ω, ‖driftStep G U n j ω‖ ^ 2 ∂P + 4 * (η / 2) ^ (2 - p) *
          (((j : ℝ) + 1) ^ (-(p / 2)) * ∫ ω, ‖U n (j + 1) ω‖ ^ p ∂P) := by
        rw [integral_add (i1.const_mul 4) (i2.const_mul _), integral_const_mul, integral_const_mul]
        simp_rw [norm_noiseStep_rpow]
        rw [integral_const_mul]
    _ ≤ 4 * (K₁ * (((j : ℝ) + 1)⁻¹) ^ 2) + 4 * (η / 2) ^ (2 - p) *
          (((j : ℝ) + 1) ^ (-(p / 2)) * K) := by
        gcongr
        · exact hK₁ n hn j hj
        · exact (hK n hn j hj).2
    _ = 4 * K₁ * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
          4 * (η / 2) ^ (2 - p) * K * ((j : ℝ) + 1) ^ (-(p / 2)) := by
        rw [Real.rpow_neg (by positivity) 2, Real.rpow_two, inv_pow]
        ring

end DiffusionScheme

end RWSD
