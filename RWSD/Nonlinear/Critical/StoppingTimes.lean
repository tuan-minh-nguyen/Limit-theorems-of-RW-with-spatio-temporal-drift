module

public import RWSD.Nonlinear.Critical.Moments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Process.Stopping

/-! # Sums over random windows

This file prepares the verification of Aldous' tightness criterion in the proof of Lemma 2.4 of the
manuscript. Let `(G n j)` be a diffusion scheme, and let `A_j`, `j ≥ n`, be events of the row `n`
such that `A_j` belongs to the past at the time `j` and `∑_j 1_{A_j} / (j+1) ≤ δ`. The main example
is `A_j = {σ ≤ j < τ}` with two stopping times `σ ≤ τ` such that `t_τ - t_σ ≤ δ`. We estimate the
sum

`∑_j 1_{A_j} (G_{j+1} - G_j)`,

which is equal to `G_τ - G_σ` in the example. Since martingale differences are orthogonal, the
martingale part of the sum has a second moment of the order `δ + 1/n`. On the event that `‖G_j‖ ≤ R`
for all indices `j` under consideration, the drift part is at most `C (1 + R) δ`.

The file also contains Doob's maximal inequality for martingales with values in `ℝ^d`, which is used
for the maximum of the scheme over a time window. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω}

/-! ### Orthogonality of martingale differences and Doob's inequality -/

/-- If `V` is measurable with respect to `m` and `𝔼[W | m] = 0`, then `𝔼⟪V, W⟫ = 0`. -/
theorem integral_inner_eq_zero_of_condExp [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) {V W : Ω → Vec d} (hV : Measurable[m] V) (hV2 : MemLp V 2 P) (hW2 : MemLp W 2 P)
    (hW : P[W | m] =ᵐ[P] 0) : ∫ ω, ⟪V ω, W ω⟫ ∂P = 0 := by
  have h1 : Integrable (fun ω ↦ innerSL ℝ (V ω) (W ω)) P := integrable_inner_of_memLp_two hV2 hW2
  have h2 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hV.stronglyMeasurable h1
    (hW2.integrable one_le_two)
  calc ∫ ω, ⟪V ω, W ω⟫ ∂P = ∫ ω, (P[fun ω ↦ innerSL ℝ (V ω) (W ω) | m]) ω ∂P :=
        (integral_condExp hm).symm
    _ = ∫ _, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h2, hW] with ω h3 h4
        rw [h3, h4, Pi.zero_apply, map_zero]
    _ = 0 := integral_zero _ _

/-- Martingale differences are orthogonal: `𝔼‖∑_j V_j‖² = ∑_j 𝔼‖V_j‖²`. -/
theorem integral_norm_sum_Ico_sq [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {V : ℕ → Ω → Vec d}
    {n : ℕ} (hVm : ∀ j, n ≤ j → Measurable[ℱ (j + 1)] (V j)) (hV2 : ∀ j, n ≤ j → MemLp (V j) 2 P)
    (hV0 : ∀ j, n ≤ j → P[V j | ℱ j] =ᵐ[P] 0) {N : ℕ} (hN : n ≤ N) :
    ∫ ω, ‖∑ j ∈ Finset.Ico n N, V j ω‖ ^ 2 ∂P =
      ∑ j ∈ Finset.Ico n N, ∫ ω, ‖V j ω‖ ^ 2 ∂P := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : MemLp (fun ω ↦ ∑ j ∈ Finset.Ico n N, V j ω) 2 P :=
      memLp_finsetSum _ fun j hj ↦ hV2 j (Finset.mem_Ico.1 hj).1
    have h2 : Measurable[ℱ N] fun ω ↦ ∑ j ∈ Finset.Ico n N, V j ω :=
      Finset.measurable_fun_sum _ fun j hj ↦
        (hVm j (Finset.mem_Ico.1 hj).1).mono (ℱ.mono (Finset.mem_Ico.1 hj).2) le_rfl
    have h3 := integral_inner_eq_zero_of_condExp (ℱ.le N) h2 h1 (hV2 N hN) (hV0 N hN)
    have i1 := h1.integrable_norm_pow two_ne_zero
    have i2 := (integrable_inner_of_memLp_two h1 (hV2 N hN)).const_mul 2
    have i3 := (hV2 N hN).integrable_norm_pow two_ne_zero
    have i4 : Integrable (fun ω ↦ ‖∑ j ∈ Finset.Ico n N, V j ω‖ ^ 2 +
        2 * ⟪∑ j ∈ Finset.Ico n N, V j ω, V N ω⟫) P := i1.add i2
    rw [Finset.sum_Ico_succ_top hN, ← ih]
    simp_rw [Finset.sum_Ico_succ_top hN, norm_add_sq_real]
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, h3, mul_zero, add_zero]

/-- The squares of the norms of the partial sums of martingale differences form a submartingale. -/
theorem submartingale_norm_sum_Ico_sq [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {V : ℕ → Ω → Vec d} {n : ℕ} (hVm : ∀ j, n ≤ j → Measurable[ℱ (j + 1)] (V j))
    (hV2 : ∀ j, n ≤ j → MemLp (V j) 2 P) (hV0 : ∀ j, n ≤ j → P[V j | ℱ j] =ᵐ[P] 0) :
    Submartingale (fun l ω ↦ ‖∑ j ∈ Finset.Ico n l, V j ω‖ ^ 2) ℱ P := by
  have hm : ∀ l, Measurable[ℱ l] fun ω ↦ ∑ j ∈ Finset.Ico n l, V j ω := fun l ↦
    Finset.measurable_fun_sum _ fun j hj ↦
      (hVm j (Finset.mem_Ico.1 hj).1).mono (ℱ.mono (Finset.mem_Ico.1 hj).2) le_rfl
  have hL : ∀ l, MemLp (fun ω ↦ ∑ j ∈ Finset.Ico n l, V j ω) 2 P := fun l ↦
    memLp_finsetSum _ fun j hj ↦ hV2 j (Finset.mem_Ico.1 hj).1
  refine submartingale_of_setIntegral_le_succ
    (fun l ↦ ((measurable_norm.pow_const 2).comp (hm l)).stronglyMeasurable)
    (fun l ↦ (hL l).integrable_norm_pow two_ne_zero) fun l s hs ↦ ?_
  rcases lt_or_ge l n with hl | hl
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
  -- the mixed term vanishes on the event `s` of the past
  have h1 : ∫ ω in s, ⟪∑ j ∈ Finset.Ico n l, V j ω, V l ω⟫ ∂P = 0 := by
    have h0 : Measurable[ℱ l] (s.indicator fun ω ↦ ∑ j ∈ Finset.Ico n l, V j ω) :=
      @Measurable.indicator _ _ _ _ (ℱ l) _ _ (hm l) hs
    have h2 := integral_inner_eq_zero_of_condExp (ℱ.le l) h0
      ((hL l).indicator (ℱ.le l _ hs)) (hV2 l hl) (hV0 l hl)
    rw [← integral_indicator (ℱ.le l _ hs), ← h2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, inner_zero_left]
  have i1 := ((hL l).integrable_norm_pow two_ne_zero).integrableOn (s := s)
  have i2 := ((integrable_inner_of_memLp_two (hL l) (hV2 l hl)).const_mul 2).integrableOn (s := s)
  have i3 := ((hV2 l hl).integrable_norm_pow two_ne_zero).integrableOn (s := s)
  have i4 : IntegrableOn (fun ω ↦ ‖∑ j ∈ Finset.Ico n l, V j ω‖ ^ 2 +
      2 * ⟪∑ j ∈ Finset.Ico n l, V j ω, V l ω⟫) s P := i1.add i2
  simp_rw [Finset.sum_Ico_succ_top hl, norm_add_sq_real]
  rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, h1, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)

/-- **Doob's maximal inequality** for martingale differences with values in `ℝ^d`:
`c² P(max_{n ≤ l ≤ N} ‖∑_{n ≤ j < l} V_j‖ ≥ c) ≤ ∑_{n ≤ j < N} 𝔼‖V_j‖²`. -/
theorem measureReal_max_norm_sum_Ico_le [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {V : ℕ → Ω → Vec d} {n : ℕ} (hVm : ∀ j, n ≤ j → Measurable[ℱ (j + 1)] (V j))
    (hV2 : ∀ j, n ≤ j → MemLp (V j) 2 P) (hV0 : ∀ j, n ≤ j → P[V j | ℱ j] =ᵐ[P] 0) {N : ℕ}
    (hN : n ≤ N) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ l ≤ N, c ≤ ‖∑ j ∈ Finset.Ico n l, V j ω‖} ≤
      (∑ j ∈ Finset.Ico n N, ∫ ω, ‖V j ω‖ ^ 2 ∂P) / c ^ 2 := by
  have hsub := submartingale_norm_sum_Ico_sq ℱ hVm hV2 hV0
  set f : ℕ → Ω → ℝ := fun l ω ↦ ‖∑ j ∈ Finset.Ico n l, V j ω‖ ^ 2 with hf
  have hf0 : 0 ≤ f := fun l ω ↦ sq_nonneg _
  have h1 := maximal_ineq hsub hf0 (ε := ⟨c ^ 2, sq_nonneg c⟩) N
  set B : Set Ω := {ω | ((⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) : ℝ) ≤
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ f k ω} with hB
  have h2 : {ω | ∃ l ≤ N, c ≤ ‖∑ j ∈ Finset.Ico n l, V j ω‖} ⊆ B := by
    rintro ω ⟨l, hl, hcl⟩
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
    exact pow_le_pow_left₀ hc.le hcl 2
  have h3 : ∫ ω in B, f N ω ∂P ≤ ∑ j ∈ Finset.Ico n N, ∫ ω, ‖V j ω‖ ^ 2 ∂P := by
    rw [← integral_norm_sum_Ico_sq ℱ hVm hV2 hV0 hN]
    exact setIntegral_le_integral (hsub.integrable N) (ae_of_all _ fun ω ↦ hf0 N ω)
  have h4 : c ^ 2 * P.real B ≤ ∑ j ∈ Finset.Ico n N, ∫ ω, ‖V j ω‖ ^ 2 ∂P := by
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (h1.trans (ENNReal.ofReal_le_ofReal h3))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at h5
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h2) (sq_nonneg c)).trans h4

namespace DiffusionScheme

variable {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}
  {G U : ℕ → ℕ → Ω → Vec d}

/-! ### Sums of increments over random windows -/

section Window

variable {n N : ℕ} {A : ℕ → Set Ω} {T δ : ℝ}

/-- The expected length of a random window, `∑_j P(A_j) / (j+1)`, is at most `δ` if every window has
length at most `δ`. -/
theorem sum_inv_mul_measureReal_le [IsProbabilityMeasure P]
    (hA : ∀ j, n ≤ j → j < N → MeasurableSet (A j))
    (hδ : ∀ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω ≤ δ) :
    ∑ j ∈ Finset.Ico n N, ((j : ℝ) + 1)⁻¹ * P.real (A j) ≤ δ := by
  have hA' : ∀ j ∈ Finset.Ico n N, MeasurableSet (A j) := fun j hj ↦
    hA j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  calc ∑ j ∈ Finset.Ico n N, ((j : ℝ) + 1)⁻¹ * P.real (A j)
      = ∫ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω ∂P := by
        rw [integral_finsetSum _ fun j hj ↦ (integrable_const _).indicator (hA' j hj)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_indicator_const _ (hA' j hj), smul_eq_mul, mul_comm]
    _ ≤ ∫ _, δ ∂P := by
        refine integral_mono (integrable_finsetSum _ fun j hj ↦
          (integrable_const _).indicator (hA' j hj)) (integrable_const _) hδ
    _ = δ := by simp

/-- The drift part of the sum over a random window, see (18) in the manuscript: if `‖G_j‖ ≤ R` for all
`n ≤ j < N`, then `‖∑_j 1_{A_j} a_j‖ ≤ C (1 + R) δ`. -/
theorem exists_norm_window_driftStep_le (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ (N : ℕ) (A : ℕ → Set Ω) (δ : ℝ), ∀ R ≥ 0, ∀ ω,
      ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω ≤ δ →
      (∀ j ∈ Finset.Ico n N, ‖G n j ω‖ ≤ R) →
      ‖∑ j ∈ Finset.Ico n N, (A j).indicator (driftStep G U n j) ω‖ ≤ C * (1 + R) * δ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_driftStep_le hα hα1
  refine ⟨C, hC0, fun n hn N A δ R hR ω hδ hG ↦ ?_⟩
  calc ‖∑ j ∈ Finset.Ico n N, (A j).indicator (driftStep G U n j) ω‖
      ≤ ∑ j ∈ Finset.Ico n N, ‖(A j).indicator (driftStep G U n j) ω‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico n N,
          C * (1 + R) * (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        by_cases hω : ω ∈ A j
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          calc ‖driftStep G U n j ω‖ ≤ C * ((j : ℝ) + 1)⁻¹ * (1 + ‖G n j ω‖) :=
                hC n hn j (Finset.mem_Ico.1 hj).1 ω
            _ ≤ C * ((j : ℝ) + 1)⁻¹ * (1 + R) := by
                gcongr
                exact hG j hj
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero, mul_zero]
    _ = C * (1 + R) * ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω := by
        rw [Finset.mul_sum]
    _ ≤ C * (1 + R) * δ := by gcongr

/-- The martingale part of the sum over a random window: `𝔼‖∑_j 1_{A_j} b_j‖² ≤ C (δ + 1/n)`. -/
theorem exists_integral_window_noiseStep_sq_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ N ≥ n, ∀ A : ℕ → Set Ω,
      (∀ j, n ≤ j → j < N → MeasurableSet[𝓕 n j] (A j)) → ∀ δ : ℝ,
      (∀ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω ≤ δ) →
      MemLp (fun ω ↦ ∑ j ∈ Finset.Ico n N, (A j).indicator (noiseStep U n j) ω) 2 P ∧
      ∫ ω, ‖∑ j ∈ Finset.Ico n N, (A j).indicator (noiseStep U n j) ω‖ ^ 2 ∂P ≤
        C * (δ + (n : ℝ)⁻¹) := by
  obtain ⟨K, hK0, hK⟩ := h.exists_setIntegral_noise_sq_le
  refine ⟨K, hK0, fun n hn N hN A hA δ hδ ↦ ?_⟩
  -- replace the events with `j ≥ N` by the empty set
  set B : ℕ → Set Ω := fun j ↦ if j < N then A j else ∅ with hB
  have hBA : ∀ j ∈ Finset.Ico n N, B j = A j := fun j hj ↦ if_pos (Finset.mem_Ico.1 hj).2
  have hBm : ∀ j, n ≤ j → MeasurableSet[𝓕 n j] (B j) := by
    intro j hj
    by_cases h1 : j < N
    · rw [hB]
      simpa only [if_pos h1] using hA j hj h1
    · rw [hB]
      simp only [if_neg h1, MeasurableSet.empty]
  have hV2 : ∀ j, n ≤ j → MemLp ((B j).indicator (noiseStep U n j)) 2 P := fun j hj ↦
    (h.memLp_two_noiseStep hn hj).indicator ((𝓕 n).le j _ (hBm j hj))
  have e1 : ∀ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (noiseStep U n j) ω =
      ∑ j ∈ Finset.Ico n N, (B j).indicator (noiseStep U n j) ω := fun ω ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [hBA j hj]
  simp_rw [e1]
  refine ⟨memLp_finsetSum _ fun j hj ↦ hV2 j (Finset.mem_Ico.1 hj).1, ?_⟩
  rw [integral_norm_sum_Ico_sq (𝓕 n) (fun j hj ↦ ?_) hV2 (fun j hj ↦ ?_) hN]
  · have h2 : ∀ j ∈ Finset.Ico n N, ∫ ω, ‖(B j).indicator (noiseStep U n j) ω‖ ^ 2 ∂P ≤
        K * (((j : ℝ) + 1)⁻¹ * P.real (A j) + ((j : ℝ) * (j + 1))⁻¹) := by
      intro j hj
      rw [hBA j hj]
      rw [Finset.mem_Ico] at hj
      have h3 : ∀ ω, ‖(A j).indicator (noiseStep U n j) ω‖ ^ 2 =
          (A j).indicator (fun ω ↦ ((j : ℝ) + 1)⁻¹ * ‖U n (j + 1) ω‖ ^ 2) ω := by
        intro ω
        by_cases hω : ω ∈ A j
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, norm_noiseStep_sq]
        · simp [Set.indicator_of_notMem hω]
      simp_rw [h3]
      rw [integral_indicator ((𝓕 n).le j _ (hA j hj.1 hj.2)), integral_const_mul]
      calc ((j : ℝ) + 1)⁻¹ * ∫ ω in A j, ‖U n (j + 1) ω‖ ^ 2 ∂P
          ≤ ((j : ℝ) + 1)⁻¹ * (K * (P.real (A j) + (j : ℝ)⁻¹)) := by
            gcongr
            exact hK n hn j hj.1 (A j) (hA j hj.1 hj.2)
        _ = _ := by
            rw [mul_inv]
            ring
    calc ∑ j ∈ Finset.Ico n N, ∫ ω, ‖(B j).indicator (noiseStep U n j) ω‖ ^ 2 ∂P
        ≤ ∑ j ∈ Finset.Ico n N, K * (((j : ℝ) + 1)⁻¹ * P.real (A j) + ((j : ℝ) * (j + 1))⁻¹) :=
          Finset.sum_le_sum h2
      _ = K * (∑ j ∈ Finset.Ico n N, ((j : ℝ) + 1)⁻¹ * P.real (A j) +
            ∑ j ∈ Finset.Ico n N, ((j : ℝ) * (j + 1))⁻¹) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ K * (δ + (n : ℝ)⁻¹) := by
          gcongr
          · exact sum_inv_mul_measureReal_le (fun j h1 h2 ↦ (𝓕 n).le j _ (hA j h1 h2)) hδ
          · exact sum_Ico_inv_mul_le hn N
  · exact (h.measurable_noiseStep hj).indicator ((𝓕 n).mono j.le_succ _ (hBm j hj))
  · filter_upwards [condExp_indicator ((h.memLp_two_noiseStep hn hj).integrable one_le_two)
      (hBm j hj), h.condExp_noiseStep hn hj] with ω h1 h2
    rw [h1, Pi.zero_apply]
    by_cases hω : ω ∈ B j
    · rw [Set.indicator_of_mem hω, h2, Pi.zero_apply]
    · rw [Set.indicator_of_notMem hω]

/-- The sum of the increments over a random window is small in probability if the window is short.
Suppose that the events `A_j` belong to the past at the time `j`, that `∑_j 1_{A_j} / (j+1) ≤ δ`, and
that `C (1 + R) δ ≤ ε / 2`. Then `P(‖∑_j 1_{A_j} (G_{j+1} - G_j)‖ > ε)` is at most the sum of
`P(max_j ‖G_j‖ > R)` and of `C (δ + 1/n) / ε²`. The first term comes from the drift part, and the
second one from the martingale part by Chebyshev's inequality. -/
theorem exists_measureReal_window_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ N ≥ n, ∀ A : ℕ → Set Ω,
      (∀ j, n ≤ j → j < N → MeasurableSet[𝓕 n j] (A j)) → ∀ δ : ℝ,
      (∀ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (fun _ ↦ ((j : ℝ) + 1)⁻¹) ω ≤ δ) →
      ∀ ε > 0, ∀ R ≥ 0, C * (1 + R) * δ ≤ ε / 2 →
      P.real {ω | ε < ‖∑ j ∈ Finset.Ico n N,
          (A j).indicator (fun ω ↦ G n (j + 1) ω - G n j ω) ω‖} ≤
        P.real {ω | ∃ j ∈ Finset.Ico n N, R < ‖G n j ω‖} + C * (δ + (n : ℝ)⁻¹) / ε ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.exists_norm_window_driftStep_le hα hα1
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.exists_integral_window_noiseStep_sq_le
  refine ⟨C₁ + 4 * C₂, by positivity, fun n hn N hN A hA δ hδ ε hε R hR hRδ ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hC₂ n hn N hN A hA δ hδ
  set S₁ : Ω → Vec d := fun ω ↦ ∑ j ∈ Finset.Ico n N, (A j).indicator (driftStep G U n j) ω with hS₁
  set S₂ : Ω → Vec d := fun ω ↦ ∑ j ∈ Finset.Ico n N, (A j).indicator (noiseStep U n j) ω with hS₂
  have hδ0 : 0 ≤ δ := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ω).trans
      (hδ ω)
  have e1 : ∀ ω, ∑ j ∈ Finset.Ico n N, (A j).indicator (fun ω ↦ G n (j + 1) ω - G n j ω) ω =
      S₁ ω + S₂ ω := by
    intro ω
    rw [hS₁, hS₂]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hω : ω ∈ A j
    · simp only [Set.indicator_of_mem hω, driftStep_add_noiseStep]
    · simp only [Set.indicator_of_notMem hω, add_zero]
  -- the drift part is at most `ε / 2`, if `‖G_j‖ ≤ R` for all `j`
  have m1 : ∀ ω, (∀ j ∈ Finset.Ico n N, ‖G n j ω‖ ≤ R) → ‖S₁ ω‖ ≤ ε / 2 := fun ω hω ↦ by
    refine (hC₁ n hn N A δ R hR ω (hδ ω) hω).trans (le_trans ?_ hRδ)
    gcongr
    linarith
  -- the martingale part, by Chebyshev's inequality
  have m2 : P.real {ω | ε / 2 ≤ ‖S₂ ω‖} ≤ 4 / ε ^ 2 * ∫ ω, ‖S₂ ω‖ ^ 2 ∂P := by
    have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖S₂ ω‖)
      (h2.integrable_norm_pow two_ne_zero) ((ε / 2) ^ 2)
    have h5 : {ω | ε / 2 ≤ ‖S₂ ω‖} = {ω | (ε / 2) ^ 2 ≤ ‖S₂ ω‖ ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).symm
    rw [h5]
    calc P.real {ω | (ε / 2) ^ 2 ≤ ‖S₂ ω‖ ^ 2}
        = 4 / ε ^ 2 * ((ε / 2) ^ 2 * P.real {ω | (ε / 2) ^ 2 ≤ ‖S₂ ω‖ ^ 2}) := by
          field_simp
          ring
      _ ≤ _ := by gcongr
  calc P.real {ω | ε < ‖∑ j ∈ Finset.Ico n N,
          (A j).indicator (fun ω ↦ G n (j + 1) ω - G n j ω) ω‖}
      ≤ P.real ({ω | ∃ j ∈ Finset.Ico n N, R < ‖G n j ω‖} ∪ {ω | ε / 2 ≤ ‖S₂ ω‖}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq, e1 ω] at hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and,
          not_lt] at hc
        linarith [norm_add_le (S₁ ω) (S₂ ω), m1 ω hc.1, hc.2]
    _ ≤ P.real {ω | ∃ j ∈ Finset.Ico n N, R < ‖G n j ω‖} + P.real {ω | ε / 2 ≤ ‖S₂ ω‖} :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | ∃ j ∈ Finset.Ico n N, R < ‖G n j ω‖} +
          4 / ε ^ 2 * (C₂ * (δ + (n : ℝ)⁻¹)) := by
        refine add_le_add le_rfl (m2.trans ?_)
        gcongr
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have h4 : 0 ≤ C₁ * (δ + (n : ℝ)⁻¹) / ε ^ 2 := by positivity
        have h5 : (C₁ + 4 * C₂) * (δ + (n : ℝ)⁻¹) / ε ^ 2 =
            C₁ * (δ + (n : ℝ)⁻¹) / ε ^ 2 + 4 / ε ^ 2 * (C₂ * (δ + (n : ℝ)⁻¹)) := by ring
        linarith

end Window

end DiffusionScheme

end RWSD
