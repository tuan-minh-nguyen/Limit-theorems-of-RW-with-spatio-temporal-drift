module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Martingale.Convergence

/-! # The Robbins–Siegmund theorem

This is Proposition C.1 of the manuscript. Let `Z n`, `Y n`, `a n` and `b n` be nonnegative adapted
random variables such that `𝔼[Z (n+1) | ℱ n] ≤ (1 + a n) Z n + b n - Y n`. Then, almost surely on
the event `{∑ a n < ∞, ∑ b n < ∞}`, the sequence `Z n` converges to a finite limit and `∑ Y n < ∞`.

We divide `Z n` by the product `(1 + a 0) ⋯ (1 + a (n-1))`, which removes the factor `1 + a n`, and
we stop the process when the sum of the rescaled `b k` exceeds a level `m`. After adding the partial
sums of the rescaled `Y k - b k` we obtain a supermartingale that is bounded from below.

This is first done for integrable variables, `robbins_siegmund`. The general case is
`robbins_siegmund_condLExp`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- A supermartingale that is bounded from below converges almost surely. -/
theorem ae_exists_tendsto_of_supermartingale [IsFiniteMeasure μ] {U : ℕ → Ω → ℝ} {m : ℝ}
    (hU : Supermartingale U ℱ μ) (hm : ∀ n, ∀ᵐ ω ∂μ, -m ≤ U n ω) :
    ∀ᵐ ω ∂μ, ∃ u, Tendsto (fun n ↦ U n ω) atTop (𝓝 u) := by
  have hint : ∀ n, ∫ ω, U n ω ∂μ ≤ ∫ ω, U 0 ω ∂μ := fun n ↦ by
    have h := hU.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simpa using h
  set R : ℝ := ∫ ω, U 0 ω ∂μ + 2 * |m| * μ.real Set.univ with hR
  have hbound : ∀ n, eLpNorm ((-U) n) 1 μ ≤ (R.toNNReal : ℝ≥0∞) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    have h1 : Integrable (fun ω ↦ U n ω + 2 * |m|) μ := (hU.integrable n).add (integrable_const _)
    calc ∫⁻ ω, ‖(-U) n ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (U n ω + 2 * |m|) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hm n] with ω hω
          rw [Pi.neg_apply, Pi.neg_apply, enorm_neg, Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := le_abs_self m
          have h3 := neg_abs_le m
          rw [abs_le]
          constructor <;> linarith [abs_nonneg m]
      _ = ENNReal.ofReal (∫ ω, (U n ω + 2 * |m|) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal h1]
          filter_upwards [hm n] with ω hω
          have h2 := le_abs_self m
          simp only [Pi.zero_apply]
          linarith [abs_nonneg m]
      _ ≤ (R.toNNReal : ℝ≥0∞) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add (hU.integrable n) (integrable_const _), integral_const, smul_eq_mul, hR]
          linarith [hint n]
  filter_upwards [hU.neg.ae_tendsto_limitProcess hbound] with ω hω
  refine ⟨-(ℱ.limitProcess (-U) μ ω), ?_⟩
  have h := hω.neg
  simpa using h

/-- **Proposition C.1** (Robbins and Siegmund) for integrable variables `Z n`. -/
theorem robbins_siegmund [IsFiniteMeasure μ] {Z a b Y : ℕ → Ω → ℝ}
    (hZm : ∀ n, Measurable[ℱ n] (Z n)) (ham : ∀ n, Measurable[ℱ n] (a n))
    (hbm : ∀ n, Measurable[ℱ n] (b n)) (hYm : ∀ n, Measurable[ℱ n] (Y n))
    (hZ : ∀ n ω, 0 ≤ Z n ω) (ha : ∀ n ω, 0 ≤ a n ω) (hb : ∀ n ω, 0 ≤ b n ω)
    (hY : ∀ n ω, 0 ≤ Y n ω) (hint : ∀ n, Integrable (Z n) μ)
    (h : ∀ n, μ[Z (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * Z n ω + b n ω - Y n ω) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ω) → Summable (fun n ↦ b n ω) →
      (∃ z, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z)) ∧ Summable fun n ↦ Y n ω := by
  -- the products and the rescaled variables
  set Q : ℕ → Ω → ℝ := fun n ω ↦ ∏ k ∈ Finset.range n, (1 + a k ω) with hQ
  have hQ1 : ∀ n ω, 1 ≤ Q n ω := fun n ω ↦ by
    induction n with
    | zero => simp [hQ]
    | succ n ih =>
      have h1 : Q (n + 1) ω = Q n ω * (1 + a n ω) := Finset.prod_range_succ _ _
      rw [h1]
      nlinarith [ha n ω]
  have hQ0 : ∀ n ω, 0 < Q n ω := fun n ω ↦ one_pos.trans_le (hQ1 n ω)
  have hQs : ∀ n ω, Q (n + 1) ω = Q n ω * (1 + a n ω) := fun n ω ↦ Finset.prod_range_succ _ _
  have hQm : ∀ n, Measurable[ℱ n] (Q (n + 1)) := fun n ↦ by
    refine Finset.measurable_fun_prod _ fun k hk ↦ measurable_const.add ?_
    exact (ham k).mono (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) le_rfl
  have hQm' : ∀ n, Measurable[ℱ n] (Q n) := fun n ↦ by
    refine Finset.measurable_fun_prod _ fun k hk ↦ measurable_const.add ?_
    exact (ham k).mono (ℱ.mono (Finset.mem_range.1 hk).le) le_rfl
  set Z' : ℕ → Ω → ℝ := fun n ω ↦ (Q n ω)⁻¹ * Z n ω with hZ'
  set b' : ℕ → Ω → ℝ := fun n ω ↦ (Q (n + 1) ω)⁻¹ * b n ω with hb'
  set Y' : ℕ → Ω → ℝ := fun n ω ↦ (Q (n + 1) ω)⁻¹ * Y n ω with hY'
  have hinv : ∀ n ω, (Q n ω)⁻¹ ≤ 1 := fun n ω ↦ inv_le_one_of_one_le₀ (hQ1 n ω)
  have hinv0 : ∀ n ω, 0 ≤ (Q n ω)⁻¹ := fun n ω ↦ (inv_pos.2 (hQ0 n ω)).le
  have hZ'0 : ∀ n ω, 0 ≤ Z' n ω := fun n ω ↦ mul_nonneg (hinv0 _ _) (hZ n ω)
  have hb'0 : ∀ n ω, 0 ≤ b' n ω := fun n ω ↦ mul_nonneg (hinv0 _ _) (hb n ω)
  have hY'0 : ∀ n ω, 0 ≤ Y' n ω := fun n ω ↦ mul_nonneg (hinv0 _ _) (hY n ω)
  have hZ'm : ∀ n, Measurable[ℱ n] (Z' n) := fun n ↦ (hQm' n).inv.mul (hZm n)
  have hb'm : ∀ n, Measurable[ℱ n] (b' n) := fun n ↦ (hQm n).inv.mul (hbm n)
  have hY'm : ∀ n, Measurable[ℱ n] (Y' n) := fun n ↦ (hQm n).inv.mul (hYm n)
  have hZ'i : ∀ n, Integrable (Z' n) μ := fun n ↦
    (hint n).mono ((hZ'm n).mono (ℱ.le n) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hZ'0 n ω), Real.norm_of_nonneg (hZ n ω)]
      exact mul_le_of_le_one_left (hZ n ω) (hinv n ω))
  -- the rescaled inequality
  have h' : ∀ n, μ[Z' (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ Z' n ω + b' n ω - Y' n ω := by
    intro n
    have h1 : μ[Z' (n + 1) | ℱ n] =ᵐ[μ] fun ω ↦ (Q (n + 1) ω)⁻¹ * (μ[Z (n + 1) | ℱ n]) ω :=
      condExp_mul_of_stronglyMeasurable_left (hQm n).inv.stronglyMeasurable (hZ'i (n + 1))
        (hint (n + 1))
    filter_upwards [h1, h n] with ω h2 h3
    rw [h2]
    calc (Q (n + 1) ω)⁻¹ * (μ[Z (n + 1) | ℱ n]) ω
        ≤ (Q (n + 1) ω)⁻¹ * ((1 + a n ω) * Z n ω + b n ω - Y n ω) :=
          mul_le_mul_of_nonneg_left h3 (hinv0 _ _)
      _ = Z' n ω + b' n ω - Y' n ω := by
          have h4 : 1 + a n ω ≠ 0 := by linarith [ha n ω]
          have h5 := (hQ0 n ω).ne'
          simp only [hZ', hb', hY', hQs]
          field_simp
  -- the process stopped at the level `m`
  have key : ∀ m : ℕ, ∀ᵐ ω ∂μ, (∀ n, ∑ k ∈ Finset.range (n + 1), b' k ω ≤ m) →
      ∃ u, Tendsto (fun n ↦ Z' n ω + ∑ k ∈ Finset.range n, (Y' k ω - b' k ω)) atTop (𝓝 u) := by
    intro m
    set E : ℕ → Set Ω := fun n ↦ {ω | ∑ k ∈ Finset.range (n + 1), b' k ω ≤ m} with hE
    have hEm : ∀ n, MeasurableSet[ℱ n] (E n) := fun n ↦ by
      refine measurableSet_le ?_ measurable_const
      refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
      exact (hb'm k).mono (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) le_rfl
    have hEanti : ∀ {k n}, k ≤ n → E n ⊆ E k := fun {k n} hkn ω hω ↦
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (Nat.succ_le_succ hkn)) fun i _ _ ↦ hb'0 i ω).trans hω
    set S : ℕ → Ω → ℝ := fun n ω ↦
      ∑ k ∈ Finset.range n, (E k).indicator (fun ω ↦ Y' k ω - b' k ω) ω with hS
    set U : ℕ → Ω → ℝ := fun n ω ↦
      (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω + S n ω with hU
    -- integrability
    have hbi : ∀ k, Integrable ((E k).indicator (b' k)) μ := fun k ↦ by
      refine Integrable.of_bound (((hb'm k).mono (ℱ.le k) le_rfl).indicator
        (ℱ.le k _ (hEm k))).aestronglyMeasurable (m : ℝ) (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ E k
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hb'0 k ω)]
        exact (Finset.single_le_sum (f := fun k ↦ b' k ω) (fun i _ ↦ hb'0 i ω)
          (Finset.self_mem_range_succ k)).trans hω
      · rw [Set.indicator_of_notMem hω, norm_zero]
        positivity
    have hYi : ∀ k, Integrable ((E k).indicator (Y' k)) μ := fun k ↦ by
      refine Integrable.mono' ((hZ'i k).add (hbi k)) (((hY'm k).mono (ℱ.le k) le_rfl).indicator
        (ℱ.le k _ (hEm k))).aestronglyMeasurable ?_
      have h1 : 0 ≤ᵐ[μ] μ[Z' (k + 1) | ℱ k] := condExp_nonneg (ae_of_all _ (hZ'0 (k + 1)))
      filter_upwards [h' k, h1] with ω h2 h3
      rw [Pi.zero_apply] at h3
      by_cases hω : ω ∈ E k
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hY'0 k ω), Pi.add_apply,
          Set.indicator_of_mem hω]
        linarith
      · rw [Set.indicator_of_notMem hω, norm_zero, Pi.add_apply, Set.indicator_of_notMem hω,
          add_zero]
        exact hZ'0 k ω
    have hterm : ∀ k, Integrable ((E k).indicator fun ω ↦ Y' k ω - b' k ω) μ := fun k ↦ by
      have h1 : ((E k).indicator fun ω ↦ Y' k ω - b' k ω) =
          (E k).indicator (Y' k) - (E k).indicator (b' k) := Set.indicator_sub _ _ _
      rw [h1]
      exact (hYi k).sub (hbi k)
    have hSi : ∀ n, Integrable (S n) μ := fun n ↦ integrable_finsetSum _ fun k _ ↦ hterm k
    have hSm : ∀ n, Measurable[ℱ n] (S (n + 1)) := fun n ↦
      Finset.measurable_fun_sum _ fun k hk ↦
        (((hY'm k).sub (hb'm k)).indicator (hEm k)).mono
          (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) le_rfl
    have hSm' : ∀ n, Measurable[ℱ n] (S n) := fun n ↦
      Finset.measurable_fun_sum _ fun k hk ↦
        (((hY'm k).sub (hb'm k)).indicator (hEm k)).mono
          (ℱ.mono (Finset.mem_range.1 hk).le) le_rfl
    have hsuper : Supermartingale U ℱ μ := by
      refine supermartingale_nat (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_)
      · cases n with
        | zero => exact (((hZ'm 0).indicator MeasurableSet.univ).add (hSm' 0)).stronglyMeasurable
        | succ n =>
          exact (((hZ'm (n + 1)).indicator (ℱ.mono n.le_succ _ (hEm n))).add
            (hSm' (n + 1))).stronglyMeasurable
      · cases n with
        | zero => exact ((hZ'i 0).indicator MeasurableSet.univ).add (hSi 0)
        | succ n => exact ((hZ'i (n + 1)).indicator (ℱ.le n _ (hEm n))).add (hSi (n + 1))
      · have h1 : μ[U (n + 1) | ℱ n] =ᵐ[μ]
            fun ω ↦ (E n).indicator (μ[Z' (n + 1) | ℱ n]) ω + S (n + 1) ω := by
          have h2 := condExp_add (m := ℱ n) ((hZ'i (n + 1)).indicator (ℱ.le n _ (hEm n)))
            (hSi (n + 1))
          have h3 := condExp_indicator (m := ℱ n) (hZ'i (n + 1)) (hEm n)
          have h4 : μ[S (n + 1) | ℱ n] = S (n + 1) :=
            condExp_of_stronglyMeasurable (ℱ.le n) (hSm n).stronglyMeasurable (hSi (n + 1))
          filter_upwards [h2, h3] with ω h5 h6
          have h7 : (μ[U (n + 1) | ℱ n]) ω =
              (μ[(E n).indicator (Z' (n + 1)) + S (n + 1) | ℱ n]) ω :=
            rfl
          rw [h7, h5, Pi.add_apply, h6, h4]
        filter_upwards [h1, h' n] with ω h2 h3
        rw [h2]
        have h4 : S (n + 1) ω = S n ω + (E n).indicator (fun ω ↦ Y' n ω - b' n ω) ω :=
          Finset.sum_range_succ _ _
        have h5 : (E n).indicator (Z' n) ω ≤
            (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω := by
          refine Set.indicator_le_indicator_of_subset ?_ (hZ'0 n) ω
          cases n with
          | zero => exact Set.subset_univ _
          | succ n => exact hEanti n.le_succ
        rw [h4]
        change _ ≤ (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω + S n ω
        by_cases hω : ω ∈ E n
        · rw [Set.indicator_of_mem hω] at h5 ⊢
          rw [Set.indicator_of_mem hω]
          linarith
        · rw [Set.indicator_of_notMem hω] at h5 ⊢
          rw [Set.indicator_of_notMem hω]
          linarith
    -- the lower bound
    have hSlow : ∀ n ω, -(m : ℝ) ≤ S n ω := by
      intro n ω
      have h1 : -(∑ k ∈ Finset.range n, (E k).indicator (b' k) ω) ≤ S n ω := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hω : ω ∈ E k
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          linarith [hY'0 k ω]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, neg_zero]
      have h2 : ∑ k ∈ Finset.range n, (E k).indicator (b' k) ω ≤ m := by
        induction n with
        | zero => simp
        | succ n ih =>
          by_cases hω : ω ∈ E n
          · refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hω
            exact Set.indicator_le_self' (fun ω _ ↦ hb'0 k ω) ω
          · rw [Finset.sum_range_succ, Set.indicator_of_notMem hω, add_zero]
            refine ih ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hk : ω ∈ E k
            · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
              linarith [hY'0 k ω]
            · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, neg_zero]
      linarith
    have hUlow : ∀ n, ∀ᵐ ω ∂μ, -(m : ℝ) ≤ U n ω := fun n ↦ ae_of_all _ fun ω ↦ by
      have h1 : 0 ≤ (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω :=
        Set.indicator_nonneg (fun ω _ ↦ hZ'0 n ω) ω
      change -(m : ℝ) ≤ (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω + S n ω
      linarith [hSlow n ω]
    filter_upwards [ae_exists_tendsto_of_supermartingale hsuper hUlow] with ω hω hall
    obtain ⟨u, hu⟩ := hω
    refine ⟨u, hu.congr fun n ↦ ?_⟩
    have h1 : ∀ k, ω ∈ E k := hall
    have h2 : (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω = Z' n ω := by
      cases n with
      | zero => exact Set.indicator_of_mem (Set.mem_univ ω) _
      | succ n => exact Set.indicator_of_mem (h1 n) _
    change (match n with | 0 => Set.univ | n + 1 => E n).indicator (Z' n) ω + S n ω = _
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (h1 k) _
  -- conclusion
  filter_upwards [ae_all_iff.2 key] with ω hω hsa hsb
  have hb's : Summable fun n ↦ b' n ω := Summable.of_nonneg_of_le (fun n ↦ hb'0 n ω)
    (fun n ↦ mul_le_of_le_one_left (hb n ω) (hinv _ _)) hsb
  obtain ⟨m, hm⟩ := exists_nat_ge (∑' n, b' n ω)
  obtain ⟨u, hu⟩ := hω m fun n ↦ (hb's.sum_le_tsum _ fun i _ ↦ hb'0 i ω).trans hm
  have h1 : Tendsto (fun n ↦ Z' n ω + ∑ k ∈ Finset.range n, Y' k ω) atTop
      (𝓝 (u + ∑' n, b' n ω)) := by
    refine (hu.add hb's.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    rw [Finset.sum_sub_distrib]
    ring
  have hY's : Summable fun n ↦ Y' n ω := by
    obtain ⟨C, hC⟩ := h1.bddAbove_range
    refine summable_of_sum_range_le (c := C) (fun n ↦ hY'0 n ω) fun n ↦ ?_
    have h2 : Z' n ω + ∑ k ∈ Finset.range n, Y' k ω ≤ C := hC ⟨n, rfl⟩
    linarith [hZ'0 n ω]
  have hZ'lim : Tendsto (fun n ↦ Z' n ω) atTop (𝓝 (u + ∑' n, b' n ω - ∑' n, Y' n ω)) := by
    refine (h1.sub hY's.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    ring
  -- the products converge
  have hQle : ∀ n, Q n ω ≤ Real.exp (∑' k, a k ω) := fun n ↦ by
    calc Q n ω ≤ ∏ k ∈ Finset.range n, Real.exp (a k ω) := by
          refine Finset.prod_le_prod (fun k _ ↦ by linarith [ha k ω]) fun k _ ↦ ?_
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ k ∈ Finset.range n, a k ω) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' k, a k ω) :=
          Real.exp_le_exp.2 (hsa.sum_le_tsum _ fun i _ ↦ ha i ω)
  have hQmono : Monotone fun n ↦ Q n ω := monotone_nat_of_le_succ fun n ↦ by
    rw [hQs]
    exact le_mul_of_one_le_right (hQ0 n ω).le (by linarith [ha n ω])
  have hQlim : Tendsto (fun n ↦ Q n ω) atTop (𝓝 (⨆ n, Q n ω)) :=
    tendsto_atTop_ciSup hQmono ⟨_, Set.forall_mem_range.2 hQle⟩
  refine ⟨⟨_, (hQlim.mul hZ'lim).congr fun n ↦ ?_⟩, ?_⟩
  · simp only [hZ']
    rw [mul_inv_cancel_left₀ (hQ0 n ω).ne']
  · refine Summable.of_nonneg_of_le (fun n ↦ hY n ω) (fun n ↦ ?_)
      (hY's.mul_left (Real.exp (∑' k, a k ω)))
    calc Y n ω = Q (n + 1) ω * Y' n ω := by
          simp only [hY']
          rw [mul_inv_cancel_left₀ (hQ0 _ ω).ne']
      _ ≤ Real.exp (∑' k, a k ω) * Y' n ω :=
          mul_le_mul_of_nonneg_right (hQle _) (hY'0 n ω)

/-- `𝔼[f 1_B | m] = 𝔼[f | m] 1_B` for `B ∈ m` and `f ≥ 0`, where the conditional expectations have
values in `[0, ∞]`. -/
theorem condLExp_indicator [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (f : Ω → ℝ≥0∞) {B : Set Ω} (hB : MeasurableSet[m] B) :
    μ⁻[B.indicator f | m] =ᵐ[μ] B.indicator (μ⁻[f | m]) := by
  symm
  refine ae_eq_condLExp hm μ _ ((measurable_condLExp m μ f).indicator hB) fun s hs ↦ ?_
  rw [setLIntegral_indicator (hm _ hB), setLIntegral_indicator (hm _ hB),
    setLIntegral_condLExp hm μ f (hB.inter hs)]

/-- **Proposition C.1** (Robbins and Siegmund), without the assumption that the variables `Z n` are
integrable. The conditional expectation is that of a random variable with values in `[0, ∞]`, and
the inequality `𝔼[Z (n+1) | ℱ n] ≤ (1 + a n) Z n + b n - Y n` is written without a difference. We
apply the theorem for integrable variables to the products of all variables with the indicators of
the events `B n = {Z 0 ≤ K, and a k ≤ K, b k ≤ K for all k < n}`. -/
theorem robbins_siegmund_condLExp [IsFiniteMeasure μ] {Z a b Y : ℕ → Ω → ℝ}
    (hZm : ∀ n, Measurable[ℱ n] (Z n)) (ham : ∀ n, Measurable[ℱ n] (a n))
    (hbm : ∀ n, Measurable[ℱ n] (b n)) (hYm : ∀ n, Measurable[ℱ n] (Y n))
    (hZ : ∀ n ω, 0 ≤ Z n ω) (ha : ∀ n ω, 0 ≤ a n ω) (hb : ∀ n ω, 0 ≤ b n ω)
    (hY : ∀ n ω, 0 ≤ Y n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, (μ⁻[fun ω ↦ ENNReal.ofReal (Z (n + 1) ω) | ℱ n]) ω + ENNReal.ofReal (Y n ω) ≤
      ENNReal.ofReal ((1 + a n ω) * Z n ω + b n ω)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ a n ω) → Summable (fun n ↦ b n ω) →
      (∃ z, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z)) ∧ Summable fun n ↦ Y n ω := by
  -- the events `B n`
  set B : ℕ → ℕ → Set Ω := fun K n ↦
    {ω | Z 0 ω ≤ K} ∩ ⋂ k ∈ Finset.range n, ({ω | a k ω ≤ K} ∩ {ω | b k ω ≤ K}) with hB
  have hBmem : ∀ K n ω, ω ∈ B K n ↔ Z 0 ω ≤ K ∧ ∀ k < n, a k ω ≤ K ∧ b k ω ≤ K := fun K n ω ↦ by
    simp [hB]
  have hBm : ∀ K n l, n ≤ l + 1 → MeasurableSet[ℱ l] (B K n) := by
    intro K n l hl
    have h1 : ∀ (f : ℕ → Ω → ℝ), (∀ k, Measurable[ℱ k] (f k)) → ∀ k ≤ l,
        MeasurableSet[ℱ l] {ω | f k ω ≤ K} := fun f hf k hk ↦
      ℱ.mono hk _ (hf k measurableSet_Iic)
    refine MeasurableSet.inter (h1 Z hZm 0 (Nat.zero_le _)) ?_
    refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
    have hk1 : k ≤ l := by have := Finset.mem_range.1 hk; omega
    exact (h1 a ham k hk1).inter (h1 b hbm k hk1)
  have hBs : ∀ K n, B K (n + 1) ⊆ B K n := fun K n ω hω ↦ by
    rw [hBmem] at hω ⊢
    exact ⟨hω.1, fun k hk ↦ hω.2 k (by omega)⟩
  -- the theorem on the event that all `B n` occur
  have key : ∀ K : ℕ, ∀ᵐ ω ∂μ, (∀ n, ω ∈ B K n) → Summable (fun n ↦ a n ω) →
      Summable (fun n ↦ b n ω) →
        (∃ z, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z)) ∧ Summable fun n ↦ Y n ω := by
    intro K
    set Z' : ℕ → Ω → ℝ := fun n ↦ (B K n).indicator (Z n) with hZ'
    set a' : ℕ → Ω → ℝ := fun n ↦ (B K (n + 1)).indicator (a n) with ha'
    set b' : ℕ → Ω → ℝ := fun n ↦ (B K (n + 1)).indicator (b n) with hb'
    set Y' : ℕ → Ω → ℝ := fun n ↦ (B K (n + 1)).indicator (Y n) with hY'
    have hind : ∀ {f : Ω → ℝ} {l n : ℕ}, Measurable[ℱ l] f → n ≤ l + 1 →
        Measurable[ℱ l] ((B K n).indicator f) := fun {f l n} hf hl ↦
      @Measurable.indicator _ _ _ _ (ℱ l) _ _ hf (hBm K n l hl)
    have hZ'm : ∀ n, Measurable[ℱ n] (Z' n) := fun n ↦ hind (hZm n) (by omega)
    have hZ'0 : ∀ n ω, 0 ≤ Z' n ω := fun n ω ↦ Set.indicator_nonneg (fun ω _ ↦ hZ n ω) ω
    -- the conditional expectations of the truncated variables
    have hcond : ∀ n, ∀ᵐ ω ∂μ, (μ⁻[fun ω ↦ ENNReal.ofReal (Z' (n + 1) ω) | ℱ n]) ω +
        ENNReal.ofReal (Y' n ω) ≤ ENNReal.ofReal ((1 + a' n ω) * Z' n ω + b' n ω) := by
      intro n
      have h1 : (fun ω ↦ ENNReal.ofReal (Z' (n + 1) ω)) =
          (B K (n + 1)).indicator fun ω ↦ ENNReal.ofReal (Z (n + 1) ω) := by
        funext ω
        by_cases hω : ω ∈ B K (n + 1) <;> simp [hZ', hω]
      rw [h1]
      filter_upwards [h n, condLExp_indicator (ℱ.le n) (fun ω ↦ ENNReal.ofReal (Z (n + 1) ω))
        (hBm K (n + 1) n le_rfl)] with ω h2 h3
      rw [h3]
      by_cases hω : ω ∈ B K (n + 1)
      · simpa [hZ', ha', hb', hY', hω, hBs K n hω] using h2
      · simp [hY', hω]
    -- the truncated variables are integrable
    have hint : ∀ n, Integrable (Z' n) μ := by
      have h0 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Z' n ω) ∂μ ≠ ∞ := by
        intro n
        induction n with
        | zero =>
          refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal K ∂μ) (by
            rw [lintegral_const]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
          by_cases hω : ω ∈ B K 0
          · simpa [hZ', hω] using ((hBmem K 0 ω).1 hω).1
          · simp [hZ', hω]
        | succ n ih =>
          rw [← lintegral_condLExp (ℱ.le n)]
          refine ne_top_of_le_ne_top (b := ∫⁻ ω, (ENNReal.ofReal (1 + K) * ENNReal.ofReal (Z' n ω) +
            ENNReal.ofReal K) ∂μ) ?_ (lintegral_mono_ae ?_)
          · rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
              ENNReal.ofReal_ne_top, lintegral_const]
            exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih,
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
          · filter_upwards [hcond n] with ω hω
            refine (le_self_add.trans hω).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
              (mul_nonneg (by positivity) (hZ'0 n ω)) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : a' n ω ≤ K ∧ b' n ω ≤ K := by
              by_cases hω : ω ∈ B K (n + 1)
              · simpa [ha', hb', hω] using ((hBmem K (n + 1) ω).1 hω).2 n n.lt_succ_self
              · simp [ha', hb', hω]
            have h5 := hZ'0 n ω
            nlinarith [mul_le_mul_of_nonneg_right h4.1 h5, h4.2]
      intro n
      have h1 : Measurable (Z' n) := (hZ'm n).mono (ℱ.le n) le_rfl
      exact (lintegral_ofReal_ne_top_iff_integrable h1.aestronglyMeasurable
        (ae_of_all _ (hZ'0 n))).1 (h0 n)
    have h1 := robbins_siegmund (ℱ := ℱ) hZ'm (fun n ↦ hind (ham n) le_rfl)
      (fun n ↦ hind (hbm n) le_rfl) (fun n ↦ hind (hYm n) le_rfl) hZ'0
      (fun n ω ↦ Set.indicator_nonneg (fun ω _ ↦ ha n ω) ω)
      (fun n ω ↦ Set.indicator_nonneg (fun ω _ ↦ hb n ω) ω)
      (fun n ω ↦ Set.indicator_nonneg (fun ω _ ↦ hY n ω) ω) hint fun n ↦ by
        filter_upwards [hcond n, condLExp_ofReal (ℱ n) (hint (n + 1)) (ae_of_all _ (hZ'0 (n + 1))),
          condExp_nonneg (m := ℱ n) (ae_of_all μ (hZ'0 (n + 1)))] with ω h2 h3 h4
        have h5 : 0 ≤ Y' n ω := Set.indicator_nonneg (fun ω _ ↦ hY n ω) ω
        have h6 : 0 ≤ a' n ω := Set.indicator_nonneg (fun ω _ ↦ ha n ω) ω
        have h7 : 0 ≤ b' n ω := Set.indicator_nonneg (fun ω _ ↦ hb n ω) ω
        rw [h3, ← ENNReal.ofReal_add h4 h5, ENNReal.ofReal_le_ofReal_iff
          (add_nonneg (mul_nonneg (by linarith) (hZ'0 n ω)) h7)] at h2
        linarith
    filter_upwards [h1] with ω h2 h3
    simpa only [hZ', ha', hb', hY', Set.indicator_of_mem (h3 _)] using h2
  -- convergent series have bounded terms
  filter_upwards [ae_all_iff.2 key] with ω hω h1 h2
  obtain ⟨M₁, hM₁⟩ := h1.tendsto_atTop_zero.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := h2.tendsto_atTop_zero.bddAbove_range
  obtain ⟨K, hK⟩ := exists_nat_ge (max (Z 0 ω) (max M₁ M₂))
  refine hω K (fun n ↦ (hBmem K n ω).2 ⟨(le_max_left _ _).trans hK, fun k _ ↦ ⟨?_, ?_⟩⟩) h1 h2
  · exact (hM₁ ⟨k, rfl⟩).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hK)
  · exact (hM₂ ⟨k, rfl⟩).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hK)

end RWSD
