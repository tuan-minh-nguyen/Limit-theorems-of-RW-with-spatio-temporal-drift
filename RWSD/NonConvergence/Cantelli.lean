module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Convergence

/-! # Cantelli's inequality for martingales

Let `N_M = ∑_{m ≤ k < M} Y_k` be a martingale with square integrable increments, where `Y_k` is
measurable with respect to `ℱ_{k+1}`. The increments are orthogonal on every event `H ∈ ℱ_m`. If
`∑_{m ≤ k < M} 𝔼[Y_k² ; H] ≤ S μ(H)` for all `M`, then Cantelli's inequality shows that, on `H`, the
martingale is eventually below the level `-l` with probability at most `S / (S + l²) μ(H)`.

We also show that an event `A` in the limiting `σ`-algebra has probability zero, if there is a
constant `κ < 1` such that `μ(D ∩ A) ≤ κ μ(D)` for all `D ∈ ℱ_n` and all large `n`. This follows
from Lévy's upward theorem. -/

public section

open Filter MeasureTheory

namespace RWSD.NonConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-! ### Orthogonality of the increments -/

section Increments

variable {Y : ℕ → Ω → ℝ} {m M : ℕ} {H : Set Ω}

private theorem stronglyMeasurable_sum_Ico
    (hY : ∀ k ≥ m, StronglyMeasurable[ℱ (k + 1)] (Y k)) :
    StronglyMeasurable[ℱ M] fun ω ↦ ∑ k ∈ Finset.Ico m M, Y k ω := by
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  exact (hY k hk.1).mono (ℱ.mono hk.2)

private theorem memLp_sum_Ico (hY2 : ∀ k ≥ m, MemLp (Y k) 2 μ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.Ico m M, Y k ω) 2 μ :=
  memLp_finsetSum _ fun k hk ↦ hY2 k (Finset.mem_Ico.1 hk).1

variable [IsFiniteMeasure μ]

/-- The martingale `∑_{m ≤ k < M} Y_k` has mean zero on every event of `ℱ_m`. -/
theorem setIntegral_sum_Ico_eq_zero (hY2 : ∀ k ≥ m, MemLp (Y k) 2 μ)
    (hY0 : ∀ k ≥ m, μ[Y k | ℱ k] =ᵐ[μ] 0) (hH : MeasurableSet[ℱ m] H) :
    ∫ ω in H, ∑ k ∈ Finset.Ico m M, Y k ω ∂μ = 0 := by
  rw [integral_finsetSum _ fun k hk ↦
    ((hY2 k (Finset.mem_Ico.1 hk).1).integrable one_le_two).integrableOn]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk := (Finset.mem_Ico.1 hk).1
  rw [← setIntegral_condExp (ℱ.le k) ((hY2 k hk).integrable one_le_two) (ℱ.mono hk _ hH)]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hY0 k hk] with ω hω _ using hω

/-- The increments of a square integrable martingale are orthogonal: on an event of `ℱ_m` the second
moment of `∑_{m ≤ k < M} Y_k` is the sum of the second moments of the increments. -/
theorem setIntegral_sum_Ico_sq (hY : ∀ k ≥ m, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hY2 : ∀ k ≥ m, MemLp (Y k) 2 μ) (hY0 : ∀ k ≥ m, μ[Y k | ℱ k] =ᵐ[μ] 0)
    (hH : MeasurableSet[ℱ m] H) (hM : m ≤ M) :
    ∫ ω in H, (∑ k ∈ Finset.Ico m M, Y k ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico m M, ∫ ω in H, Y k ω ^ 2 ∂μ := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    set N : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico m M, Y k ω
    have hN2 : MemLp N 2 μ := memLp_sum_Ico hY2
    have hNY : Integrable (N * Y M) μ := hN2.integrable_mul (hY2 M hM)
    have hcross : ∫ ω in H, N ω * Y M ω ∂μ = 0 := by
      change ∫ ω in H, (N * Y M) ω ∂μ = 0
      rw [← setIntegral_condExp (ℱ.le M) hNY (ℱ.mono hM _ hH)]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_sum_Ico hY) hNY
        ((hY2 M hM).integrable one_le_two), hY0 M hM] with ω h1 h2 _
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hexp : ∀ ω, (∑ k ∈ Finset.Ico m (M + 1), Y k ω) ^ 2 =
        N ω ^ 2 + 2 * (N ω * Y M ω) + Y M ω ^ 2 := fun ω ↦ by
      rw [Finset.sum_Ico_succ_top hM]
      ring
    have i1 : Integrable (fun ω ↦ N ω ^ 2) (μ.restrict H) := hN2.integrable_sq.integrableOn
    have i2 : Integrable (fun ω ↦ 2 * (N ω * Y M ω)) (μ.restrict H) :=
      (hNY.const_mul 2).integrableOn
    have i3 : Integrable (fun ω ↦ Y M ω ^ 2) (μ.restrict H) :=
      (hY2 M hM).integrable_sq.integrableOn
    have i4 : Integrable (fun ω ↦ N ω ^ 2 + 2 * (N ω * Y M ω)) (μ.restrict H) := i1.add i2
    rw [Finset.sum_Ico_succ_top hM, ← ih]
    simp_rw [hexp]
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, hcross]
    ring

end Increments

/-! ### Cantelli's inequality -/

/-- **Cantelli's inequality** on an event `H`: if `N` has mean zero on `H` and `𝔼[N² ; H] ≤ S μ(H)`,
then `μ(H ∩ {N ≤ -l}) ≤ S / (S + l²) μ(H)`. -/
theorem measureReal_inter_le_of_setIntegral_sq_le [IsFiniteMeasure μ] {N : Ω → ℝ} {H : Set Ω}
    {S l : ℝ} (hN : MemLp N 2 μ) (hH : MeasurableSet H) (h0 : ∫ ω in H, N ω ∂μ = 0)
    (hS : ∫ ω in H, N ω ^ 2 ∂μ ≤ S * μ.real H) (hS0 : 0 ≤ S) (hl : 0 < l) :
    μ.real (H ∩ {ω | N ω ≤ -l}) ≤ S / (S + l ^ 2) * μ.real H := by
  have i1 : Integrable N (μ.restrict H) := (hN.integrable one_le_two).integrableOn
  have i2 : Integrable (fun ω ↦ N ω ^ 2) (μ.restrict H) := hN.integrable_sq.integrableOn
  have hexp : ∀ ω, (S - l * N ω) ^ 2 = S ^ 2 - 2 * S * l * N ω + l ^ 2 * N ω ^ 2 := fun ω ↦ by ring
  have i3 : Integrable (fun ω ↦ S ^ 2 - 2 * S * l * N ω) (μ.restrict H) :=
    (integrable_const _).sub (i1.const_mul _)
  have hint : Integrable (fun ω ↦ (S - l * N ω) ^ 2) (μ.restrict H) := by
    simp_rw [hexp]
    exact i3.add (i2.const_mul _)
  have hval : ∫ ω in H, (S - l * N ω) ^ 2 ∂μ ≤ S * (S + l ^ 2) * μ.real H := by
    simp_rw [hexp]
    rw [integral_add i3 (i2.const_mul _), integral_sub (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, h0, setIntegral_const, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg l)]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sq_nonneg (S - l * N ω)) hint ((S + l ^ 2) ^ 2)
  rw [measureReal_restrict_apply' hH] at hmarkov
  have hsub : H ∩ {ω | N ω ≤ -l} ⊆ {ω | (S + l ^ 2) ^ 2 ≤ (S - l * N ω) ^ 2} ∩ H := by
    rintro ω ⟨hω, hNω⟩
    refine ⟨?_, hω⟩
    rw [Set.mem_ofPred_eq] at hNω ⊢
    have : l ^ 2 ≤ -(l * N ω) := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hpos : 0 < S + l ^ 2 := by positivity
  have h1 : (S + l ^ 2) ^ 2 * μ.real (H ∩ {ω | N ω ≤ -l}) ≤ S * (S + l ^ 2) * μ.real H :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      (hmarkov.trans hval)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

/-- The random variable `Y` is a square integrable martingale increment from the time `k` to the
time `k + 1`, and `𝔼[Y² ; H] ≤ s μ(H)` for every event `H ∈ ℱ_k`. -/
structure IsIncrement (μ : Measure Ω) (ℱ : Filtration ℕ m0) (k : ℕ) (s : ℝ) (Y : Ω → ℝ) :
    Prop where
  stronglyMeasurable : StronglyMeasurable[ℱ (k + 1)] Y
  memLp : MemLp Y 2 μ
  condExp_eq_zero : μ[Y | ℱ k] =ᵐ[μ] 0
  setIntegral_sq_le : ∀ H, MeasurableSet[ℱ k] H → ∫ ω in H, Y ω ^ 2 ∂μ ≤ s * μ.real H

/-- **Cantelli's inequality for martingales.** Let `Y_k`, for `k ≥ m`, be martingale increments with
`𝔼[Y_k² ; H] ≤ s_k μ(H)` for `H ∈ ℱ_k`, where the partial sums of `(s_k)` are at most `S`. Let
`H ∈ ℱ_m`. If almost surely on `A` the event `H` occurs and the martingale `∑_{m ≤ k < M} Y_k` is at
most `-l` for all large `M`, then `μ(A) ≤ S / (S + l²) μ(H)`. -/
theorem measureReal_le_of_eventually_sum_le [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} {s : ℕ → ℝ} {m : ℕ}
    {H A : Set Ω} {S l : ℝ} (hY : ∀ k ≥ m, IsIncrement μ ℱ k (s k) (Y k))
    (hH : MeasurableSet[ℱ m] H) (hS : ∀ M, ∑ k ∈ Finset.Ico m M, s k ≤ S) (hl : 0 < l)
    (hA : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ H ∧ ∀ᶠ M in atTop, ∑ k ∈ Finset.Ico m M, Y k ω ≤ -l) :
    μ.real A ≤ S / (S + l ^ 2) * μ.real H := by
  have hY1 : ∀ k ≥ m, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k hk ↦ (hY k hk).stronglyMeasurable
  have hY2 : ∀ k ≥ m, MemLp (Y k) 2 μ := fun k hk ↦ (hY k hk).memLp
  have hY0 : ∀ k ≥ m, μ[Y k | ℱ k] =ᵐ[μ] 0 := fun k hk ↦ (hY k hk).condExp_eq_zero
  have hS0 : 0 ≤ S := by simpa using hS m
  have hstep : ∀ M ≥ m, μ.real (H ∩ {ω | ∑ k ∈ Finset.Ico m M, Y k ω ≤ -l}) ≤
      S / (S + l ^ 2) * μ.real H := fun M hM ↦ by
    refine measureReal_inter_le_of_setIntegral_sq_le (memLp_sum_Ico hY2) (ℱ.le m _ hH)
      (setIntegral_sum_Ico_eq_zero hY2 hY0 hH) ?_ hS0 hl
    rw [setIntegral_sum_Ico_sq hY1 hY2 hY0 hH hM]
    calc ∑ k ∈ Finset.Ico m M, ∫ ω in H, Y k ω ^ 2 ∂μ
        ≤ ∑ k ∈ Finset.Ico m M, s k * μ.real H :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk := (Finset.mem_Ico.1 hk).1
            exact (hY k hk).setIntegral_sq_le H (ℱ.mono hk _ hH)
      _ ≤ S * μ.real H := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hS M) measureReal_nonneg
  let B : ℕ → Set Ω := fun j ↦ {ω | ω ∈ H ∧ ∀ M ≥ j, ∑ k ∈ Finset.Ico m M, Y k ω ≤ -l}
  have hB : Monotone B := fun i j hij ω hω ↦ ⟨hω.1, fun M hM ↦ hω.2 M (hij.trans hM)⟩
  have hAB : A ≤ᵐ[μ] ⋃ j, B j := by
    filter_upwards [hA] with ω hω hωA
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hω hωA).2
    exact Set.mem_iUnion.2 ⟨j, (hω hωA).1, hj⟩
  have h0 : 0 ≤ S / (S + l ^ 2) * μ.real H := by positivity
  refine ENNReal.toReal_le_of_le_ofReal h0 ((measure_mono_ae hAB).trans ?_)
  rw [hB.measure_iUnion]
  refine iSup_le fun j ↦ ?_
  have hsub : B j ⊆ H ∩ {ω | ∑ k ∈ Finset.Ico m (max j m), Y k ω ≤ -l} :=
    fun ω hω ↦ ⟨hω.1, hω.2 _ (le_max_left _ _)⟩
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hstep _ (le_max_right _ _))

/-! ### An application of Lévy's upward theorem -/

/-- Let `A` be an event of the limiting `σ`-algebra, and let `κ < 1`. If `μ(D ∩ A) ≤ κ μ(D)` for all
`D ∈ ℱ_n` and all `n ≥ n₀`, then `μ(A) = 0`. -/
theorem measure_eq_zero_of_forall_inter_le [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet[⨆ n, ℱ n] A) {κ : ℝ} (hκ : κ < 1) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, ∀ D, MeasurableSet[ℱ n] D → μ.real (D ∩ A) ≤ κ * μ.real D) : μ A = 0 := by
  have hA0 : MeasurableSet A := (iSup_le fun n ↦ ℱ.le n) _ hA
  have hg : Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hA0
  have hgm : StronglyMeasurable[⨆ n, ℱ n] (A.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  have hle : ∀ n ≥ n₀, μ[A.indicator fun _ ↦ (1 : ℝ) | ℱ n] ≤ᵐ[μ] fun _ ↦ κ := fun n hn ↦ by
    refine ae_le_of_ae_le_trim (hm := ℱ.le n) (ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim (ℱ.le n) stronglyMeasurable_condExp) (integrable_const κ)
      fun D hD _ ↦ ?_)
    rw [← setIntegral_trim (ℱ.le n) stronglyMeasurable_condExp hD,
      ← setIntegral_trim (ℱ.le n) stronglyMeasurable_const hD, setIntegral_condExp (ℱ.le n) hg hD,
      setIntegral_indicator hA0, setIntegral_const, setIntegral_const]
    simpa [mul_comm] using h n hn D hD
  have hle' : ∀ᵐ ω ∂μ, ∀ n ≥ n₀, (μ[A.indicator fun _ ↦ (1 : ℝ) | ℱ n]) ω ≤ κ :=
    ae_all_iff.2 fun n ↦ by
      by_cases hn : n₀ ≤ n
      · filter_upwards [hle n hn] with ω hω _ using hω
      · exact Eventually.of_forall fun ω hn' ↦ absurd hn' hn
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hle', hg.tendsto_ae_condExp hgm] with ω h1 h2 hω
  have h3 := le_of_tendsto h2 (eventually_atTop.2 ⟨n₀, h1⟩)
  rw [Set.indicator_of_mem hω] at h3
  linarith

end RWSD.NonConvergence
