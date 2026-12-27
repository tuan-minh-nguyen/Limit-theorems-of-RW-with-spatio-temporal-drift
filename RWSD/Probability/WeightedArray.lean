module

public import RWSD.MulVec
public import RWSD.Noise
public import RWSD.Probability.MultivariateCLT

/-! # Weighted sums of martingale differences

This file contains Lemma 3.2 of the manuscript: a central limit theorem for the sums
`∑ k, B n k U k`, where `(U k)` is a sequence of martingale differences in `ℝ^d` with bounded
moments of an order `p > 2` whose conditional covariance matrices converge to `Sig` in `L¹`, and
`B n k` are deterministic matrices. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### The noise -/

/-- A sequence of martingale differences `U 1, U 2, …` in `ℝ^d` for the filtration `ℱ`, bounded in
`L^p` for some `p > 2`, such that `𝔼[U_{k+1} U_{k+1}ᵀ | ℱ_k] → Sig` in `L¹`. -/
structure IsNoise (μ : Measure Ω) (ℱ : Filtration ℕ m0) (U : ℕ → Ω → Vec d)
    (Sig : Matrix (Fin d) (Fin d) ℝ) : Prop where
  measurable : ∀ k, Measurable[ℱ k] (U k)
  condExp_eq_zero : ∀ k, μ[U (k + 1) | ℱ k] =ᵐ[μ] 0
  exists_moment : ∃ p : ℝ, 2 < p ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ k, Integrable (fun ω ↦ ‖U k ω‖ ^ p) μ ∧
    ∫ ω, ‖U k ω‖ ^ p ∂μ ≤ K
  tendsto_cov : ∀ i j, Tendsto (fun k ↦ ∫ ω,
    |(μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω - Sig i j| ∂μ) atTop (𝓝 0)

namespace IsNoise

variable {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d} {Sig : Matrix (Fin d) (Fin d) ℝ}

theorem measurable' (h : IsNoise μ ℱ U Sig) (k : ℕ) : Measurable (U k) :=
  (h.measurable k).mono (ℱ.le k) le_rfl

theorem memLp_two [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig) (k : ℕ) :
    MemLp (U k) 2 μ := by
  obtain ⟨p, hp, K, -, hK⟩ := h.exists_moment
  have hp0 : 0 < p := by linarith
  have h1 : MemLp (U k) (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff (h.measurable' k).aestronglyMeasurable (by simpa using hp0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    exact (hK k).1
  refine h1.mono_exponent ?_
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal hp.le

theorem exists_integral_sq_le [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k, ∫ ω, ‖U k ω‖ ^ 2 ∂μ ≤ K := by
  obtain ⟨p, hp, K, hK0, hK⟩ := h.exists_moment
  refine ⟨1 + K, by positivity, fun k ↦ ?_⟩
  calc ∫ ω, ‖U k ω‖ ^ 2 ∂μ ≤ ∫ ω, (1 + ‖U k ω‖ ^ p) ∂μ := by
        refine integral_mono ((h.memLp_two k).integrable_norm_pow two_ne_zero)
          ((integrable_const 1).add (hK k).1) fun ω ↦ ?_
        rcases le_total ‖U k ω‖ 1 with h1 | h1
        · have : ‖U k ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
          have h2 : 0 ≤ ‖U k ω‖ ^ p := by positivity
          simp only
          linarith
        · have : ‖U k ω‖ ^ (2 : ℝ) ≤ ‖U k ω‖ ^ p :=
            Real.rpow_le_rpow_of_exponent_le h1 hp.le
          rw [Real.rpow_two] at this
          simp only
          linarith
    _ = 1 + ∫ ω, ‖U k ω‖ ^ p ∂μ := by
        rw [integral_add (integrable_const 1) (hK k).1]
        simp
    _ ≤ 1 + K := by linarith [(hK k).2]

end IsNoise

/-! ### A Toeplitz lemma -/

/-- If the nonnegative weights `w n i` are uniformly small and have bounded sums, then the weighted
sums of a null sequence tend to zero. -/
theorem tendsto_sum_mul_of_null {r : ℕ → ℕ} {w : ℕ → ℕ → ℝ} {b e : ℕ → ℝ} {C : ℝ}
    (hw : ∀ n i, i < r n → 0 ≤ w n i) (hb : Tendsto b atTop (𝓝 0))
    (hwb : ∀ n i, i < r n → w n i ≤ b n) (hC : ∀ n, ∑ i ∈ Finset.range (r n), w n i ≤ C)
    (he0 : ∀ i, 0 ≤ e i) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range (r n), w n i * e i) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C ∨ ∀ n, r n = 0 := by
    by_cases h : ∀ n, r n = 0
    · exact Or.inr h
    · push Not at h
      obtain ⟨n, -⟩ := h
      exact Or.inl ((Finset.sum_nonneg fun i hi ↦ hw n i (Finset.mem_range.1 hi)).trans (hC n))
  rcases hC0 with hC0 | hr
  swap
  · simp [hr]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 he (ε / (2 * (C + 1))) (by positivity)
  set E := ∑ i ∈ Finset.range M, e i with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ he0 i
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb (ε / (2 * (E + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 : 0 ≤ ∑ i ∈ Finset.range (r n), w n i * e i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw n i (Finset.mem_range.1 hi)) (he0 i)
  have hbn : |b n| < ε / (2 * (E + 1)) := by simpa [Real.dist_eq] using hN n hn
  have h1 : ∀ i ∈ Finset.range (r n), w n i * e i ≤
      (if i < M then |b n| * e i else 0) + w n i * (ε / (2 * (C + 1))) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hwi := hw n i hi'
    split_ifs with hiM
    · have := mul_le_mul_of_nonneg_right ((hwb n i hi').trans (le_abs_self (b n))) (he0 i)
      have h2 : 0 ≤ w n i * (ε / (2 * (C + 1))) := by positivity
      linarith
    · have h2 := hM i (not_lt.1 hiM)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 i)] at h2
      have := mul_le_mul_of_nonneg_left h2.le hwi
      linarith
  have h2 : ∑ i ∈ Finset.range (r n), (if i < M then |b n| * e i else 0) ≤ |b n| * E := by
    rw [← Finset.sum_filter, hE, Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
      fun i _ _ ↦ mul_nonneg (abs_nonneg _) (he0 i)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
  have h3 : |b n| * E ≤ ε / 2 * (E / (E + 1)) := by
    have := mul_le_mul_of_nonneg_right hbn.le hE0
    refine this.trans (le_of_eq ?_)
    field_simp
  have h4 : E / (E + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h5 : C / (C + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  calc ∑ i ∈ Finset.range (r n), w n i * e i
      ≤ ∑ i ∈ Finset.range (r n), ((if i < M then |b n| * e i else 0)
          + w n i * (ε / (2 * (C + 1)))) := Finset.sum_le_sum h1
    _ = ∑ i ∈ Finset.range (r n), (if i < M then |b n| * e i else 0)
          + (∑ i ∈ Finset.range (r n), w n i) * (ε / (2 * (C + 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ε / 2 * (E / (E + 1)) + C * (ε / (2 * (C + 1))) :=
        add_le_add (h2.trans h3) (mul_le_mul_of_nonneg_right (hC n) (by positivity))
    _ = ε / 2 * (E / (E + 1)) + ε / 2 * (C / (C + 1)) := by
        congr 1
        field_simp
    _ < ε / 2 * 1 + ε / 2 * 1 := by
        have : 0 < ε / 2 := half_pos hε
        nlinarith
    _ = ε := by ring

/-! ### The central limit theorem for finite rows -/

/-- Sums over `1 ≤ k ≤ n` as sums over `i < n`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1, zero_add]
  rfl

namespace IsNoise

variable {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d} {Sig : Matrix (Fin d) (Fin d) ℝ}

theorem integrable_mul [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig) (k : ℕ) (i j : Fin d) :
    Integrable (fun ω ↦ U k ω i * U k ω j) μ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (h.memLp_two k)).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (h.memLp_two k))

/-- The distance in `L¹` between the conditional covariance matrix and `Sig`, summed over the
entries. -/
theorem tendsto_sum_cov (h : IsNoise μ ℱ U Sig) : Tendsto (fun k ↦ ∑ q : Fin d × Fin d, ∫ ω,
    |(μ[fun ω ↦ U (k + 1) ω q.1 * U (k + 1) ω q.2 | ℱ k]) ω - Sig q.1 q.2| ∂μ) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin d × Fin d))
    fun q _ ↦ h.tendsto_cov q.1 q.2
  simpa using h1

omit [DecidableEq κ] in
/-- The conditional Lindeberg condition for the array `B n k U k`, equation (64) of the manuscript.
It is stated for the entries of the matrices. -/
theorem tendstoInMeasure_lindeberg [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {r : ℕ → ℕ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ n, ∀ k ∈ Finset.Icc 1 (r n), ‖B n k‖ ≤ b n) {C : ℝ}
    (hC : ∀ n, ∑ k ∈ Finset.Icc 1 (r n), ‖B n k‖ ^ 2 ≤ C) {ε : ℝ} (hε : 0 < ε) (a c : κ) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range (r n),
      (μ[{ω | ε < ‖mulVec (B n (i + 1)) (U (i + 1) ω)‖}.indicator (fun ω ↦
        mulVec (B n (i + 1)) (U (i + 1) ω) a * mulVec (B n (i + 1)) (U (i + 1) ω) c) | ℱ i]) ω)
      atTop (fun _ ↦ 0) := by
  have hB' : ∀ n i, i < r n → ‖B n (i + 1)‖ ≤ b n := fun n i hi ↦
    hB n (i + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos i, hi⟩)
  have hC' : ∀ n, ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2 ≤ C := fun n ↦ by
    rw [← sum_Icc_one_eq_sum_range (fun k ↦ ‖B n k‖ ^ 2) (r n)]
    exact hC n
  set x : ℕ → ℕ → Ω → EuclideanSpace ℝ κ := fun n i ω ↦ mulVec (B n (i + 1)) (U (i + 1) ω) with hx
  have hxL2 : ∀ n i, MemLp (x n i) 2 μ := fun n i ↦
    (mulVecCLM (B n (i + 1))).comp_memLp' (h.memLp_two (i + 1))
  have hxm : ∀ n i, Measurable (x n i) := fun n i ↦
    (measurable_mulVec _).comp (h.measurable' (i + 1))
  have hxa : ∀ n i a, MemLp (fun ω ↦ x n i ω a) 2 μ := fun n i a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hxL2 n i)
  obtain ⟨p, hp, K, hK0, hK⟩ := h.exists_moment
  have hp0 : 0 < p := by linarith
  have hset : ∀ n i, MeasurableSet {ω | ε < ‖x n i ω‖} := fun n i ↦
    measurableSet_lt measurable_const (hxm n i).norm
  have hxp : ∀ n i, Integrable (fun ω ↦ ‖x n i ω‖ ^ p) μ ∧
      ∫ ω, ‖x n i ω‖ ^ p ∂μ ≤ ‖B n (i + 1)‖ ^ p * K := by
    intro n i
    have hle : ∀ ω, ‖x n i ω‖ ^ p ≤ ‖B n (i + 1)‖ ^ p * ‖U (i + 1) ω‖ ^ p := fun ω ↦ by
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_mulVec_le _ _) hp0.le
    have hi : Integrable (fun ω ↦ ‖x n i ω‖ ^ p) μ :=
      ((hK (i + 1)).1.const_mul (‖B n (i + 1)‖ ^ p)).mono'
        ((hxm n i).norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hle ω)
    refine ⟨hi, ?_⟩
    calc ∫ ω, ‖x n i ω‖ ^ p ∂μ ≤ ∫ ω, ‖B n (i + 1)‖ ^ p * ‖U (i + 1) ω‖ ^ p ∂μ :=
          integral_mono hi ((hK (i + 1)).1.const_mul _) hle
      _ = ‖B n (i + 1)‖ ^ p * ∫ ω, ‖U (i + 1) ω‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ ‖B n (i + 1)‖ ^ p * K := by gcongr; exact (hK (i + 1)).2
  have hterm : ∀ n i, ∫ ω, ‖(μ[{ω | ε < ‖x n i ω‖}.indicator
      (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω‖ ∂μ ≤
      ε ^ (2 - p) * K * ‖B n (i + 1)‖ ^ p := by
    intro n i
    have hi1 : Integrable ({ω | ε < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω a * x n i ω c)) μ :=
      ((hxa n i a).integrable_mul (hxa n i c)).indicator (hset n i)
    calc ∫ ω, ‖(μ[{ω | ε < ‖x n i ω‖}.indicator
            (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω‖ ∂μ
        ≤ ∫ ω, ‖{ω | ε < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω a * x n i ω c) ω‖ ∂μ := by
          simp only [Real.norm_eq_abs]
          exact integral_abs_condExp_le _
      _ ≤ ∫ ω, {ω | ε < ‖x n i ω‖}.indicator (fun ω ↦ ‖x n i ω‖ ^ 2) ω ∂μ := by
          refine integral_mono hi1.norm
            (((hxL2 n i).integrable_norm_pow two_ne_zero).indicator (hset n i)) fun ω ↦ ?_
          by_cases hω : ω ∈ {ω | ε < ‖x n i ω‖}
          · simp only [Set.indicator_of_mem hω]
            rw [norm_mul, sq]
            exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
              (norm_nonneg _) (norm_nonneg _)
          · simp only [Set.indicator_of_notMem hω, norm_zero, le_refl]
      _ ≤ ε ^ (2 - p) * (‖B n (i + 1)‖ ^ p * K) :=
          integral_indicator_sq_le hp (hxp n i).1 (hxp n i).2 hε
      _ = ε ^ (2 - p) * K * ‖B n (i + 1)‖ ^ p := by ring
  have hbp : Tendsto (fun n ↦ ε ^ (2 - p) * K * (|b n| ^ (p - 2) * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ |b n| ^ (p - 2)) atTop (𝓝 0) := by
      have h2 := hb.abs.rpow_const (p := p - 2) (Or.inr (by linarith))
      rwa [abs_zero, Real.zero_rpow (by linarith)] at h2
    simpa using (h1.mul_const C).const_mul (ε ^ (2 - p) * K)
  have hint : ∀ n, Integrable (fun ω ↦ ∑ i ∈ Finset.range (r n),
      (μ[{ω | ε < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω) μ :=
    fun n ↦ integrable_finsetSum _ fun i _ ↦ integrable_condExp
  refine tendstoInMeasure_of_integral_norm (fun n ↦ by
    simp only [sub_zero]
    exact (hint n).norm) ?_
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbp
  simp only [sub_zero]
  calc ∫ ω, ‖∑ i ∈ Finset.range (r n), (μ[{ω | ε < ‖x n i ω‖}.indicator
          (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω‖ ∂μ
      ≤ ∫ ω, ∑ i ∈ Finset.range (r n), ‖(μ[{ω | ε < ‖x n i ω‖}.indicator
          (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω‖ ∂μ :=
        integral_mono (hint n).norm
          (integrable_finsetSum _ fun i _ ↦ integrable_condExp.norm) fun ω ↦ norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (r n), ∫ ω, ‖(μ[{ω | ε < ‖x n i ω‖}.indicator
          (fun ω ↦ x n i ω a * x n i ω c) | ℱ i]) ω‖ ∂μ :=
        integral_finsetSum _ fun i _ ↦ integrable_condExp.norm
    _ ≤ ∑ i ∈ Finset.range (r n), ε ^ (2 - p) * K * (|b n| ^ (p - 2) * ‖B n (i + 1)‖ ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ (hterm n i).trans ?_
        gcongr
        have hn : ‖B n (i + 1)‖ ≤ |b n| :=
          (hB' n i (Finset.mem_range.1 hi)).trans (le_abs_self _)
        rcases (norm_nonneg (B n (i + 1))).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow hp0.ne']
          positivity
        · calc ‖B n (i + 1)‖ ^ p = ‖B n (i + 1)‖ ^ (p - 2) * ‖B n (i + 1)‖ ^ 2 := by
                rw [← Real.rpow_two, ← Real.rpow_add h0, sub_add_cancel]
            _ ≤ |b n| ^ (p - 2) * ‖B n (i + 1)‖ ^ 2 := by
                gcongr ?_ * _
                exact Real.rpow_le_rpow h0.le hn (by linarith)
    _ = ε ^ (2 - p) * K * (|b n| ^ (p - 2) * ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ε ^ (2 - p) * K * (|b n| ^ (p - 2) * C) := by
        gcongr
        exact hC' n

/-- **Lemma 3.2** of the manuscript for finite sums. If the matrices `B n k`, `1 ≤ k ≤ r n`, are
uniformly small, the sums of the squares of their norms are bounded, and
`∑ k, B n k Sig (B n k)ᵀ → S`, then `∑ k, B n k U k` converges in distribution to `N(0, S)`. -/
theorem tendstoInDistribution_sum [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {r : ℕ → ℕ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ n, ∀ k ∈ Finset.Icc 1 (r n), ‖B n k‖ ≤ b n) {C : ℝ}
    (hC : ∀ n, ∑ k ∈ Finset.Icc 1 (r n), ‖B n k‖ ^ 2 ≤ C) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hcov : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 (r n), B n k * Sig * (B n k).transpose) atTop
      (𝓝 S)) :
    TendstoInDistribution (fun n ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω)) atTop id
      (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  have hB' : ∀ n i, i < r n → ‖B n (i + 1)‖ ≤ b n := fun n i hi ↦
    hB n (i + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos i, hi⟩)
  have hC' : ∀ n, ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2 ≤ C := fun n ↦ by
    rw [← sum_Icc_one_eq_sum_range (fun k ↦ ‖B n k‖ ^ 2) (r n)]
    exact hC n
  have hb2 : Tendsto (fun n ↦ b n ^ 2) atTop (𝓝 0) := by simpa using hb.pow 2
  have hB2 : ∀ n i, i < r n → ‖B n (i + 1)‖ ^ 2 ≤ b n ^ 2 := fun n i hi ↦
    pow_le_pow_left₀ (norm_nonneg _) (hB' n i hi) 2
  -- the array
  set x : ℕ → ℕ → Ω → EuclideanSpace ℝ κ := fun n i ω ↦ mulVec (B n (i + 1)) (U (i + 1) ω) with hx
  have hxsum : (fun n ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω)) =
      fun n ω ↦ ∑ i ∈ Finset.range (r n), x n i ω := by
    funext n ω
    exact sum_Icc_one_eq_sum_range (fun k ↦ mulVec (B n k) (U k ω)) (r n)
  rw [hxsum]
  have hxL2 : ∀ n i, MemLp (x n i) 2 μ := fun n i ↦
    (mulVecCLM (B n (i + 1))).comp_memLp' (h.memLp_two (i + 1))
  have hxm : ∀ n i, Measurable (x n i) := fun n i ↦
    (measurable_mulVec _).comp (h.measurable' (i + 1))
  have hxa : ∀ n i a, MemLp (fun ω ↦ x n i ω a) 2 μ := fun n i a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hxL2 n i)
  -- products of the entries of `x n i`
  have hxx : ∀ n i a c ω, x n i ω a * x n i ω c = ∑ q : Fin d × Fin d,
      (B n (i + 1) a q.1 * B n (i + 1) c q.2) * (U (i + 1) ω q.1 * U (i + 1) ω q.2) := by
    intro n i a c ω
    simp only [hx, mulVec_apply]
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine tendstoInDistribution_sum_martingaleDiff (𝓕 := fun _ ↦ ℱ) (k := r) (x := x)
    (fun n i ↦ (measurable_mulVec _).comp (h.measurable (i + 1))) hxL2 (fun n i ↦ ?_) hS ?_ ?_
  · -- martingale differences
    have h1 := (mulVecCLM (B n (i + 1))).comp_condExp_comm (m := ℱ i)
      ((h.memLp_two (i + 1)).integrable one_le_two)
    filter_upwards [h1, h.condExp_eq_zero i] with ω h2 h3
    change (μ[⇑(mulVecCLM (B n (i + 1))) ∘ U (i + 1) | ℱ i]) ω = 0
    rw [← h2, Function.comp_apply, h3]
    simp
  · exact fun ε hε a c ↦ h.tendstoInMeasure_lindeberg hb hB hC hε a c
  · -- the conditional covariance matrices
    intro a c
    set e : ℕ → ℝ := fun k ↦ ∑ q : Fin d × Fin d, ∫ ω,
      |(μ[fun ω ↦ U (k + 1) ω q.1 * U (k + 1) ω q.2 | ℱ k]) ω - Sig q.1 q.2| ∂μ with he
    have he0 : ∀ k, 0 ≤ e k := fun k ↦
      Finset.sum_nonneg fun q _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    -- the entries of the deterministic matrices
    have hdet : Tendsto (fun n ↦ ∑ i ∈ Finset.range (r n),
        (B n (i + 1) * Sig * (B n (i + 1)).transpose) a c) atTop (𝓝 (S a c)) := by
      have h1 : Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 (r n),
          B n k * Sig * (B n k).transpose) a c) atTop (𝓝 (S a c)) :=
        ((continuous_apply_apply a c).tendsto S).comp hcov
      refine h1.congr fun n ↦ ?_
      rw [sum_Icc_one_eq_sum_range (fun k ↦ B n k * Sig * (B n k).transpose) (r n),
        Matrix.sum_apply]
    have hentry : ∀ n i, (B n (i + 1) * Sig * (B n (i + 1)).transpose) a c =
        ∑ q : Fin d × Fin d, (B n (i + 1) a q.1 * B n (i + 1) c q.2) * Sig q.1 q.2 := by
      intro n i
      rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    -- the conditional second moments of `x n i`
    have hcond : ∀ n i, μ[fun ω ↦ x n i ω a * x n i ω c | ℱ i] =ᵐ[μ] fun ω ↦
        ∑ q : Fin d × Fin d, (B n (i + 1) a q.1 * B n (i + 1) c q.2) *
          (μ[fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω := by
      intro n i
      have e1 : (fun ω ↦ x n i ω a * x n i ω c) = ∑ q : Fin d × Fin d,
          (B n (i + 1) a q.1 * B n (i + 1) c q.2) • fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 := by
        funext ω
        rw [Finset.sum_apply]
        exact hxx n i a c ω
      have h4 := condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (Fin d × Fin d)))
        (f := fun q ↦ (B n (i + 1) a q.1 * B n (i + 1) c q.2) •
          fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2)
        (fun q _ ↦ (h.integrable_mul (i + 1) q.1 q.2).smul _) (ℱ i)
      have h5 : ∀ᵐ ω ∂μ, ∀ q : Fin d × Fin d,
          (μ[(B n (i + 1) a q.1 * B n (i + 1) c q.2) •
            fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω =
            (B n (i + 1) a q.1 * B n (i + 1) c q.2) *
              (μ[fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω :=
        ae_all_iff.2 fun q ↦ condExp_smul _ _ _
      rw [e1]
      filter_upwards [h4, h5] with ω h6 h7
      rw [h6, Finset.sum_apply]
      exact Finset.sum_congr rfl fun q _ ↦ h7 q
    have hint : ∀ n, Integrable (fun ω ↦ ∑ i ∈ Finset.range (r n),
        (μ[fun ω ↦ x n i ω a * x n i ω c | ℱ i]) ω) μ :=
      fun n ↦ integrable_finsetSum _ fun i _ ↦ integrable_condExp
    -- the difference between the conditional and the deterministic sums
    have hdiff : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range (r n),
        (μ[fun ω ↦ x n i ω a * x n i ω c | ℱ i]) ω - ∑ i ∈ Finset.range (r n),
          (B n (i + 1) * Sig * (B n (i + 1)).transpose) a c) atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_of_integral_norm
        (fun n ↦ by simpa using ((hint n).sub (integrable_const _)).norm) ?_
      refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_sum_mul_of_null (r := r) (w := fun n i ↦ ‖B n (i + 1)‖ ^ 2)
          (b := fun n ↦ b n ^ 2) (e := e) (C := C) (fun n i _ ↦ by positivity) hb2 hB2 hC' he0
          h.tendsto_sum_cov)
      simp only [sub_zero]
      have hbd : ∀ᵐ ω ∂μ, ‖∑ i ∈ Finset.range (r n), (μ[fun ω ↦ x n i ω a * x n i ω c | ℱ i]) ω -
          ∑ i ∈ Finset.range (r n), (B n (i + 1) * Sig * (B n (i + 1)).transpose) a c‖ ≤
          ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2 * ∑ q : Fin d × Fin d,
            |(μ[fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω - Sig q.1 q.2| := by
        filter_upwards [ae_all_iff.2 (hcond n)] with ω hω
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hω i, hentry, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, sq]
        gcongr
        · exact abs_entry_le_norm _ _ _
        · exact abs_entry_le_norm _ _ _
      have hint2 : ∀ i (q : Fin d × Fin d), Integrable (fun ω ↦
          |(μ[fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω - Sig q.1 q.2|) μ :=
        fun i q ↦ (integrable_condExp.sub (integrable_const _)).abs
      calc _ ≤ ∫ ω, ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2 * ∑ q : Fin d × Fin d,
            |(μ[fun ω ↦ U (i + 1) ω q.1 * U (i + 1) ω q.2 | ℱ i]) ω - Sig q.1 q.2| ∂μ :=
            integral_mono_ae ((hint n).sub (integrable_const _)).norm
              (integrable_finsetSum _ fun i _ ↦
                (integrable_finsetSum _ fun q _ ↦ hint2 i q).const_mul _) hbd
        _ = ∑ i ∈ Finset.range (r n), ‖B n (i + 1)‖ ^ 2 * e i := by
            rw [integral_finsetSum _ fun i _ ↦
              (integrable_finsetSum _ fun q _ ↦ hint2 i q).const_mul _]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ hint2 i q]
    have hdet' : TendstoInMeasure μ (fun n (_ : Ω) ↦ ∑ i ∈ Finset.range (r n),
        (B n (i + 1) * Sig * (B n (i + 1)).transpose) a c) atTop (fun _ ↦ S a c) :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ aestronglyMeasurable_const)
        (ae_of_all _ fun _ ↦ hdet)
    have h1 := tendstoInMeasure_add hdiff hdet'
    simpa using h1

/-! ### The central limit theorem for infinite series -/

/-- The norm of `B Sig Bᵀ` is at most `‖B‖² ‖Sig‖`. -/
theorem _root_.RWSD.norm_mul_mul_transpose_le (B : Matrix κ (Fin d) ℝ)
    (Sig : Matrix (Fin d) (Fin d) ℝ) : ‖B * Sig * B.transpose‖ ≤ ‖B‖ ^ 2 * ‖Sig‖ := by
  have h1 : ‖B.transpose‖ = ‖B‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖B * Sig * B.transpose‖ ≤ ‖B * Sig‖ * ‖B.transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖B‖ * ‖Sig‖ * ‖B‖ := by
        rw [h1]
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = ‖B‖ ^ 2 * ‖Sig‖ := by ring

/-- **Lemma 3.2** of the manuscript for infinite series. For every `n` the series
`∑ k ≥ 1, B n k U k` converges in `L²` to `T n`. If the matrices `B n k` are uniformly small, the
sums of the squares of their norms are bounded, and `∑ k ≥ 1, B n k Sig (B n k)ᵀ → S`, then `T n`
converges in distribution to `N(0, S)`. -/
theorem tendstoInDistribution_tsum [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ n k, ‖B n (k + 1)‖ ≤ b n) (hsq : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2) {C : ℝ}
    (hC : ∀ n, ∑' k, ‖B n (k + 1)‖ ^ 2 ≤ C) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hcov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S))
    {T : ℕ → Ω → EuclideanSpace ℝ κ} (hTm : ∀ n, MemLp (T n) 2 μ)
    (hT : ∀ n, Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B n k) (U k ω) - T n ω‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    TendstoInDistribution T atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  have hsum : ∀ n, Summable fun k ↦ B n (k + 1) * Sig * (B n (k + 1)).transpose := fun n ↦
    Summable.of_norm_bounded ((hsq n).mul_right ‖Sig‖) fun k ↦ norm_mul_mul_transpose_le _ _
  -- the truncation
  have hex : ∀ n : ℕ, ∃ r : ℕ,
      ∫ ω, ‖∑ k ∈ Finset.Icc 1 r, mulVec (B n k) (U k ω) - T n ω‖ ^ 2 ∂μ < 1 / ((n : ℝ) + 1) ∧
      dist (∑ k ∈ Finset.Icc 1 r, B n k * Sig * (B n k).transpose)
        (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 := (hT n).eventually (gt_mem_nhds hn)
    have h2 := (hsum n).hasSum.tendsto_sum_nat.eventually (Metric.ball_mem_nhds _ hn)
    obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
    refine ⟨r, h3, ?_⟩
    rw [sum_Icc_one_eq_sum_range (fun k ↦ B n k * Sig * (B n k).transpose)]
    exact h4
  choose r hr1 hr2 using hex
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the finite sums
  have hfin : TendstoInDistribution (fun n ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω))
      atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
    refine h.tendstoInDistribution_sum hb (fun n k hk ↦ ?_) (C := C) (fun n ↦ ?_) hS ?_
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
      exact hB n i
    · rw [sum_Icc_one_eq_sum_range (fun k ↦ ‖B n k‖ ^ 2)]
      exact ((hsq n).sum_le_tsum _ fun _ _ ↦ by positivity).trans (hC n)
    · refine (tendsto_iff_of_dist ?_).2 hcov
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hr2 n).le) hlim
  have hmeas : ∀ n, MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω)) 2 μ :=
    fun n ↦ memLp_finsetSum _ fun k _ ↦ (mulVecCLM (B n k)).comp_memLp' (h.memLp_two k)
  refine tendstoInDistribution_of_tendstoInMeasure_sub T id hfin ?_
    fun n ↦ (hTm n).aestronglyMeasurable.aemeasurable
  -- the difference tends to zero in `L²`
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ε ^ 2)⁻¹ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (hlim.const_mul (ε ^ 2)⁻¹)
    rw [mul_zero, ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hint : Integrable (fun ω ↦ ‖∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω) - T n ω‖ ^ 2)
      μ := ((hmeas n).sub (hTm n)).integrable_norm_pow two_ne_zero
  have h2 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω ↦ sq_nonneg ‖∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω) - T n ω‖)
    hint (ε ^ 2)
  have h3 : {ω | ε ≤ ‖(T - fun n ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω)) n ω -
      (0 : Ω → EuclideanSpace ℝ κ) ω‖} ⊆
      {ω | ε ^ 2 ≤ ‖∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω) - T n ω‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    rw [norm_sub_rev] at hω
    exact pow_le_pow_left₀ hε.le hω 2
  refine (measure_mono h3).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact h2.trans (hr1 n).le

end IsNoise

end RWSD
