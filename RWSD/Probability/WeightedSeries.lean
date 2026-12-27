module

public import RWSD.Probability.MartingaleL2
public import RWSD.Probability.WeightedArray

/-! # Weighted series of martingale differences

We prove Lemma 3.2 of the manuscript.

* If `Sig` is positive definite, then the convergence of `∑ k, B n k Sig (B n k)ᵀ` implies that the
  sums `∑ k, ‖B n k‖²` are bounded, because `‖B‖² ≤ c tr(B Sig Bᵀ)`. This is equation (62).
* The series `∑ k, B n k U k` converges in `L²`, because its terms are orthogonal.
* We choose `r n ≥ n` with `∑_{k > r n} ‖B n k‖² ≤ (n + 1)⁻²`. Then the remainder
  `∑_{k > r n} B n k U k` tends to zero in `L²`, see (65), and the central limit theorem for finite
  sums applies to `∑_{k ≤ r n} B n k U k`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω}
  {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- `⟪w, B w⟫ = ∑ i j, w_i B_ij w_j`. -/
theorem inner_mulVec_self_eq_sum (B : Matrix (Fin d) (Fin d) ℝ) (w : Vec d) :
    ⟪w, mulVec B w⟫ = ∑ q : Fin d × Fin d, w q.1 * w q.2 * B q.1 q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A positive definite matrix satisfies `⟪w, Sig w⟫ ≥ c ‖w‖²` for some `c > 0`. -/
theorem exists_pos_le_inner_mulVec (hSig : Sig.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Vec d, c * ‖w‖ ^ 2 ≤ ⟪w, mulVec Sig w⟫ := by
  have hpos : ∀ w : Vec d, w ≠ 0 → 0 < ⟪w, mulVec Sig w⟫ := fun w hw ↦ by
    have h1 : w.ofLp ≠ 0 := fun h ↦ hw (WithLp.ofLp_injective 2 h)
    have h2 := hSig.dotProduct_mulVec_pos h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, mulVec_ofLp, dotProduct_comm]
    exact h2
  have hcont : Continuous fun w : Vec d ↦ ⟪w, mulVec Sig w⟫ :=
    continuous_id.inner (continuous_mulVec Sig)
  rcases (Metric.sphere (0 : Vec d) 1).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun w ↦ ?_⟩
    have hw : w = 0 := by
      by_contra hne
      have h1 : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Vec d) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
      rw [h0] at h1
      exact h1
    simp [hw]
  · obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn h0 hcont.continuousOn
    have hw₀0 : w₀ ≠ 0 := fun h ↦ by
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hw₀
      exact zero_ne_one hw₀
    refine ⟨_, hpos w₀ hw₀0, fun w ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Vec d) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 : ⟪w₀, mulVec Sig w₀⟫ ≤ ⟪‖w‖⁻¹ • w, mulVec Sig (‖w‖⁻¹ • w)⟫ := hmin h1
    rw [mulVec_smul, inner_smul_left, inner_smul_right, conj_trivial] at h2
    calc ⟪w₀, mulVec Sig w₀⟫ * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ * (‖w‖⁻¹ * ⟪w, mulVec Sig w⟫) * ‖w‖ ^ 2 := by gcongr
      _ = ⟪w, mulVec Sig w⟫ := by field_simp

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `‖B‖² ≤ c tr(B Sig Bᵀ)`, if `Sig` is positive definite. -/
theorem exists_norm_sq_le_trace (κ : Type*) [Fintype κ] [DecidableEq κ] (hSig : Sig.PosDef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ B : Matrix κ (Fin d) ℝ, ‖B‖ ^ 2 ≤ c * (B * Sig * B.transpose).trace := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_le_inner_mulVec hSig
  refine ⟨c⁻¹, by positivity, fun B ↦ ?_⟩
  -- the rows of `B`
  set r : κ → Vec d := fun a ↦ WithLp.toLp 2 (B a) with hr
  have h1 : ‖B‖ ^ 2 ≤ ∑ a, ‖r a‖ ^ 2 := by
    have h0 : 0 ≤ ∑ a, ‖r a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : ‖B‖ ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      change ‖mulVec B x‖ ≤ _
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul h0,
        Finset.sum_mul]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
      have h3 : mulVec B x a = ⟪x, r a⟫ := by
        rw [mulVec_apply, PiLp.inner_apply]
        rfl
      rw [h3, ← mul_pow, mul_comm ‖r a‖]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x (r a)) 2
    calc ‖B‖ ^ 2 ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := Real.sq_sqrt h0
  have h4 : (B * Sig * B.transpose).trace = ∑ a, ⟪r a, mulVec Sig (r a)⟫ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.diag_apply, inner_mulVec_self_eq_sum, Matrix.mul_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply]
    simp only [hr]
    ring
  rw [h4, inv_mul_eq_div, le_div_iff₀ hc]
  calc ‖B‖ ^ 2 * c ≤ (∑ a, ‖r a‖ ^ 2) * c := by gcongr
    _ = ∑ a, c * ‖r a‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hcw (r a)

/-- The norm of `B Sig Bᵀ` is at most `‖B‖² ‖Sig‖`. -/
theorem norm_mul_mul_transpose_le (B : Matrix κ (Fin d) ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    ‖B * Sig * B.transpose‖ ≤ ‖B‖ ^ 2 * ‖Sig‖ := by
  have h1 : ‖B.transpose‖ = ‖B‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖B * Sig * B.transpose‖ ≤ ‖B * Sig‖ * ‖B.transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖B‖ * ‖Sig‖ * ‖B‖ := by
        rw [h1]
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = ‖B‖ ^ 2 * ‖Sig‖ := by ring

theorem summable_mul_mul_transpose {B : ℕ → Matrix κ (Fin d) ℝ}
    (hB : Summable fun k ↦ ‖B (k + 1)‖ ^ 2) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    Summable fun k ↦ B (k + 1) * Sig * (B (k + 1)).transpose :=
  Summable.of_norm_bounded (hB.mul_right ‖Sig‖) fun _ ↦ norm_mul_mul_transpose_le _ _

/-- If `∑ k, B n k Sig (B n k)ᵀ → S`, then `S` is positive semidefinite. -/
theorem posSemidef_of_tendsto_tsum (hSig : Sig.PosSemidef) {B : ℕ → ℕ → Matrix κ (Fin d) ℝ}
    (hsq : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2) {S : Matrix κ κ ℝ}
    (hcov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S)) :
    S.PosSemidef := by
  refine posSemidef_of_tendsto hcov (Eventually.of_forall fun n ↦ ?_)
  refine posSemidef_of_tendsto (summable_mul_mul_transpose (hsq n) Sig).hasSum
    (Eventually.of_forall fun s ↦ Matrix.posSemidef_sum _ fun k _ ↦ ?_)
  have h1 := hSig.mul_mul_conjTranspose_same (B n (k + 1))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1

/-- Equation (62) of the manuscript: if `Sig` is positive definite and
`∑ k, B n k Sig (B n k)ᵀ → S`, then the sums `∑ k, ‖B n k‖²` are bounded. -/
theorem exists_tsum_norm_sq_le (hSig : Sig.PosDef) {B : ℕ → ℕ → Matrix κ (Fin d) ℝ}
    (hsq : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2) {S : Matrix κ κ ℝ}
    (hcov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S)) :
    ∃ C : ℝ, ∀ n, ∑' k, ‖B n (k + 1)‖ ^ 2 ≤ C := by
  obtain ⟨c, hc0, hc⟩ := exists_norm_sq_le_trace κ hSig
  have htr : Tendsto (fun n ↦ (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace) atTop
      (𝓝 S.trace) := ((Matrix.traceLinearMap κ ℝ ℝ).continuous_of_finiteDimensional.tendsto S).comp
        hcov
  obtain ⟨K, hK⟩ := htr.bddAbove_range
  refine ⟨c * K, fun n ↦ ?_⟩
  have h1 : HasSum (fun k ↦ (B n (k + 1) * Sig * (B n (k + 1)).transpose).trace)
      (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace :=
    (summable_mul_mul_transpose (hsq n) Sig).hasSum.map (Matrix.traceLinearMap κ ℝ ℝ)
      (Matrix.traceLinearMap κ ℝ ℝ).continuous_of_finiteDimensional
  calc ∑' k, ‖B n (k + 1)‖ ^ 2
      ≤ ∑' k, c * (B n (k + 1) * Sig * (B n (k + 1)).transpose).trace :=
        (hsq n).tsum_le_tsum (fun k ↦ hc _) (h1.summable.mul_left c)
    _ = c * (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace := by
        rw [tsum_mul_left, h1.tsum_eq]
    _ ≤ c * K := by
        gcongr
        exact hK ⟨n, rfl⟩

/-- The choice of the integers `k_n` in the proof of Lemma 3.2: for every `n` there is `r ≥ n` with
`∑_{k ≥ r} β k ≤ (n + 1)⁻²`. -/
theorem exists_truncation_index (β : ℕ → ℝ) (n : ℕ) :
    ∃ r : ℕ, n ≤ r ∧ ∑' k, β (k + r) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have h1 := (tendsto_sum_nat_add β).eventually
    (ge_mem_nhds (show 0 < 1 / ((n : ℝ) + 1) ^ 2 by positivity))
  obtain ⟨r, h2, h3⟩ := (h1.and (eventually_ge_atTop n)).exists
  exact ⟨r, h3, h2⟩

namespace IsNoise

variable {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d}

omit [DecidableEq κ] in
/-- The products of deterministic matrices with the noise are martingale differences. -/
theorem isMartingaleDiff_mulVec [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    (B : ℕ → Matrix κ (Fin d) ℝ) : IsMartingaleDiff μ ℱ fun k ω ↦ mulVec (B k) (U k ω) where
  measurable k := (measurable_mulVec (B k)).comp (h.measurable k)
  memLp_two k := (mulVecCLM (B k)).comp_memLp' (h.memLp_two k)
  condExp_eq_zero k := by
    have h1 := (mulVecCLM (B (k + 1))).comp_condExp_comm (m := ℱ k)
      ((h.memLp_two (k + 1)).integrable one_le_two)
    filter_upwards [h1, h.condExp_eq_zero k] with ω h2 h3
    change (μ[⇑(mulVecCLM (B (k + 1))) ∘ U (k + 1) | ℱ k]) ω = 0
    rw [← h2, Function.comp_apply, h3, Pi.zero_apply, map_zero]

omit [DecidableEq κ] in
theorem integral_norm_sq_mulVec_le [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig) {K : ℝ}
    (hK : ∀ k, ∫ ω, ‖U k ω‖ ^ 2 ∂μ ≤ K) (B : Matrix κ (Fin d) ℝ) (k : ℕ) :
    ∫ ω, ‖mulVec B (U k ω)‖ ^ 2 ∂μ ≤ K * ‖B‖ ^ 2 := by
  have h1 : MemLp (fun ω ↦ mulVec B (U k ω)) 2 μ := (mulVecCLM B).comp_memLp' (h.memLp_two k)
  calc ∫ ω, ‖mulVec B (U k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖B‖ ^ 2 * ‖U k ω‖ ^ 2 ∂μ := by
        refine integral_mono (h1.integrable_norm_pow two_ne_zero)
          (((h.memLp_two k).integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le B (U k ω)) 2
        rwa [mul_pow] at h2
    _ ≤ K * ‖B‖ ^ 2 := by
        rw [integral_const_mul, mul_comm]
        gcongr
        exact hK k

omit [DecidableEq κ] in
theorem summable_integral_norm_sq_mulVec [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → Matrix κ (Fin d) ℝ} (hB : Summable fun k ↦ ‖B (k + 1)‖ ^ 2) :
    Summable fun k ↦ ∫ ω, ‖mulVec (B (k + 1)) (U (k + 1) ω)‖ ^ 2 ∂μ := by
  obtain ⟨K, -, hK⟩ := h.exists_integral_sq_le
  exact Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity)
    (fun k ↦ h.integral_norm_sq_mulVec_le hK _ (k + 1)) (hB.mul_left K)

omit [DecidableEq κ] in
/-- If `∑ k, ‖B k‖² < ∞`, then the series `∑ k ≥ 1, B k U k` converges in `L²`. -/
theorem exists_tendsto_sum_mulVec [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → Matrix κ (Fin d) ℝ} (hB : Summable fun k ↦ ‖B (k + 1)‖ ^ 2) :
    ∃ T : Ω → EuclideanSpace ℝ κ, MemLp T 2 μ ∧ Tendsto
      (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω) - T ω‖ ^ 2 ∂μ) atTop (𝓝 0) :=
  (h.isMartingaleDiff_mulVec B).exists_tendsto_integral_norm_sq
    (h.summable_integral_norm_sq_mulVec hB)

omit [DecidableEq κ] in
/-- The estimate in (65): if `T` is the sum of the series `∑ k ≥ 1, B k U k`, then
`𝔼[‖∑_{k > r} B k U k‖²] ≤ K ∑_{k > r} ‖B k‖²`. -/
theorem integral_norm_sq_tail_le [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig) {K : ℝ}
    (hK : ∀ k, ∫ ω, ‖U k ω‖ ^ 2 ∂μ ≤ K) {B : ℕ → Matrix κ (Fin d) ℝ}
    (hB : Summable fun k ↦ ‖B (k + 1)‖ ^ 2) {T : Ω → EuclideanSpace ℝ κ} (hT2 : MemLp T 2 μ)
    (hT : Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω) - T ω‖ ^ 2 ∂μ) atTop
      (𝓝 0)) (r : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Icc 1 r, mulVec (B k) (U k ω) - T ω‖ ^ 2 ∂μ ≤
      K * ∑' k, ‖B (k + r + 1)‖ ^ 2 := by
  have hM := h.isMartingaleDiff_mulVec B
  have hs := h.summable_integral_norm_sq_mulVec hB
  refine integral_norm_sq_sub_le_of_tendsto
    (Y := fun m ω ↦ ∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω)) (fun _ ↦ hM.memLp_two_sum _) hT2 hT
    fun m hm ↦ (hM.integral_norm_sq_sub_le hs hm).trans ?_
  rw [← tsum_mul_left]
  exact ((summable_nat_add_iff r).2 hs).tsum_le_tsum
    (fun k ↦ h.integral_norm_sq_mulVec_le hK _ (k + r + 1))
    (((summable_nat_add_iff r).2 hB).mul_left K)

/-- **Lemma 3.2** of the manuscript for given sums of the series. For every `n` let `T n` be the sum
in `L²` of the series `∑ k ≥ 1, B n k U k`. If `sup_k ‖B n k‖ → 0` and
`∑ k ≥ 1, B n k Sig (B n k)ᵀ → S`, then `T n` converges in distribution to `N(0, S)`. -/
theorem tendstoInDistribution_tsum [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    (hSig : Sig.PosDef) {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ n k, ‖B n (k + 1)‖ ≤ b n) (hsq : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2)
    {S : Matrix κ κ ℝ}
    (hcov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S))
    {T : ℕ → Ω → EuclideanSpace ℝ κ} (hT2 : ∀ n, MemLp (T n) 2 μ)
    (hT : ∀ n, Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B n k) (U k ω) - T n ω‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    TendstoInDistribution T atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  have hS := posSemidef_of_tendsto_tsum hSig.posSemidef hsq hcov
  have hsum := fun n ↦ summable_mul_mul_transpose (hsq n) Sig
  -- the sums of the squares are bounded
  obtain ⟨C, hC⟩ := exists_tsum_norm_sq_le hSig hsq hcov
  obtain ⟨K, -, hK⟩ := h.exists_integral_sq_le
  -- the choice of the integers `k_n`
  choose r _ hr using fun n ↦ exists_truncation_index (fun k ↦ ‖B n (k + 1)‖ ^ 2) n
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  -- the finite sums
  have hfin : TendstoInDistribution (fun n ω ↦ ∑ k ∈ Finset.Icc 1 (r n), mulVec (B n k) (U k ω))
      atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
    refine h.tendstoInDistribution_sum hb (fun n k hk ↦ ?_) (C := C) (fun n ↦ ?_) hS ?_
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
      exact hB n i
    · rw [sum_Icc_one_eq_sum_range (fun k ↦ ‖B n k‖ ^ 2)]
      exact ((hsq n).sum_le_tsum _ fun _ _ ↦ by positivity).trans (hC n)
    · -- the covariance matrix of the remainder tends to zero
      have h1 := hlim.mul_const ‖Sig‖
      rw [zero_mul] at h1
      refine (tendsto_iff_of_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h1)).2 hcov
      rw [sum_Icc_one_eq_sum_range (fun k ↦ B n k * Sig * (B n k).transpose),
        ← (hsum n).sum_add_tsum_nat_add (r n), dist_self_add_right]
      calc ‖∑' k, B n (k + r n + 1) * Sig * (B n (k + r n + 1)).transpose‖
          ≤ ∑' k, ‖B n (k + r n + 1)‖ ^ 2 * ‖Sig‖ :=
            tsum_of_norm_bounded (((summable_nat_add_iff (r n)).2 (hsq n)).mul_right ‖Sig‖).hasSum
              fun _ ↦ norm_mul_mul_transpose_le _ _
        _ = (∑' k, ‖B n (k + r n + 1)‖ ^ 2) * ‖Sig‖ := tsum_mul_right
        _ ≤ 1 / ((n : ℝ) + 1) ^ 2 * ‖Sig‖ := by
            gcongr
            exact hr n
  refine tendstoInDistribution_of_tendstoInMeasure_sub T id hfin ?_
    fun n ↦ (hT2 n).aestronglyMeasurable.aemeasurable
  -- the remainder tends to zero in `L²`
  have hK0 : 0 ≤ K := (integral_nonneg fun _ ↦ by positivity).trans (hK 0)
  have h2 := hlim.const_mul K
  rw [mul_zero] at h2
  refine tendstoInMeasure_zero_of_tendsto_integral_sq
    (fun n ↦ (hT2 n).sub ((h.isMartingaleDiff_mulVec (B n)).memLp_two_sum _)) ?_
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) h2
  simp only [Pi.sub_apply, norm_sub_rev (T n _)]
  refine (h.integral_norm_sq_tail_le hK (hsq n) (hT2 n) (hT n) (r n)).trans ?_
  gcongr
  exact hr n

/-- **Lemma 3.2** of the manuscript. Let `Sig` be positive definite. If `∑ k, ‖B n k‖² < ∞` for
every `n`, `sup_k ‖B n k‖ → 0` and `∑ k, B n k Sig (B n k)ᵀ → S`, then the series
`∑ k ≥ 1, B n k U k` converges in `L²` for every `n`, and its sum converges in distribution to
`N(0, S)` as `n → ∞`. -/
theorem exists_tendstoInDistribution_tsum [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    (hSig : Sig.PosDef) {B : ℕ → ℕ → Matrix κ (Fin d) ℝ}
    (hsq : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2)
    (hsup : Tendsto (fun n ↦ ⨆ k, ‖B n (k + 1)‖) atTop (𝓝 0)) {S : Matrix κ κ ℝ}
    (hcov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S)) :
    ∃ T : ℕ → Ω → EuclideanSpace ℝ κ, (∀ n, MemLp (T n) 2 μ) ∧
      (∀ n, Tendsto (fun m ↦ ∫ ω,
        ‖∑ k ∈ Finset.Icc 1 m, mulVec (B n k) (U k ω) - T n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) ∧
      S.PosSemidef ∧
      TendstoInDistribution T atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  choose T hT2 hT using fun n ↦ h.exists_tendsto_sum_mulVec (hsq n)
  -- `‖B n k‖` is bounded in `k`
  have hbdd : ∀ n, BddAbove (Set.range fun k ↦ ‖B n (k + 1)‖) := fun n ↦ by
    have h1 := (hsq n).tendsto_atTop_zero.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
    exact h1.bddAbove_range
  exact ⟨T, hT2, hT, posSemidef_of_tendsto_tsum hSig.posSemidef hsq hcov,
    h.tendstoInDistribution_tsum hSig hsup (fun n k ↦ le_ciSup (hbdd n) k) hsq hcov hT2 hT⟩

end IsNoise

end RWSD
