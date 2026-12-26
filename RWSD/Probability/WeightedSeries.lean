module

public import RWSD.Probability.MartingaleL2
public import RWSD.Probability.WeightedArray

/-! # Weighted series of martingale differences

We prove Lemma 3.2 of the manuscript in the form in which it is stated there. If `Sig` is positive
definite, then the convergence of `∑ k, B n k Sig (B n k)ᵀ` implies that the sums `∑ k, ‖B n k‖²`
are bounded, because `‖B‖² ≤ c tr(B Sig Bᵀ)`. The series `∑ k, B n k U k` converges in `L²`, because
its terms are orthogonal. -/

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
/-- If `∑ k, ‖B k‖² < ∞`, then the series `∑ k ≥ 1, B k U k` converges in `L²`. -/
theorem exists_tendsto_sum_mulVec [IsProbabilityMeasure μ] (h : IsNoise μ ℱ U Sig)
    {B : ℕ → Matrix κ (Fin d) ℝ} (hB : Summable fun k ↦ ‖B (k + 1)‖ ^ 2) :
    ∃ T : Ω → EuclideanSpace ℝ κ, MemLp T 2 μ ∧ Tendsto
      (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω) - T ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_sq_le
  have hM := h.isMartingaleDiff_mulVec B
  have h1 : ∀ k, ∫ ω, ‖mulVec (B k) (U k ω)‖ ^ 2 ∂μ ≤ ‖B k‖ ^ 2 * K := fun k ↦ by
    calc ∫ ω, ‖mulVec (B k) (U k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖B k‖ ^ 2 * ‖U k ω‖ ^ 2 ∂μ := by
          refine integral_mono ((hM.memLp_two k).integrable_norm_pow two_ne_zero)
            (((h.memLp_two k).integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le (B k) (U k ω)) 2
          rwa [mul_pow] at h2
      _ ≤ ‖B k‖ ^ 2 * K := by
          rw [integral_const_mul]
          gcongr
          exact hK k
  have hs : Summable fun k ↦ ∫ ω, ‖mulVec (B (k + 1)) (U (k + 1) ω)‖ ^ 2 ∂μ :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity) (fun k ↦ h1 (k + 1))
      (hB.mul_right K)
  obtain ⟨T, -, hT2, -, hT⟩ := hM.exists_limit hs
  refine ⟨T, hT2, squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ by positivity) (fun m ↦ ?_)
    (tendsto_sum_nat_add fun k ↦ ∫ ω, ‖mulVec (B (k + 1)) (U (k + 1) ω)‖ ^ 2 ∂μ)⟩
  simp only [norm_sub_rev _ (T _)]
  refine (hT m).trans (le_of_eq ?_)
  simp only [add_comm m]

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
  have hsum : ∀ n, Summable fun k ↦ B n (k + 1) * Sig * (B n (k + 1)).transpose := fun n ↦
    Summable.of_norm_bounded ((hsq n).mul_right ‖Sig‖) fun k ↦ norm_mul_mul_transpose_le _ _
  have hS : S.PosSemidef := by
    refine posSemidef_of_tendsto hcov (Eventually.of_forall fun n ↦ ?_)
    refine posSemidef_of_tendsto (hsum n).hasSum (Eventually.of_forall fun s ↦ ?_)
    refine Matrix.posSemidef_sum _ fun k _ ↦ ?_
    have h2 := hSig.posSemidef.mul_mul_conjTranspose_same (B n (k + 1))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  -- the sums of the squares are bounded
  obtain ⟨c, hc0, hc⟩ := exists_norm_sq_le_trace κ hSig
  have htr : Tendsto (fun n ↦ (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace) atTop
      (𝓝 S.trace) := ((Matrix.traceLinearMap κ ℝ ℝ).continuous_of_finiteDimensional.tendsto S).comp
        hcov
  obtain ⟨K, hK⟩ := htr.bddAbove_range
  refine ⟨T, hT2, hT, hS, h.tendstoInDistribution_tsum hsup (fun n k ↦ le_ciSup (hbdd n) k) hsq
    (C := c * K) (fun n ↦ ?_) hS hcov hT2 hT⟩
  have h3 : HasSum (fun k ↦ (B n (k + 1) * Sig * (B n (k + 1)).transpose).trace)
      (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace :=
    (hsum n).hasSum.map (Matrix.traceLinearMap κ ℝ ℝ)
      (Matrix.traceLinearMap κ ℝ ℝ).continuous_of_finiteDimensional
  calc ∑' k, ‖B n (k + 1)‖ ^ 2
      ≤ ∑' k, c * (B n (k + 1) * Sig * (B n (k + 1)).transpose).trace :=
        (hsq n).tsum_le_tsum (fun k ↦ hc _) (h3.summable.mul_left c)
    _ = c * (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).trace := by
        rw [tsum_mul_left, h3.tsum_eq]
    _ ≤ c * K := by
        gcongr
        exact hK ⟨n, rfl⟩

end IsNoise

end RWSD
