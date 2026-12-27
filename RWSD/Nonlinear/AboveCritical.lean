module

public import RWSD.Linear.Sums
public import RWSD.Nonlinear.Growth
public import RWSD.Probability.NormalizedMartingale

/-! # Theorem 1.1(a): above the critical line

Let `0 < α ≤ β ≤ 1` and `α < 2β - 1`. We write `S_n = M_n + ∑_{k < n} D_k`, where
`D_k = H(S_k) / k^β` is the conditional drift and `M_n = U_1 + ⋯ + U_n` is a martingale. By Lemma
2.1 the sum of the drift terms is of a smaller order than `√n`, and the sum of the conditional
covariance matrices of `U_1, …, U_n` is `n Sig + o(n)`. Moreover `𝔼[‖D_k‖²] → 0`, so that
`Λ_n = 𝔼[M_n M_nᵀ] = n Sig + o(n)`. Hence `M_n / √n` converges in distribution to `N(0, Sig)` by
the central limit theorem for the normalised martingale `Λ_n^(-1/2) M_n`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α β : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### Moments of the walk -/

omit [IsProbabilityMeasure μ] in
/-- Equation (10) of the manuscript in terms of the norm of `L^p`: there are `p > 2` and `K` such
that `𝔼[‖S_n‖^p]^(1/p) ≤ K n`. -/
theorem MomentAssumption.exists_eLpNorm_walk_le (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) :
    ∃ p : ℝ≥0∞, 2 < p ∧ ∃ K : ℝ≥0, ∀ n : ℕ, eLpNorm (walk X n) p μ ≤ K * n := by
  obtain ⟨p, hp, -, K, hK⟩ := hm.exists_eLpNorm_le
  refine ⟨p, hp, K, fun n ↦ ?_⟩
  have h1 : walk X n = ∑ k ∈ Finset.Icc 1 n, X k := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [h1]
  calc eLpNorm (∑ k ∈ Finset.Icc 1 n, X k) p μ ≤ ∑ k ∈ Finset.Icc 1 n, eLpNorm (X k) p μ :=
        eLpNorm_sum_le (fun k _ ↦ (hX k).aestronglyMeasurable) (one_le_two.trans hp.le)
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (K : ℝ≥0∞) :=
        Finset.sum_le_sum fun k hk ↦ hK k (Finset.mem_Icc.1 hk).1
    _ = K * n := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-! ### The martingale differences -/

/-- `𝔼[‖D_n‖²] = n^(-2β) 𝔼[‖S_n‖^(2α)] ≤ C n^(2α - 2β)` for `n ≥ 1`, since `2α ≤ 2 < p` and
`𝔼[‖S_n‖^(2α)] ≤ 𝔼[‖S_n‖^p]^(2α/p)`. -/
theorem MomentAssumption.exists_integral_nonlinearDrift_sq_le (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) (hα : 0 < α) (hα1 : α ≤ 1) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ ‖nonlinearDrift α β X n ω‖ ^ 2) μ ∧
      ∫ ω, ‖nonlinearDrift α β X n ω‖ ^ 2 ∂μ ≤ C * (n : ℝ) ^ (2 * α - 2 * β) := by
  obtain ⟨p, hp, K, hK⟩ := hm.exists_eLpNorm_walk_le hX
  refine ⟨(K : ℝ) ^ (2 * α), by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2α : 0 < 2 * α := by linarith
  have h1 : ∀ ω, ‖nonlinearDrift α β X n ω‖ ^ 2 =
      (n : ℝ) ^ (-(2 * β)) * ‖walk X n ω‖ ^ (2 * α) := fun ω ↦ by
    rw [norm_nonlinearDrift hα, mul_pow, ← Real.rpow_neg hn0.le, ← Real.rpow_two,
      ← Real.rpow_mul hn0.le, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  -- the moment of order `2α`
  set q : ℝ≥0∞ := ENNReal.ofReal (2 * α) with hq
  have hqr : q.toReal = 2 * α := ENNReal.toReal_ofReal h2α.le
  have hq0 : q ≠ 0 := by simpa [hq] using hα
  have hq2 : q ≤ 2 := by
    rw [hq, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmem : MemLp (walk X n) q μ := (hm.memLp_two_walk hX n).mono_exponent hq2
  have hi : Integrable (fun ω ↦ ‖walk X n ω‖ ^ (2 * α)) μ := by
    simpa only [hqr] using hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have h2 : ∫ ω, ‖walk X n ω‖ ^ (2 * α) ∂μ ≤ ((K : ℝ) * n) ^ (2 * α) := by
    have h3 := (eLpNorm_le_eLpNorm_of_exponent_le (hq2.trans hp.le)
      (measurable_walk hX n).aestronglyMeasurable).trans (hK n)
    have h4 : (K : ℝ≥0∞) * n = ENNReal.ofReal (K * n) := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    rw [hmem.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top, hqr, h4,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have h5 : 0 ≤ ∫ ω, ‖walk X n ω‖ ^ (2 * α) ∂μ := integral_nonneg fun _ ↦ by positivity
    calc ∫ ω, ‖walk X n ω‖ ^ (2 * α) ∂μ =
          ((∫ ω, ‖walk X n ω‖ ^ (2 * α) ∂μ) ^ (2 * α)⁻¹) ^ (2 * α) := by
          rw [← Real.rpow_mul h5, inv_mul_cancel₀ h2α.ne', Real.rpow_one]
      _ ≤ ((K : ℝ) * n) ^ (2 * α) := Real.rpow_le_rpow (by positivity) h3 h2α.le
  simp only [h1]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc (n : ℝ) ^ (-(2 * β)) * ∫ ω, ‖walk X n ω‖ ^ (2 * α) ∂μ
      ≤ (n : ℝ) ^ (-(2 * β)) * ((K : ℝ) * n) ^ (2 * α) := by gcongr
    _ = (K : ℝ) ^ (2 * α) * ((n : ℝ) ^ (-(2 * β)) * (n : ℝ) ^ (2 * α)) := by
        rw [Real.mul_rpow K.coe_nonneg hn0.le]
        ring
    _ = (K : ℝ) ^ (2 * α) * (n : ℝ) ^ (2 * α - 2 * β) := by
        rw [← Real.rpow_add hn0, neg_add_eq_sub]

/-- If `α < β`, the conditional covariance matrices of the noise converge to `Sig` in `L¹`. -/
theorem NonlinearAssumption.isNoise (hα : 0 < α) (hα1 : α ≤ 1) (hαβ : α < β)
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    IsNoise μ (history X hX) (noise X (nonlinearDrift α β X)) Sig where
  measurable := (h.isDrift hm).measurable_noise
  condExp_eq_zero := (h.isDrift hm).condExp_noise hm
  exists_moment := (h.isDrift hm).exists_integral_noise_rpow_le hm
  tendsto_cov i j := by
    obtain ⟨C, -, hC⟩ := hm.exists_integral_nonlinearDrift_sq_le hX hα hα1 β
    have h1 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (2 * α - 2 * β)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (y := 2 * β - 2 * α) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_sub] using h2.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine le_trans ?_ (hC n hn).2
    refine integral_mono_ae ((integrable_condExp.sub (integrable_const _)).abs) (hC n hn).1 ?_
    filter_upwards [h.condExp_noise_mul hm hn i j] with ω hω
    have h3 := PiLp.norm_apply_le (nonlinearDrift α β X n ω) i
    have h4 := PiLp.norm_apply_le (nonlinearDrift α β X n ω) j
    rw [Real.norm_eq_abs] at h3 h4
    rw [hω, sub_sub_cancel_left, abs_neg, abs_mul, sq]
    exact mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)

/-- The Doob decomposition `S_n = (U_1 + ⋯ + U_n) + ∑_{k < n} D_k`. -/
theorem walk_eq_sum_noise_add (X D : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    walk X n ω = ∑ k ∈ Finset.Icc 1 n, noise X D k ω + ∑ k ∈ Finset.range n, D k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ,
      noise_succ]
    abel

/-! ### The drift is negligible -/

/-- Equation (7) of the manuscript: `‖H(S_n)‖ / n^β ≤ C n^(α/2 - β + αε)` almost surely, by
Lemma 2.1. -/
theorem NonlinearAssumption.ae_norm_drift_le (hα : 0 < α) (hα1 : α < 1) (hcrit : α < 2 * β - 1)
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) {ε : ℝ}
    (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖nonlinearDrift α β X n ω‖ ≤ C * (n : ℝ) ^ (α / 2 - β + α * ε) := by
  filter_upwards [h.ae_norm_walk_le_above hα hα1 hcrit hm hε] with ω ⟨C, hC0, hC⟩
  refine ⟨C ^ α, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_nonlinearDrift hα]
  calc ((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ α
      ≤ ((n : ℝ) ^ β)⁻¹ * (C * (n : ℝ) ^ (1 / 2 + ε)) ^ α := by
        gcongr
        exact hC n hn
    _ = C ^ α * ((n : ℝ) ^ (-β) * (n : ℝ) ^ ((1 / 2 + ε) * α)) := by
        rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hn0.le, Real.rpow_neg hn0.le]
        ring
    _ = C ^ α * (n : ℝ) ^ (α / 2 - β + α * ε) := by
        rw [← Real.rpow_add hn0]
        ring_nf

/-- The sum of the drift terms in equation (8) of the manuscript: if `‖D_k‖ ≤ C k^s` for all `k ≥ 1`
and `-1 < s < -1/2`, then `‖∑_{k < n} D_k‖ ≤ C ∑_{k ≤ n} k^s = o(√n)`. -/
theorem tendsto_sum_drift_div_sqrt {D : ℕ → Vec d} (hD0 : D 0 = 0) {C s : ℝ} (hC0 : 0 ≤ C)
    (hs1 : -1 < s) (hs2 : s < -(1 / 2)) (hD : ∀ k : ℕ, 1 ≤ k → ‖D k‖ ≤ C * (k : ℝ) ^ s) :
    Tendsto (fun n : ℕ ↦ (√n)⁻¹ • ∑ k ∈ Finset.range n, D k) atTop (𝓝 0) := by
  have h1s : 0 < 1 + s := by linarith
  have h1 : Tendsto (fun n : ℕ ↦ C / (1 + s) * (n : ℝ) ^ (s + 1 / 2)) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_neg_atTop (y := -(s + 1 / 2)) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa using h2.const_mul (C / (1 + s))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ‖∑ k ∈ Finset.range n, D k‖ ≤ C * ((n : ℝ) ^ (1 + s) / (1 + s)) := by
    calc ‖∑ k ∈ Finset.range n, D k‖ ≤ ∑ k ∈ Finset.range n, ‖D k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖D k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 n.le_succ)
            fun _ _ _ ↦ norm_nonneg _
      _ = ∑ k ∈ Finset.Icc 1 n, ‖D k‖ := by
          rw [Finset.sum_range_succ', hD0, norm_zero, add_zero, sum_Icc_one_eq_sum_range]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, C * (k : ℝ) ^ s :=
          Finset.sum_le_sum fun k hk ↦ hD k (Finset.mem_Icc.1 hk).1
      _ ≤ C * ((n : ℝ) ^ (1 + s) / (1 + s)) := by
          have h4 := sum_rpow_neg_le (s := -s) (by linarith) (by linarith) n
          rw [neg_neg, sub_neg_eq_add] at h4
          rw [← Finset.mul_sum]
          gcongr
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (√(n : ℝ))⁻¹ * ‖∑ k ∈ Finset.range n, D k‖
      ≤ (√(n : ℝ))⁻¹ * (C * ((n : ℝ) ^ (1 + s) / (1 + s))) := by gcongr
    _ = C / (1 + s) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 + s)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
        ring
    _ = C / (1 + s) * (n : ℝ) ^ (s + 1 / 2) := by
        rw [← Real.rpow_add hn0]
        ring_nf

/-! ### The conditional covariance matrices -/

/-- `∑_{k ≤ n} 𝔼[U_k U_kᵀ | ℱ_{k-1}] = n Sig + o(n)` almost surely. The conditional covariance
matrix of `U_{k+1}` is `Sig + δ_k` with `δ_k = - D_k D_kᵀ`, and `∑_k ‖δ_k‖ < ∞` by Lemma 2.1. -/
theorem NonlinearAssumption.ae_tendsto_sum_condExp_noise_mul (hα : 0 < α) (hα1 : α < 1)
    (hcrit : α < 2 * β - 1) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) (i j : Fin d) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (μ[fun ω ↦ noise X (nonlinearDrift α β X) (k + 1) ω i *
        noise X (nonlinearDrift α β X) (k + 1) ω j | history X hX k]) ω) atTop
          (𝓝 (Sig i j)) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k ≥ 1, (μ[fun ω ↦ noise X (nonlinearDrift α β X) (k + 1) ω i *
      noise X (nonlinearDrift α β X) (k + 1) ω j | history X hX k]) ω =
        Sig i j - nonlinearDrift α β X k ω i * nonlinearDrift α β X k ω j := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : 1 ≤ k
    · exact (h.condExp_noise_mul hm hk i j).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun ω h2 ↦ absurd h2 hk
  have hε : 0 < (2 * β - 1 - α) / (4 * α) := div_pos (by linarith) (by linarith)
  have hs : α / 2 - β + α * ((2 * β - 1 - α) / (4 * α)) < -(1 / 2) := by
    rw [mul_div_assoc', mul_comm 4 α, mul_div_mul_left _ _ hα.ne']
    linarith
  filter_upwards [h1, h.ae_norm_drift_le hα hα1 hcrit hm hε] with ω hω ⟨C, hC0, hC⟩
  generalize α / 2 - β + α * ((2 * β - 1 - α) / (4 * α)) = s at hs hC
  -- the entries of `δ_k`
  have h2 : Summable fun k ↦ (μ[fun ω ↦ noise X (nonlinearDrift α β X) (k + 1) ω i *
      noise X (nonlinearDrift α β X) (k + 1) ω j | history X hX k]) ω - Sig i j := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ C ^ 2 * (k : ℝ) ^ (2 * s))
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hω k hk, sub_sub_cancel_left, norm_neg, norm_mul]
    calc ‖nonlinearDrift α β X k ω i‖ * ‖nonlinearDrift α β X k ω j‖
        ≤ ‖nonlinearDrift α β X k ω‖ * ‖nonlinearDrift α β X k ω‖ := by
          gcongr <;> exact PiLp.norm_apply_le _ _
      _ ≤ (C * (k : ℝ) ^ s) * (C * (k : ℝ) ^ s) := by
          gcongr <;> exact hC k hk
      _ = C ^ 2 * (k : ℝ) ^ (2 * s) := by
          rw [two_mul, Real.rpow_add hk0]
          ring
  have h3 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul h2.hasSum.tendsto_sum_nat
  rw [zero_mul] at h3
  have h4 := h3.const_add (Sig i j)
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hn0, add_sub_cancel]

/-- **Theorem 1.1(a).** Let `0 < α ≤ β ≤ 1` and `α < 2β - 1`. Then `S_n / √n` converges in
distribution to `N(0, Sig)`. -/
theorem tendstoInDistribution_above_critical (hα : 0 < α) (_hαβ : α ≤ β) (hβ : β ≤ 1)
    (hcrit : α < 2 * β - 1) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 Sig) := by
  have hα1 : α < 1 := by linarith
  have hαβ' : α < β := by linarith
  set D := nonlinearDrift α β X with hD
  -- the martingale part
  have hM := (h.isNoise hα hα1.le hαβ' hm).tendstoInDistribution_inv_sqrt_smul_sum h.posDef
    (h.ae_tendsto_sum_condExp_noise_mul hα hα1 hcrit hm)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hM ?_
    fun n ↦ (Measurable.const_smul (M := ℝ) (measurable_walk hX n) _).aemeasurable
  -- the drift part, equation (8)
  have hfun : ((fun (n : ℕ) ω ↦ (√n)⁻¹ • walk X n ω) - fun (n : ℕ) ω ↦
      (√n)⁻¹ • ∑ k ∈ Finset.Icc 1 n, noise X D k ω) =
        fun (n : ℕ) ω ↦ (√n)⁻¹ • ∑ k ∈ Finset.range n, D k ω := by
    funext n ω
    rw [Pi.sub_apply, Pi.sub_apply, ← smul_sub, walk_eq_sum_noise_add X D n ω, add_sub_cancel_left]
  have hDm : ∀ k, Measurable (D k) := fun k ↦
    ((h.isDrift hm).measurable k).mono ((history X hX).le k) le_rfl
  rw [hfun]
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (Measurable.const_smul (M := ℝ)
    (Finset.measurable_fun_sum _ fun k _ ↦ hDm k) _).aestronglyMeasurable) ?_
  have hε : 0 < (2 * β - 1 - α) / (4 * α) := div_pos (by linarith) (by linarith)
  have hs : α / 2 - β + α * ((2 * β - 1 - α) / (4 * α)) = (α - 2 * β - 1) / 4 := by
    rw [mul_div_assoc', mul_comm 4 α, mul_div_mul_left _ _ hα.ne']
    ring
  filter_upwards [h.ae_norm_drift_le hα hα1 hcrit hm hε] with ω ⟨C, hC0, hC⟩
  rw [hs] at hC
  exact tendsto_sum_drift_div_sqrt (by simp [hD, nonlinearDrift]) hC0 (by linarith) (by linarith) hC

end RWSD
