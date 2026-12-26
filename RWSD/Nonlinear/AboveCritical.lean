module

public import RWSD.Nonlinear.Growth
public import RWSD.Probability.WeightedArray
public import Mathlib.Algebra.Order.Chebyshev

/-! # Theorem 1.1(a): above the critical line

Let `0 < α ≤ β ≤ 1` and `α < 2β - 1`. We write `S_n = M_n + ∑_{k < n} D_k`, where
`D_k = H(S_k) / k^β` is the conditional drift and `M_n = U_1 + ⋯ + U_n` is a martingale. By Lemma
2.1 the sum of the drift terms is of a smaller order than `√n`, and `M_n / √n` converges in
distribution to `N(0, Sig)` by the martingale central limit theorem. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α β : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### Second moments of the walk -/

/-- `sup_{n ≥ 1} 𝔼[‖X_n‖²] < ∞`. -/
theorem MomentAssumption.exists_integral_sq_le (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∫ ω, ‖X n ω‖ ^ 2 ∂μ ≤ K := by
  obtain ⟨p, hp, -, K, hK⟩ := hm.exists_eLpNorm_le
  refine ⟨(K : ℝ) ^ 2, by positivity, fun n hn ↦ ?_⟩
  have h2 := hm.memLp_two hX hn
  have h1 : eLpNorm (X n) 2 μ ≤ K :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp.le (hX n).aestronglyMeasurable).trans (hK n hn)
  have h3 := h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have h0 : 0 ≤ ∫ ω, ‖X n ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h3
  rw [h3, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff K.coe_nonneg] at h1
  calc ∫ ω, ‖X n ω‖ ^ 2 ∂μ = ((∫ ω, ‖X n ω‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_mul h0, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
    _ ≤ (K : ℝ) ^ 2 := by gcongr

/-- `𝔼[‖S_n‖²] ≤ K n²`. -/
theorem MomentAssumption.exists_integral_walk_sq_le (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∫ ω, ‖walk X n ω‖ ^ 2 ∂μ ≤ K * (n : ℝ) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hm.exists_integral_sq_le hX
  refine ⟨K, hK0, fun n ↦ ?_⟩
  have hi : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ ‖X k ω‖ ^ 2) μ := fun k hk ↦
    (hm.memLp_two hX (Finset.mem_Icc.1 hk).1).integrable_norm_pow two_ne_zero
  calc ∫ ω, ‖walk X n ω‖ ^ 2 ∂μ ≤ ∫ ω, (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ‖X k ω‖ ^ 2 ∂μ := by
        refine integral_mono ((hm.memLp_two_walk hX n).integrable_norm_pow two_ne_zero)
          ((integrable_finsetSum _ hi).const_mul _) fun ω ↦ ?_
        have h1 : ‖walk X n ω‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖X k ω‖ := norm_sum_le _ _
        have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 n) (f := fun k ↦ ‖X k ω‖)
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    _ = (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ∫ ω, ‖X k ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ hi]
    _ ≤ (n : ℝ) * ∑ _k ∈ Finset.Icc 1 n, K := by
        gcongr with k hk
        exact hK k (Finset.mem_Icc.1 hk).1
    _ = K * (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-! ### The martingale differences -/

/-- `𝔼[‖D_n‖²] ≤ C n^(2α - 2β)` for `n ≥ 1`. -/
theorem MomentAssumption.exists_integral_nonlinearDrift_sq_le (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) (hα : 0 < α) (hα1 : α ≤ 1) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ ‖nonlinearDrift α β X n ω‖ ^ 2) μ ∧
      ∫ ω, ‖nonlinearDrift α β X n ω‖ ^ 2 ∂μ ≤ C * (n : ℝ) ^ (2 * α - 2 * β) := by
  obtain ⟨K, hK0, hK⟩ := hm.exists_integral_walk_sq_le hX
  refine ⟨K + 1, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hSi := (hm.memLp_two_walk hX n).integrable_norm_pow two_ne_zero
  -- `w^(2α) ≤ n^(2α-2) w² + n^(2α)`
  have hle : ∀ ω, ‖nonlinearDrift α β X n ω‖ ^ 2 ≤ (n : ℝ) ^ (-(2 * β)) *
      ((n : ℝ) ^ (2 * α - 2) * ‖walk X n ω‖ ^ 2 + (n : ℝ) ^ (2 * α)) := by
    intro ω
    have h1 : ‖nonlinearDrift α β X n ω‖ ^ 2 =
        (n : ℝ) ^ (-(2 * β)) * ‖walk X n ω‖ ^ (2 * α) := by
      rw [norm_nonlinearDrift hα, mul_pow, ← Real.rpow_neg hn0.le, ← Real.rpow_two,
        ← Real.rpow_mul hn0.le, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      ring_nf
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total ‖walk X n ω‖ n with h2 | h2
    · have h3 : ‖walk X n ω‖ ^ (2 * α) ≤ (n : ℝ) ^ (2 * α) :=
        Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)
      have h4 : 0 ≤ (n : ℝ) ^ (2 * α - 2) * ‖walk X n ω‖ ^ 2 := by positivity
      linarith
    · have h3 : 0 < ‖walk X n ω‖ := hn0.trans_le h2
      have h4 : ‖walk X n ω‖ ^ (2 * α) = ‖walk X n ω‖ ^ (2 * α - 2) * ‖walk X n ω‖ ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add h3]
        ring_nf
      have h5 : ‖walk X n ω‖ ^ (2 * α - 2) ≤ (n : ℝ) ^ (2 * α - 2) :=
        Real.rpow_le_rpow_of_nonpos hn0 h2 (by linarith)
      have h6 : 0 ≤ (n : ℝ) ^ (2 * α) := by positivity
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖walk X n ω‖)]
  have hdm : Measurable (nonlinearDrift α β X n) :=
    Measurable.const_smul (M := ℝ) ((measurable_driftField α).comp (measurable_walk hX n)) _
  have hbi : Integrable (fun ω ↦ (n : ℝ) ^ (-(2 * β)) *
      ((n : ℝ) ^ (2 * α - 2) * ‖walk X n ω‖ ^ 2 + (n : ℝ) ^ (2 * α))) μ :=
    ((hSi.const_mul _).add (integrable_const _)).const_mul _
  have hi : Integrable (fun ω ↦ ‖nonlinearDrift α β X n ω‖ ^ 2) μ :=
    hbi.mono' (hdm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle ω)
  refine ⟨hi, (integral_mono hi hbi hle).trans ?_⟩
  rw [integral_const_mul, integral_add (hSi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  calc (n : ℝ) ^ (-(2 * β)) * ((n : ℝ) ^ (2 * α - 2) * ∫ ω, ‖walk X n ω‖ ^ 2 ∂μ + (n : ℝ) ^ (2 * α))
      ≤ (n : ℝ) ^ (-(2 * β)) * ((n : ℝ) ^ (2 * α - 2) * (K * (n : ℝ) ^ 2) + (n : ℝ) ^ (2 * α)) := by
        gcongr
        exact hK n
    _ = (K + 1) * ((n : ℝ) ^ (-(2 * β)) * (n : ℝ) ^ (2 * α)) := by
        have h1 : (n : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_two, ← Real.rpow_add hn0]
          ring_nf
        calc _ = (n : ℝ) ^ (-(2 * β)) * (K * ((n : ℝ) ^ (2 * α - 2) * (n : ℝ) ^ 2)
              + (n : ℝ) ^ (2 * α)) := by ring
          _ = _ := by rw [h1]; ring
    _ = (K + 1) * (n : ℝ) ^ (2 * α - 2 * β) := by
        rw [← Real.rpow_add hn0]
        ring_nf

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

/-- `∑_{i < n} 1 / √(i+1) ≤ 2 √n`. -/
theorem sum_inv_sqrt_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    have h5 : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
        2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt (n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
    push_cast
    linarith

/-- If `√k D_k → 0`, then `(∑_{k < n} D_k) / √n → 0`. -/
theorem tendsto_sum_drift_div_sqrt {D : ℕ → Vec d} (hD0 : D 0 = 0)
    (hD : Tendsto (fun k : ℕ ↦ Real.sqrt k * ‖D k‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, D k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun i : ℕ ↦ Real.sqrt ((i : ℝ) + 1) * ‖D (i + 1)‖) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 hD).congr fun i ↦ ?_
    push_cast
    rfl
  have hb : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h1 := tendsto_sum_mul_of_null (r := fun n ↦ n)
    (w := fun n i ↦ (Real.sqrt n)⁻¹ * (Real.sqrt ((i : ℝ) + 1))⁻¹) (b := fun n ↦ (Real.sqrt n)⁻¹)
    (e := fun i ↦ Real.sqrt ((i : ℝ) + 1) * ‖D (i + 1)‖) (C := 2)
    (fun n i _ ↦ by positivity) hb (fun n i _ ↦ ?_) (fun n ↦ ?_) (fun i ↦ by positivity) he
  · refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖∑ k ∈ Finset.range n, D k‖ ≤ ∑ i ∈ Finset.range n, ‖D (i + 1)‖ := by
      calc ‖∑ k ∈ Finset.range n, D k‖ ≤ ∑ k ∈ Finset.range n, ‖D k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), ‖D k‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 n.le_succ)
              fun _ _ _ ↦ norm_nonneg _
        _ = ∑ i ∈ Finset.range n, ‖D (i + 1)‖ := by
            rw [Finset.sum_range_succ', hD0, norm_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h3 : Real.sqrt ((i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  · refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
    rw [Real.one_le_sqrt]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      calc (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (Real.sqrt ((i : ℝ) + 1))⁻¹
          ≤ (Real.sqrt n)⁻¹ * (2 * Real.sqrt n) := by
            gcongr
            exact sum_inv_sqrt_le n
        _ = 2 := by field_simp

/-- **Theorem 1.1(a).** Let `0 < α ≤ β ≤ 1` and `α < 2β - 1`. Then `S_n / √n` converges in
distribution to `N(0, Sig)`. -/
theorem tendstoInDistribution_above_critical (hα : 0 < α) (_hαβ : α ≤ β) (hβ : β ≤ 1)
    (hcrit : α < 2 * β - 1) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 Sig) := by
  have hα1 : α < 1 := by linarith
  have hαβ' : α < β := by linarith
  set D := nonlinearDrift α β X with hD
  have hnoise := h.isNoise hα hα1.le hαβ' hm
  -- the martingale part
  have hM : TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ k ∈ Finset.Icc 1 n,
      mulVec ((Real.sqrt n)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) (noise X D k ω)) atTop id
      (fun _ ↦ μ) (multivariateGaussian 0 Sig) := by
    have hnorm : ∀ n : ℕ, ‖(Real.sqrt n)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        (Real.sqrt n)⁻¹ := fun n ↦ by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖mulVec (1 : Matrix (Fin d) (Fin d) ℝ) x‖ ≤ 1 * ‖x‖
      rw [one_mulVec, one_mul]
    refine hnoise.tendstoInDistribution_sum (r := fun n ↦ n) (b := fun n ↦ (Real.sqrt n)⁻¹)
      (B := fun n _ ↦ (Real.sqrt n)⁻¹ • 1)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      (fun n k _ ↦ hnorm n) (C := 1) (fun n ↦ ?_) h.posDef.posSemidef ?_
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        calc (n : ℝ) * ‖(Real.sqrt n)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2
            ≤ (n : ℝ) * (Real.sqrt n)⁻¹ ^ 2 := by
              gcongr
              exact hnorm n
          _ = 1 := by
              rw [inv_pow, Real.sq_sqrt hn0.le, mul_inv_cancel₀ hn0.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_inv, Real.mul_self_sqrt hn0.le,
        mul_inv_cancel₀ hn0.ne', one_smul]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hM ?_
    fun n ↦ (Measurable.const_smul (M := ℝ) (measurable_walk hX n) _).aemeasurable
  -- the drift part
  have hdiff : ∀ (n : ℕ) ω, (Real.sqrt n)⁻¹ • walk X n ω - ∑ k ∈ Finset.Icc 1 n,
      mulVec ((Real.sqrt n)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) (noise X D k ω) =
      (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, D k ω := fun n ω ↦ by
    simp only [smul_mulVec, one_mulVec]
    rw [← Finset.smul_sum, ← smul_sub, walk_eq_sum_noise_add X D n ω, add_sub_cancel_left]
  have hDm : ∀ k, Measurable (D k) := fun k ↦
    ((h.isDrift hm).measurable k).mono ((history X hX).le k) le_rfl
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, D k ω) atTop
      (𝓝 0) := by
    have hε : 0 < (2 * β - 1 - α) / (4 * α) := div_pos (by linarith) (by linarith)
    filter_upwards [h.ae_norm_walk_le_above hα hα1 hcrit hm hε] with ω ⟨C, hC0, hC⟩
    refine tendsto_sum_drift_div_sqrt (by simp [hD, nonlinearDrift]) ?_
    have h1 : Tendsto (fun n : ℕ ↦ C ^ α * (n : ℝ) ^ (-((2 * β - 1 - α) / 4))) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (y := (2 * β - 1 - α) / 4) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa using h2.const_mul (C ^ α)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hD, norm_nonlinearDrift hα]
    calc Real.sqrt n * (((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ α)
        ≤ Real.sqrt n * (((n : ℝ) ^ β)⁻¹ *
            (C * (n : ℝ) ^ (1 / 2 + (2 * β - 1 - α) / (4 * α))) ^ α) := by
          gcongr
          exact hC n hn
      _ = C ^ α * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-β) *
            (n : ℝ) ^ ((1 / 2 + (2 * β - 1 - α) / (4 * α)) * α)) := by
          rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow,
            Real.rpow_neg hn0.le]
          ring
      _ = C ^ α * (n : ℝ) ^ (-((2 * β - 1 - α) / 4)) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          field_simp
          ring
  have hfun : ((fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) - fun (n : ℕ) ω ↦
      ∑ k ∈ Finset.Icc 1 n, mulVec ((Real.sqrt n)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
        (noise X D k ω)) = fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, D k ω := by
    funext n ω
    exact hdiff n ω
  rw [hfun]
  exact tendstoInMeasure_of_tendsto_ae (fun n ↦ (Measurable.const_smul (M := ℝ)
    (Finset.measurable_fun_sum _ fun k _ ↦ hDm k) _).aestronglyMeasurable) hlim

end RWSD
