module

public import RWSD.Linear.Series
public import Mathlib.Probability.Moments.Variance

/-! # Non-degeneracy of the limit in the supercritical case

Let `M` be the limit in `L²` of the martingale `M_n = ∑_{k ≤ n} Φ(k)⁻¹ U_k`. We show that
`𝔼[⟪u, M⟫] = 0` and `𝔼[⟪u, M⟫²] > 0` for every vector `u ≠ 0`. Since the martingale differences are
orthogonal, `𝔼[⟪u, M_n⟫²] ≥ 𝔼[⟪u, Φ(k)⁻¹ U_k⟫²]` for all `n ≥ k`, and the right side is positive for
large `k`, because the covariance matrices of `U_k` converge to the positive definite matrix `Sig`.
-/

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

/-- For large `k` the covariance matrix of `U_k` is bounded from below. -/
theorem IsNoise.exists_eventually_le_integral_inner_sq [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d} (h : IsNoise μ ℱ U Sig) (hSig : Sig.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ w : Vec d, c * ‖w‖ ^ 2 ≤ ∫ ω, ⟪w, U (k + 1) ω⟫ ^ 2 ∂μ := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_le_inner_mulVec hSig
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [h.tendsto_sum_cov.eventually (gt_mem_nhds (half_pos hc))] with k hk w
  set e : Fin d × Fin d → ℝ := fun q ↦ ∫ ω,
    |(μ[fun ω ↦ U (k + 1) ω q.1 * U (k + 1) ω q.2 | ℱ k]) ω - Sig q.1 q.2| ∂μ with he
  have hint : ∀ q : Fin d × Fin d, Integrable (fun ω ↦ U (k + 1) ω q.1 * U (k + 1) ω q.2) μ :=
    fun q ↦ h.integrable_mul (k + 1) q.1 q.2
  -- the covariance matrix of `U_{k+1}` is close to `Sig`
  have h1 : ∀ q : Fin d × Fin d, |∫ ω, U (k + 1) ω q.1 * U (k + 1) ω q.2 ∂μ - Sig q.1 q.2| ≤ e q :=
    fun q ↦ by
      have h2 : ∫ ω, U (k + 1) ω q.1 * U (k + 1) ω q.2 ∂μ - Sig q.1 q.2 = ∫ ω,
          ((μ[fun ω ↦ U (k + 1) ω q.1 * U (k + 1) ω q.2 | ℱ k]) ω - Sig q.1 q.2) ∂μ := by
        rw [integral_sub integrable_condExp (integrable_const _), integral_condExp (ℱ.le k),
          integral_const, probReal_univ, one_smul]
      rw [h2]
      exact abs_integral_le_integral_abs
  have h2 : ∫ ω, ⟪w, U (k + 1) ω⟫ ^ 2 ∂μ =
      ∑ q : Fin d × Fin d, w q.1 * w q.2 * ∫ ω, U (k + 1) ω q.1 * U (k + 1) ω q.2 ∂μ := by
    have h3 : ∀ ω, ⟪w, U (k + 1) ω⟫ ^ 2 =
        ∑ q : Fin d × Fin d, w q.1 * w q.2 * (U (k + 1) ω q.1 * U (k + 1) ω q.2) := fun ω ↦ by
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp only [h3]
    rw [integral_finsetSum _ fun q _ ↦ (hint q).const_mul _]
    exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
  have h3 : |∫ ω, ⟪w, U (k + 1) ω⟫ ^ 2 ∂μ - ⟪w, mulVec Sig w⟫| ≤ ‖w‖ ^ 2 * ∑ q, e q := by
    rw [h2, inner_mulVec_self_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_mul]
    have h4 : |w q.1| ≤ ‖w‖ := PiLp.norm_apply_le w q.1
    have h5 : |w q.2| ≤ ‖w‖ := PiLp.norm_apply_le w q.2
    calc |w q.1| * |w q.2| * |∫ ω, U (k + 1) ω q.1 * U (k + 1) ω q.2 ∂μ - Sig q.1 q.2|
        ≤ ‖w‖ * ‖w‖ * e q := by
          gcongr
          exact h1 q
      _ = ‖w‖ ^ 2 * e q := by ring
  have h4 : ‖w‖ ^ 2 * ∑ q, e q ≤ ‖w‖ ^ 2 * (c / 2) := by gcongr
  have h5 := hcw w
  have h6 := (abs_le.1 h3).1
  nlinarith

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)}
  {A : Matrix (Fin d) (Fin d) ℝ}

/-- `𝔼[⟪u, M⟫] = 0`. -/
theorem integral_inner_eq_zero_of_tendsto (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {M : Ω → Vec d} (hM2 : MemLp M 2 μ)
    (hM : Tendsto (fun n ↦ ∫ ω, ‖linearMartingale A A 1 X n ω - M ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (u : Vec d) : ∫ ω, ⟪u, M ω⟫ ∂μ = 0 := by
  have hD := h.isDrift hm
  have hMn : ∀ n, MemLp (linearMartingale A A 1 X n) 2 μ := fun n ↦
    memLp_two_sum_mulVec (hD.memLp_two_noise hm) _ _
  have hzero : ∀ n, ∫ ω, ⟪u, linearMartingale A A 1 X n ω⟫ ∂μ = 0 := fun n ↦ by
    have hdiff := (hD.isMartingaleDiff_mulVec hm fun k ↦ (Phi A k)⁻¹ * 1).inner_left u
    simp only [linearMartingale, inner_sum]
    rw [integral_finsetSum _ fun k _ ↦ (hdiff.memLp_two k).integrable one_le_two]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
    rw [← integral_condExp ((history X hX).le i), integral_congr_ae (hdiff.condExp_eq_zero i)]
    simp
  -- the difference is bounded by the distance in `L²`
  have hle : ∀ n, |∫ ω, ⟪u, M ω⟫ ∂μ| ^ 2 ≤
      ‖u‖ ^ 2 * ∫ ω, ‖linearMartingale A A 1 X n ω - M ω‖ ^ 2 ∂μ := fun n ↦ by
    have i1 : MemLp (fun ω ↦ ⟪u, linearMartingale A A 1 X n ω - M ω⟫) 2 μ :=
      (innerSL ℝ u).comp_memLp' ((hMn n).sub hM2)
    have h1 : ∫ ω, ⟪u, M ω⟫ ∂μ = -∫ ω, ⟪u, linearMartingale A A 1 X n ω - M ω⟫ ∂μ := by
      have i2 : Integrable (fun ω ↦ ⟪u, linearMartingale A A 1 X n ω⟫) μ :=
        ((innerSL ℝ u).comp_memLp' (hMn n)).integrable one_le_two
      have i3 : Integrable (fun ω ↦ ⟪u, M ω⟫) μ :=
        ((innerSL ℝ u).comp_memLp' hM2).integrable one_le_two
      simp only [inner_sub_right]
      rw [integral_sub i2 i3, hzero n]
      ring
    have h2 := variance_nonneg (fun ω ↦ ⟪u, linearMartingale A A 1 X n ω - M ω⟫) μ
    rw [variance_eq_sub i1] at h2
    rw [h1, abs_neg, sq_abs]
    calc (∫ ω, ⟪u, linearMartingale A A 1 X n ω - M ω⟫ ∂μ) ^ 2
        ≤ ∫ ω, ⟪u, linearMartingale A A 1 X n ω - M ω⟫ ^ 2 ∂μ := by
          simp only [Pi.pow_apply] at h2
          linarith
      _ ≤ ∫ ω, ‖u‖ ^ 2 * ‖linearMartingale A A 1 X n ω - M ω‖ ^ 2 ∂μ := by
          refine integral_mono i1.integrable_sq
            ((((hMn n).sub hM2).integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
          have h3 := abs_real_inner_le_norm u (linearMartingale A A 1 X n ω - M ω)
          have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rwa [sq_abs, mul_pow] at h4
      _ = _ := integral_const_mul _ _
  have h1 : |∫ ω, ⟪u, M ω⟫ ∂μ| ^ 2 ≤ 0 := by
    have h2 := hM.const_mul (‖u‖ ^ 2)
    rw [mul_zero] at h2
    exact ge_of_tendsto h2 (Eventually.of_forall hle)
  exact abs_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (by positivity)))

/-- `𝔼[⟪u, M⟫²] > 0` for `u ≠ 0`. -/
theorem integral_inner_sq_pos_of_tendsto (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {M : Ω → Vec d} (hM2 : MemLp M 2 μ)
    (hM : Tendsto (fun n ↦ ∫ ω, ‖linearMartingale A A 1 X n ω - M ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    {u : Vec d} (hu : u ≠ 0) : 0 < ∫ ω, ⟪u, M ω⟫ ^ 2 ∂μ := by
  have hD := h.isDrift hm
  have hMn : ∀ n, MemLp (linearMartingale A A 1 X n) 2 μ := fun n ↦
    memLp_two_sum_mulVec (hD.memLp_two_noise hm) _ _
  have huM : MemLp (fun ω ↦ ⟪u, M ω⟫) 2 μ := (innerSL ℝ u).comp_memLp' hM2
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have h1 : ∀ᵐ ω ∂μ, ⟪u, M ω⟫ = 0 := by
    have h2 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) huM.integrable_sq).1 h0.symm
    filter_upwards [h2] with ω hω
    exact pow_eq_zero_iff two_ne_zero |>.1 hω
  -- a lower bound for the second moments of the martingale
  obtain ⟨c, hc, hck⟩ := (h.isNoise hm).exists_eventually_le_integral_inner_sq h.posDef
  obtain ⟨k, hk⟩ := hck.exists
  set w : Vec d := mulVec ((Phi A (k + 1))⁻¹ * 1).transpose u with hw
  have hw0 : w ≠ 0 := fun h2 ↦ hu (by
    have h3 : (Phi A (k + 1)).transpose * ((Phi A (k + 1))⁻¹ * 1).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_Phi h.pos_re (k + 1))), Matrix.transpose_one]
    have h4 : mulVec (Phi A (k + 1)).transpose w = u := by
      rw [hw, mulVec_mulVec, h3, one_mulVec]
    rw [← h4, h2, mulVec_zero])
  have hinner : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (x : Vec d),
      ⟪u, mulVec B x⟫ = ⟪mulVec B.transpose u, x⟫ := fun B x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [mulVec_ofLp, star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hdiff := (hD.isMartingaleDiff_mulVec hm fun k ↦ (Phi A k)⁻¹ * 1).inner_left u
  have hlow : ∀ n ≥ k + 1, c * ‖w‖ ^ 2 ≤ ∫ ω, ⟪u, linearMartingale A A 1 X n ω⟫ ^ 2 ∂μ := by
    intro n hn
    have h2 := hdiff.integral_norm_sq_sum 0 n
    rw [zero_add] at h2
    have h3 : ∀ ω, ⟪u, linearMartingale A A 1 X n ω⟫ ^ 2 = ‖∑ k ∈ Finset.Ico 1 (n + 1),
        ⟪u, mulVec ((Phi A k)⁻¹ * 1) (noise X (linearDrift A X) k ω)⟫‖ ^ 2 := fun ω ↦ by
      rw [linearMartingale, inner_sum, Real.norm_eq_abs, sq_abs]
      rfl
    simp only [h3]
    rw [h2]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ∫ ω, ‖⟪u, mulVec ((Phi A k)⁻¹ * 1)
      (noise X (linearDrift A X) k ω)⟫‖ ^ 2 ∂μ) (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
        (Finset.mem_Ico.2 ⟨Nat.le_add_left 1 k, Nat.lt_succ_of_le hn⟩))
    simp only [hinner, Real.norm_eq_abs, sq_abs]
    exact hk w
  -- the second moments of the martingale tend to zero
  have hup : ∀ n, ∫ ω, ⟪u, linearMartingale A A 1 X n ω⟫ ^ 2 ∂μ ≤
      ‖u‖ ^ 2 * ∫ ω, ‖linearMartingale A A 1 X n ω - M ω‖ ^ 2 ∂μ := fun n ↦ by
    rw [← integral_const_mul]
    refine integral_mono_ae ((innerSL ℝ u).comp_memLp' (hMn n)).integrable_sq
      ((((hMn n).sub hM2).integrable_norm_pow two_ne_zero).const_mul _) ?_
    filter_upwards [h1] with ω hω
    have h2 : ⟪u, linearMartingale A A 1 X n ω⟫ = ⟪u, linearMartingale A A 1 X n ω - M ω⟫ := by
      rw [inner_sub_right, hω, sub_zero]
    have h3 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm u (linearMartingale A A 1 X n ω - M ω)) 2
    rw [sq_abs, mul_pow, ← h2] at h3
    exact h3
  have h2 := hM.const_mul (‖u‖ ^ 2)
  rw [mul_zero] at h2
  have h3 : c * ‖w‖ ^ 2 ≤ 0 := ge_of_tendsto h2
    ((eventually_ge_atTop (k + 1)).mono fun n hn ↦ (hlow n hn).trans (hup n))
  have h4 : 0 < c * ‖w‖ ^ 2 := by
    have := norm_pos_iff.2 hw0
    positivity
  linarith

end RWSD
