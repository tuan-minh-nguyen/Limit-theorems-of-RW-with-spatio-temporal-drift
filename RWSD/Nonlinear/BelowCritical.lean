module

public import RWSD.NonConvergence.Main
public import RWSD.Nonlinear.LimitPoints

/-! # Theorem 1.1(c): below the critical line

Let `0 < α ≤ β < 1`, `2β - 1 < α`, `γ = (1 - β) / (1 - α)` and `r = γ^(-1/(1-α))`. By Proposition
2.13 the norm of `G_n = n^(-γ) S_n` converges almost surely to `0` or to `r`. The non-convergence
theorem (Proposition A.2 of the manuscript), applied to the recursion

`G_{n+1} - G_n = F(G_n) / (n+1) + (n+1)^(-γ) (U_{n+1} + (n+1)^(γ-1) R_n)`,

shows that the limit `0` has probability zero. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α β γ : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- `k (k^(-γ))² ≤ 2^(2γ) ∑_{j=n+1}^{2n} (j^(-γ))²` for `k ≥ n + 1`, if `γ ≥ 1/2`. -/
theorem mul_rpow_sq_le_sum (hγ : 1 / 2 ≤ γ) {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) ^ (-γ)) ^ 2 ≤
      (2 : ℝ) ^ (2 * γ) * ∑ j ∈ Finset.Icc (n + 1) (2 * n), ((j : ℝ) ^ (-γ)) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ (-γ)) ^ 2 = x ^ (-(2 * γ)) := fun x hx ↦ by
    rw [← Real.rpow_two, ← Real.rpow_mul hx]
    ring_nf
  have h1 : (k : ℝ) * ((k : ℝ) ^ (-γ)) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * γ) := by
    calc (k : ℝ) * ((k : ℝ) ^ (-γ)) ^ 2 = (k : ℝ) ^ (1 - 2 * γ) := by
          rw [hsq _ hk0.le, sub_eq_add_neg, Real.rpow_add hk0, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 - 2 * γ) :=
          Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast (by omega : n ≤ k)) (by linarith)
  have h2 : (n : ℝ) * (2 * (n : ℝ)) ^ (-(2 * γ)) ≤
      ∑ j ∈ Finset.Icc (n + 1) (2 * n), ((j : ℝ) ^ (-γ)) ^ 2 := by
    have h3 : ∀ j ∈ Finset.Icc (n + 1) (2 * n), (2 * (n : ℝ)) ^ (-(2 * γ)) ≤
        ((j : ℝ) ^ (-γ)) ^ 2 := fun j hj ↦ by
      have hj' := Finset.mem_Icc.1 hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      rw [hsq _ hj0.le]
      exact Real.rpow_le_rpow_of_nonpos hj0 (by exact_mod_cast hj'.2) (by linarith)
    have h4 := Finset.card_nsmul_le_sum _ _ _ h3
    have h5 : (Finset.Icc (n + 1) (2 * n)).card = n := by
      rw [Nat.card_Icc]
      omega
    rwa [h5, nsmul_eq_mul] at h4
  calc (k : ℝ) * ((k : ℝ) ^ (-γ)) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * γ) := h1
    _ = (2 : ℝ) ^ (2 * γ) * ((n : ℝ) * (2 * (n : ℝ)) ^ (-(2 * γ))) := by
        rw [Real.mul_rpow two_pos.le hn0.le, sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
        have h3 : (2 : ℝ) ^ (2 * γ) * (2 : ℝ) ^ (-(2 * γ)) = 1 := by
          rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
        calc (n : ℝ) * (n : ℝ) ^ (-(2 * γ))
            = ((2 : ℝ) ^ (2 * γ) * (2 : ℝ) ^ (-(2 * γ))) * ((n : ℝ) * (n : ℝ) ^ (-(2 * γ))) := by
              rw [h3, one_mul]
          _ = _ := by ring
    _ ≤ _ := by gcongr

/-- If `‖x‖ < 1` and `γ ≤ 1`, then `⟪x, F(x)⟫ ≥ 0`. -/
theorem inner_rescaledField_nonneg (hα : 0 < α) (hα1 : α ≤ 1) (hγ1 : γ ≤ 1) {x : Vec d}
    (hx : ‖x‖ < 1) : 0 ≤ ⟪x, rescaledField α γ x⟫ := by
  rw [inner_rescaledField hα]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 : ‖x‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_ge h0 hx.le (by linarith)
  rw [Real.rpow_two] at h1
  nlinarith [sq_nonneg ‖x‖]

theorem continuous_rescaledField (hα : 0 < α) (γ : ℝ) :
    Continuous (rescaledField (d := d) α γ) := by
  unfold rescaledField
  exact (continuous_id.const_smul (-γ)).add (continuous_driftField hα)

/-- `‖D_n‖² ≤ ‖G_n‖^(2α)`, because `D_n = n^(γ-1) H(G_n)` and `γ ≤ 1`. -/
theorem norm_nonlinearDrift_sq_le (hα : 0 < α) (hγ : γ * (1 - α) = 1 - β) (hγ1 : γ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    ‖nonlinearDrift α β X n ω‖ ^ 2 ≤ (‖rescaled γ X n ω‖ ^ α) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_nonlinearDrift hα, norm_rescaled, Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
  gcongr
  · exact_mod_cast hn
  · nlinarith

/-- The event `{G_n → 0}` has probability zero. -/
theorem NonlinearAssumption.measure_tendsto_zero_eq_zero [NeZero d] (hα : 0 < α) (hα1 : α < 1)
    (hγ : γ * (1 - α) = 1 - β) (hγ1 : γ ≤ 1) (hγ2 : 1 / 2 < γ) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    μ {ω | Tendsto (fun n ↦ rescaled γ X n ω) atTop (𝓝 0)} = 0 := by
  have hγ0 : 0 < γ := by linarith
  have hD := h.isDrift hm
  have htr : 0 < Sig.trace := h.posDef.trace_pos
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ (-γ)) ^ 2 = x ^ (-(2 * γ)) := fun x hx ↦ by
    rw [← Real.rpow_two, ← Real.rpow_mul hx]
    ring_nf
  have hsum : Summable fun k : ℕ ↦ ((k : ℝ) ^ (-γ)) ^ 2 :=
    (Real.summable_nat_rpow.2 (by linarith : -(2 * γ) < -1)).congr fun k ↦
      (hsq _ (Nat.cast_nonneg k)).symm
  set G := rescaled γ X with hG
  set Γ : Set Ω := {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)} with hΓ
  -- the rescaled remainders
  set r : ℕ → Ω → Vec d := fun n ω ↦
    Nat.casesOn n 0 fun k ↦ ((k : ℝ) + 1) ^ (γ - 1) • remainder α γ k (G k ω) with hr
  have hGm : ∀ n, Measurable[history X hX n] (G n) := measurable_rescaled_history hX γ
  have hrm : ∀ n, Measurable[history X hX n] (r n) := fun n ↦ by
    cases n with
    | zero => exact measurable_const
    | succ k =>
      exact Measurable.const_smul (M := ℝ) ((measurable_remainder α γ k).comp
        ((hGm k).mono ((history X hX).mono k.le_succ) le_rfl)) _
  have hGm' : ∀ n, Measurable[⨆ n, history X hX n] (G n) := fun n ↦
    (hGm n).mono (le_iSup (fun n ↦ (history X hX) n) n) le_rfl
  have hΓm : MeasurableSet[⨆ n, history X hX n] Γ := measurableSet_tendsto (𝓝 0) hGm'
  have hmain := measure_inter_tendsto_zero_eq_zero (μ := μ) (ℱ := history X hX) (G := G)
    (F := fun n ω ↦ rescaledField α γ (G n ω)) (ε := noise X (nonlinearDrift α β X)) (r := r)
    (υ := fun n ↦ (n : ℝ)⁻¹) (c := fun n ↦ (n : ℝ) ^ (-γ)) hGm
    (fun n ↦ (measurable_rescaledField α γ).comp (hGm n)) hD.measurable_noise hrm
    (fun n ↦ by positivity) (fun n ↦ by positivity) (fun n hn ↦ ae_of_all _ fun ω ↦ ?_) hsum
    (fun n _ ↦ ?_)
    ⟨(2 : ℝ) ^ (2 * γ), eventually_atTop.2 ⟨1, fun n hn k hk ↦ mul_rpow_sq_le_sum hγ2.le hn hk⟩⟩
    (fun n _ ↦ hD.condExp_noise hm n) ?_ hΓm (ρ := 1 / 2) (C₁ := Sig.trace / 2) (C₂ := Sig.trace)
    one_half_pos (half_pos htr) ?_ ?_ ?_
  · rwa [Set.inter_self] at hmain
  · -- the recursion
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change rescaled γ X (n + 1) ω - rescaled γ X n ω = _
    rw [rescaled_succ hγ hn ω]
    have h1 : ((n : ℝ) + 1) ^ (-γ) * ((n : ℝ) + 1) ^ (γ - 1) = ((n : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_add hn1, ← Real.rpow_neg_one]
      ring_nf
    push_cast
    rw [smul_add, smul_add (((n : ℝ) + 1) ^ (-γ))]
    change _ = _ + (_ + ((n : ℝ) + 1) ^ (-γ) • (((n : ℝ) + 1) ^ (γ - 1) •
      remainder α γ n (G n ω)))
    rw [smul_smul, h1]
    abel
  · -- the tails of `∑ c_k²` are positive
    have h1 : Summable fun k : ℕ ↦ (((n + 1 + k : ℕ) : ℝ) ^ (-γ)) ^ 2 := by
      have h2 := (summable_nat_add_iff (n + 1)).2 hsum
      refine h2.congr fun k ↦ ?_
      rw [add_comm k]
    refine h1.tsum_pos (fun k ↦ by positivity) 0 ?_
    have h2 : (0 : ℝ) < ((n + 1 + 0 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    positivity
  · -- the moments of the noise
    obtain ⟨p, hp, K, hK0, hK⟩ := hD.exists_integral_noise_rpow_le hm
    refine ⟨p, hp, lt_of_le_of_lt (iSup₂_le fun n _ ↦ ?_) (ENNReal.ofReal_lt_top (r := K))⟩
    have h1 : ∫⁻ ω, ‖noise X (nonlinearDrift α β X) n ω‖ₑ ^ p ∂μ =
        ENNReal.ofReal (∫ ω, ‖noise X (nonlinearDrift α β X) n ω‖ ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hK n).1 (ae_of_all _ fun _ ↦ by positivity)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hK n).2
  · -- the remainders are square summable
    refine ae_of_all _ fun ω hω ↦ ?_
    have hω' : Tendsto (fun n ↦ G n ω) atTop (𝓝 0) := hω
    refine (summable_nat_add_iff (f := fun k ↦ ‖r k ω‖ ^ 2) 1).1 ?_
    have h2 : Summable fun k : ℕ ↦ 4 * ((k : ℝ) ^ (-(2 : ℝ))) :=
      (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
    refine Summable.of_norm_bounded_eventually_nat h2 ?_
    have h3 : ∀ᶠ n in atTop, ‖G n ω‖ < 1 := by
      have h4 := hω'.norm
      rw [norm_zero] at h4
      exact h4.eventually (gt_mem_nhds one_pos)
    filter_upwards [h3, eventually_ge_atTop 1] with k hk hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h4 : ‖remainder α γ k (G k ω)‖ ≤ 2 / k := by
      refine (norm_remainder_le hα hγ0.le hγ1 hk1 _).trans ?_
      have h5 : ‖G k ω‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hk.le hα.le
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    have h5 : ((k : ℝ) + 1) ^ (γ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖((k : ℝ) + 1) ^ (γ - 1) • remainder α γ k (G k ω)‖ ^ 2 ≤ _
    calc ‖((k : ℝ) + 1) ^ (γ - 1) • remainder α γ k (G k ω)‖ ^ 2 ≤ (1 * (2 / k)) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = 4 * (k : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hk0.le, Real.rpow_two]
          field_simp
          norm_num
  · -- the drift points outwards near the origin
    refine ae_of_all _ fun ω hω ↦ ?_
    have hω' : Tendsto (fun n ↦ G n ω) atTop (𝓝 0) := hω
    have h1 : Tendsto (fun n ↦ ‖rescaledField α γ (G n ω)‖) atTop (𝓝 0) := by
      have h2 := ((continuous_rescaledField hα γ).tendsto 0).comp hω'
      have h3 : rescaledField α γ (0 : Vec d) = 0 := by simp [rescaledField]
      rw [h3] at h2
      simpa using h2.norm
    filter_upwards [h1.eventually (gt_mem_nhds (one_half_pos (α := ℝ)))] with n hn
    refine ⟨fun h2 ↦ inner_rescaledField_nonneg hα hα1.le hγ1 (by linarith), ?_⟩
    have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖rescaledField α γ (G n ω)‖
        ≤ 1 * ‖rescaledField α γ (G n ω)‖ := by gcongr
      _ < 1 / 2 := by rwa [one_mul]
  · -- the conditional variances of the noise
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_all_iff.2 fun hn : 1 ≤ n ↦
      h.condExp_norm_noise_sq hm hn] with ω hω hωΓ
    have hω' : Tendsto (fun n ↦ G n ω) atTop (𝓝 0) := hωΓ
    have h1 : Tendsto (fun n ↦ (‖G n ω‖ ^ α) ^ 2) atTop (𝓝 0) := by
      have h2 := hω'.norm.rpow_const (p := α) (Or.inr hα.le)
      rw [norm_zero, Real.zero_rpow hα.ne'] at h2
      simpa using h2.pow 2
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos htr)), eventually_ge_atTop 1]
      with n hn hn1
    have h2 := norm_nonlinearDrift_sq_le (X := X) hα hγ hγ1 hn1 ω
    have h3 : 0 ≤ ‖nonlinearDrift α β X n ω‖ ^ 2 := by positivity
    rw [hω n hn1]
    constructor <;> linarith

/-- **Theorem 1.1(c).** Let `0 < α ≤ β < 1`, `2β - 1 < α`, `γ = (1 - β) / (1 - α)` and
`r = γ^(-1/(1-α))`. Then `n^(-γ) ‖S_n‖ → r` almost surely. -/
theorem ae_tendsto_below_critical [NeZero d] (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hcrit : 2 * β - 1 < α) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 - β) / (1 - α))) * ‖walk X n ω‖) atTop
      (𝓝 (((1 - β) / (1 - α)) ^ (-(1 / (1 - α))))) := by
  have hα1 : α < 1 := by linarith
  have h1α : 0 < 1 - α := by linarith
  set γ := (1 - β) / (1 - α) with hγ
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one h1α]
    linarith
  have hγ2 : 1 / 2 < γ := by
    rw [hγ, lt_div_iff₀ h1α]
    linarith
  have hγ' : γ * (1 - α) = 1 - β := by
    rw [hγ, div_mul_cancel₀ _ h1α.ne']
  have h0 : ∀ᵐ ω ∂μ, ¬Tendsto (fun n ↦ rescaled γ X n ω) atTop (𝓝 0) := by
    have h1 := h.measure_tendsto_zero_eq_zero hα hα1 hγ' hγ1 hγ2 hm
    rw [ae_iff]
    simpa using h1
  filter_upwards [h0, h.ae_tendsto_norm_sq_rescaled hα hα1 hαβ hcrit hγ hm] with ω hω h1
  simp only [← norm_rescaled]
  rcases h1 with h1 | h1
  · refine absurd ?_ hω
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := h1.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h2
  · have h2 := h1.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    have h3 : Real.sqrt (γ ^ (-(2 / (1 - α)))) = γ ^ (-(1 / (1 - α))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      ring_nf
    rwa [h3] at h2

/-- The distance of `x ≠ 0` to the sphere of radius `r` is at most `|‖x‖ - r|`. -/
theorem infDist_sphere_le {r : ℝ} (hr : 0 ≤ r) {x : Vec d} (hx : x ≠ 0) :
    Metric.infDist x (Metric.sphere 0 r) ≤ |‖x‖ - r| := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy : (r / ‖x‖) • x ∈ Metric.sphere (0 : Vec d) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx0.ne']
  refine (Metric.infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
  have h2 : x - (r / ‖x‖) • x = ((‖x‖ - r) / ‖x‖) • x := by
    rw [sub_div, div_self hx0.ne', sub_smul, one_smul]
  rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx0,
    div_mul_cancel₀ _ hx0.ne']

/-- In the situation of **Theorem 1.1(c)** the rescaled walk `n^(-γ) S_n` localises on the sphere
`{x : ‖x‖ = r}`: its distance to the sphere tends to zero almost surely. -/
theorem ae_tendsto_infDist_sphere_below_critical [NeZero d] (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hcrit : 2 * β - 1 < α) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Metric.infDist
      ((n : ℝ) ^ (-((1 - β) / (1 - α))) • walk X n ω)
        (Metric.sphere (0 : Vec d) (((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))))) atTop (𝓝 0) := by
  have h1α : 0 < 1 - α := by linarith
  have hr : 0 < ((1 - β) / (1 - α)) ^ (-(1 / (1 - α))) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) h1α) _
  set r := ((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))
  filter_upwards [ae_tendsto_below_critical hα hαβ hβ hcrit hm h] with ω hω
  have h2 : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ (-((1 - β) / (1 - α))) * ‖walk X n ω‖ - r|) atTop
      (𝓝 0) := by
    have h3 := (hω.sub_const r).abs
    rwa [sub_self, abs_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Metric.infDist_nonneg) ?_ h2
  filter_upwards [hω.eventually (lt_mem_nhds hr)] with n hn
  have h3 : ‖(n : ℝ) ^ (-((1 - β) / (1 - α))) • walk X n ω‖ =
      (n : ℝ) ^ (-((1 - β) / (1 - α))) * ‖walk X n ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← h3] at hn ⊢
  exact infDist_sphere_le hr.le (norm_pos_iff.1 hn)

end RWSD
