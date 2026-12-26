module

public import RWSD.Nonlinear.Excursion
public import RWSD.Nonlinear.Growth
public import RWSD.Nonlinear.Rescaled
public import RWSD.Probability.MartingaleL2
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Convergence of the norm below the critical line

Let `2β - 1 < α ≤ β < 1`, `γ = (1 - β) / (1 - α)` and `G_n = n^(-γ) S_n`. We show that
`V_n = ‖G_n‖²` satisfies the recursion of Lemma 2.9 of the manuscript,

`V_{n+1} = V_n + h(V_n) / (n+1) + Q_{n+1} - Q_n` with `h(v) = 2 v^((α+1)/2) - 2 γ v`,

where `Q_n` converges almost surely on the events `{‖G_n‖ ≤ m n^ε for all n ≥ 1}`. The increments of
`V_n` tend to zero on these events (Lemma 2.10), and the pathwise results of
`RWSD.Nonlinear.Excursion` show that `V_n` converges to `0` or to `r²`, where `r = γ^(-1/(1-α))`
(Proposition 2.13). -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} {X : ℕ → Ω → Vec d}

/-! ### The radial drift -/

/-- The function `h(v) = 2 v^((α+1)/2) - 2 γ v`. -/
@[expose] noncomputable def radialDrift (α γ v : ℝ) : ℝ := 2 * v ^ ((α + 1) / 2) - 2 * γ * v

theorem continuous_radialDrift {α : ℝ} (hα : 0 < α) (γ : ℝ) : Continuous (radialDrift α γ) := by
  unfold radialDrift
  exact (continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
    (continuous_const.mul continuous_id)

theorem radialDrift_eq {α : ℝ} (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    radialDrift α γ v = 2 * v * (v ^ ((α - 1) / 2) - γ) := by
  have h1 : v ^ ((α + 1) / 2) = v * v ^ ((α - 1) / 2) := by
    nth_rw 2 [← Real.rpow_one v]
    rw [← Real.rpow_add hv]
    congr 1
    ring
  rw [radialDrift, h1]
  ring

/-- `2 ⟪x, F(x)⟫ = h(‖x‖²)`. -/
theorem two_mul_inner_rescaledField {α : ℝ} (hα : 0 < α) (γ : ℝ) (x : Vec d) :
    2 * ⟪x, rescaledField α γ x⟫ = radialDrift α γ (‖x‖ ^ 2) := by
  rw [inner_rescaledField hα, radialDrift, ← Real.rpow_natCast_mul (norm_nonneg x)]
  have h1 : ((2 : ℕ) : ℝ) * ((α + 1) / 2) = α + 1 := by
    push_cast
    ring
  rw [h1]
  ring

/-- `h > 0` on `(0, r²)`, where `r² = γ^(-2/(1-α))`. -/
theorem radialDrift_pos {α γ : ℝ} (hα1 : α < 1) (hγ : 0 < γ) {v : ℝ} (hv : 0 < v)
    (hvr : v < γ ^ (-(2 / (1 - α)))) : 0 < radialDrift α γ v := by
  have h1α : 0 < 1 - α := by linarith
  have h1 : (γ ^ (-(2 / (1 - α)))) ^ ((α - 1) / 2) = γ := by
    rw [← Real.rpow_mul hγ.le]
    have h2 : -(2 / (1 - α)) * ((α - 1) / 2) = 1 := by
      field_simp
      ring
    rw [h2, Real.rpow_one]
  have h2 : γ < v ^ ((α - 1) / 2) := by
    rw [← h1]
    exact Real.rpow_lt_rpow_of_neg hv hvr (by linarith)
  rw [radialDrift_eq γ hv]
  exact mul_pos (by linarith) (by linarith)

/-- `h < 0` on `(r², ∞)`. -/
theorem radialDrift_neg {α γ : ℝ} (hα1 : α < 1) (hγ : 0 < γ) {v : ℝ}
    (hvr : γ ^ (-(2 / (1 - α))) < v) : radialDrift α γ v < 0 := by
  have h1α : 0 < 1 - α := by linarith
  have h0 : 0 < γ ^ (-(2 / (1 - α))) := Real.rpow_pos_of_pos hγ _
  have hv : 0 < v := h0.trans hvr
  have h1 : (γ ^ (-(2 / (1 - α)))) ^ ((α - 1) / 2) = γ := by
    rw [← Real.rpow_mul hγ.le]
    have h2 : -(2 / (1 - α)) * ((α - 1) / 2) = 1 := by
      field_simp
      ring
    rw [h2, Real.rpow_one]
  have h2 : v ^ ((α - 1) / 2) < γ :=
    (Real.rpow_lt_rpow_of_neg h0 hvr (by linarith)).trans_eq h1
  rw [radialDrift_eq γ hv]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- `h(v) → -∞` as `v → ∞`; in particular `h ≤ -1` near infinity. -/
theorem exists_forall_radialDrift_le {α γ : ℝ} (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ R > 0, ∀ v ≥ R, radialDrift α γ v ≤ -1 := by
  have h1 : Tendsto (fun v : ℝ ↦ v ^ ((α - 1) / 2)) atTop (𝓝 0) := by
    have h2 := tendsto_rpow_neg_atTop (y := (1 - α) / 2) (by linarith)
    refine h2.congr fun v ↦ ?_
    congr 1
    ring
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h1.eventually (Iic_mem_nhds (half_pos hγ)))
  refine ⟨max R₀ (1 / γ), lt_max_of_lt_right (by positivity), fun v hv ↦ ?_⟩
  have h2 : 1 / γ ≤ v := (le_max_right _ _).trans hv
  have hv0 : 0 < v := (by positivity : 0 < 1 / γ).trans_le h2
  have h3 : v ^ ((α - 1) / 2) ≤ γ / 2 := hR₀ v ((le_max_left _ _).trans hv)
  have h4 : 1 ≤ γ * v := by
    rw [div_le_iff₀ hγ] at h2
    linarith
  rw [radialDrift_eq γ hv0]
  nlinarith

theorem abs_radialDrift_le {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {v : ℝ}
    (hv : 0 ≤ v) : |radialDrift α γ v| ≤ 2 + 4 * v := by
  have h1 : v ^ ((α + 1) / 2) ≤ 1 + v := by
    rcases le_total v 1 with h | h
    · linarith [Real.rpow_le_one hv h (by linarith : 0 ≤ (α + 1) / 2)]
    · calc v ^ ((α + 1) / 2) ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
        _ ≤ 1 + v := by rw [Real.rpow_one]; linarith
  have h2 : 0 ≤ v ^ ((α + 1) / 2) := by positivity
  have h3 : γ * v ≤ 1 * v := by gcongr
  have h4 : 0 ≤ γ * v := by positivity
  rw [radialDrift, abs_le]
  constructor <;> nlinarith

/-! ### The recursion for the squared norm -/

/-- The factor of the noise in the recursion for the squared norm. -/
noncomputable def noiseFactor (α γ : ℝ) (n : ℕ) (x : Vec d) : Vec d :=
  (2 * ((n : ℝ) + 1) ^ (-γ)) •
    (x + ((n : ℝ) + 1)⁻¹ • (rescaledField α γ x + remainder α γ n x))

/-- The part of the remainder in the recursion for the squared norm that depends only on `x = G_n`.
-/
noncomputable def driftError (α γ : ℝ) (n : ℕ) (x : Vec d) : ℝ :=
  2 * ((n : ℝ) + 1)⁻¹ * ⟪x, remainder α γ n x⟫ +
    ((n : ℝ) + 1)⁻¹ ^ 2 * ‖rescaledField α γ x + remainder α γ n x‖ ^ 2

theorem measurable_noiseFactor (α γ : ℝ) (n : ℕ) : Measurable (noiseFactor (d := d) α γ n) := by
  unfold noiseFactor
  exact Measurable.const_smul (M := ℝ) (measurable_id.add (Measurable.const_smul (M := ℝ)
    ((measurable_rescaledField α γ).add (measurable_remainder α γ n)) _)) _

/-- `‖F(x) + R_n(x)‖ ≤ 2 + 4 ‖x‖`. -/
theorem norm_rescaledField_add_remainder_le {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) (x : Vec d) :
    ‖rescaledField α γ x + remainder α γ n x‖ ≤ 2 + 4 * ‖x‖ := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := norm_rescaledField_le hα hα1 hγ0 hγ1 x
  have h2 : ‖remainder α γ n x‖ ≤ 1 + 2 * ‖x‖ := by
    refine (norm_remainder_le hα hγ0 hγ1 hn x).trans ?_
    have h3 : ‖x‖ ^ α ≤ 1 + ‖x‖ := by
      rw [← norm_driftField hα]
      exact norm_driftField_le hα hα1 x
    have h4 : 0 ≤ ‖x‖ + ‖x‖ ^ α := by positivity
    calc (‖x‖ + ‖x‖ ^ α) / n ≤ ‖x‖ + ‖x‖ ^ α := div_le_self h4 hn0
      _ ≤ 1 + 2 * ‖x‖ := by linarith
  calc ‖rescaledField α γ x + remainder α γ n x‖
      ≤ ‖rescaledField α γ x‖ + ‖remainder α γ n x‖ := norm_add_le _ _
    _ ≤ 2 + 4 * ‖x‖ := by linarith

/-- `‖noiseFactor n x‖ ≤ 2 (n+1)^(-γ) (2 + 5 ‖x‖)`. -/
theorem norm_noiseFactor_le {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) (x : Vec d) :
    ‖noiseFactor α γ n x‖ ≤ 2 * ((n : ℝ) + 1) ^ (-γ) * (2 + 5 * ‖x‖) := by
  have h1 := norm_rescaledField_add_remainder_le hα hα1 hγ0 hγ1 hn x
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  rw [noiseFactor, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  calc ‖x + ((n : ℝ) + 1)⁻¹ • (rescaledField α γ x + remainder α γ n x)‖
      ≤ ‖x‖ + ((n : ℝ) + 1)⁻¹ * ‖rescaledField α γ x + remainder α γ n x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖x‖ + 1 * (2 + 4 * ‖x‖) := by gcongr
    _ = 2 + 5 * ‖x‖ := by ring

/-- `|driftError n x| ≤ 12 (1 + 2 ‖x‖)² / n²`. -/
theorem abs_driftError_le {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) (x : Vec d) :
    |driftError α γ n x| ≤ 6 * (1 + 2 * ‖x‖) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := norm_rescaledField_add_remainder_le hα hα1 hγ0 hγ1 hn x
  have h2 : ‖remainder α γ n x‖ ≤ (1 + 2 * ‖x‖) / n := by
    refine (norm_remainder_le hα hγ0 hγ1 hn x).trans ?_
    have h3 : ‖x‖ ^ α ≤ 1 + ‖x‖ := by
      rw [← norm_driftField hα]
      exact norm_driftField_le hα hα1 x
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have h3 : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ)⁻¹ := by
    gcongr
    linarith
  have h4 : |⟪x, remainder α γ n x⟫| ≤ ‖x‖ * ((1 + 2 * ‖x‖) / n) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have hx := norm_nonneg x
  calc |driftError α γ n x|
      ≤ 2 * ((n : ℝ) + 1)⁻¹ * |⟪x, remainder α γ n x⟫| +
        ((n : ℝ) + 1)⁻¹ ^ 2 * ‖rescaledField α γ x + remainder α γ n x‖ ^ 2 := by
        rw [driftError]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((n : ℝ) + 1)⁻¹),
          abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ ^ 2 *
            ‖rescaledField α γ x + remainder α γ n x‖ ^ 2)]
    _ ≤ 2 * (n : ℝ)⁻¹ * (‖x‖ * ((1 + 2 * ‖x‖) / n)) + (n : ℝ)⁻¹ ^ 2 * (2 + 4 * ‖x‖) ^ 2 := by
        gcongr
    _ = (2 * ‖x‖ * (1 + 2 * ‖x‖) + 4 * (1 + 2 * ‖x‖) ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
        field_simp
        ring
    _ ≤ 6 * (1 + 2 * ‖x‖) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        gcongr
        nlinarith

/-- Equation (45), the recursion for the squared norm of the rescaled walk. -/
theorem norm_sq_rescaled_succ {α β γ : ℝ} (hα : 0 < α) (hγ : γ * (1 - α) = 1 - β) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    ‖rescaled γ X (n + 1) ω‖ ^ 2 = ‖rescaled γ X n ω‖ ^ 2 +
      ((n : ℝ) + 1)⁻¹ * radialDrift α γ (‖rescaled γ X n ω‖ ^ 2) +
      (⟪noiseFactor α γ n (rescaled γ X n ω), noise X (nonlinearDrift α β X) (n + 1) ω⟫ +
        (driftError α γ n (rescaled γ X n ω) +
          (((n : ℝ) + 1) ^ (-γ)) ^ 2 * ‖noise X (nonlinearDrift α β X) (n + 1) ω‖ ^ 2)) := by
  rw [rescaled_succ hγ hn ω]
  set G := rescaled γ X n ω
  set U := noise X (nonlinearDrift α β X) (n + 1) ω
  set K := rescaledField α γ G + remainder α γ n G with hK
  have h1 : ‖G + ((n : ℝ) + 1)⁻¹ • K‖ ^ 2 =
      ‖G‖ ^ 2 + ((n : ℝ) + 1)⁻¹ * radialDrift α γ (‖G‖ ^ 2) + driftError α γ n G := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      ← two_mul_inner_rescaledField hα, driftError, hK, inner_add_right]
    ring
  rw [norm_add_sq_real, h1, norm_smul, Real.norm_of_nonneg (by positivity), noiseFactor,
    inner_smul_left, inner_smul_right, ← hK]
  simp only [conj_trivial]
  ring

/-! ### Two convergence results -/

/-- A series of nonnegative random variables with summable expectations converges almost surely. -/
theorem ae_summable_of_summable_integral {f : ℕ → Ω → ℝ} (hf0 : ∀ k ω, 0 ≤ f k ω)
    (hfi : ∀ k, Integrable (f k) μ) (hs : Summable fun k ↦ ∫ ω, f k ω ∂μ) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ f k ω := by
  have h1 : ∫⁻ ω, ∑' k, ENNReal.ofReal (f k ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hfi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have h2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂μ = ENNReal.ofReal (∫ ω, f k ω ∂μ) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hfi k) (ae_of_all _ (hf0 k))).symm
    simp only [h2]
    exact hs.tsum_ofReal_ne_top
  have h2 := ae_lt_top' (AEMeasurable.tsum fun k ↦
    (hfi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal) h1
  filter_upwards [h2] with ω hω
  have h3 := ENNReal.summable_toReal hω.ne
  refine h3.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (hf0 k ω)]

/-- Let `W k` be `ℱ_k`-measurable with `‖W k‖ ≤ w k` and `∑ (w k)² < ∞`. Then the series
`∑ ⟪W k, U_{k+1}⟫` converges almost surely. -/
theorem IsDrift.ae_exists_tendsto_sum_inner [IsProbabilityMeasure μ] {hX : ∀ n, Measurable (X n)}
    {D : ℕ → Ω → Vec d} (h : IsDrift μ X hX D) (hm : MomentAssumption μ X) {W : ℕ → Ω → Vec d}
    (hW : ∀ k, Measurable[history X hX k] (W k)) {w : ℕ → ℝ} (hw : ∀ k ω, ‖W k ω‖ ≤ w k)
    (hs : Summable fun k ↦ w k ^ 2) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ⟪W k ω, noise X D (k + 1) ω⟫) atTop
      (𝓝 l) := by
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_noise_sq_le hm
  have hWm : ∀ k, Measurable (W k) := fun k ↦ (hW k).mono ((history X hX).le k) le_rfl
  have hW2 : ∀ k, MemLp (W k) 2 μ := fun k ↦
    MemLp.of_bound (hWm k).aestronglyMeasurable (w k) (ae_of_all _ (hw k))
  have hU2 := h.memLp_two_noise hm
  have hle : ∀ k ω, ‖⟪W k ω, noise X D (k + 1) ω⟫‖ ≤ w k * ‖noise X D (k + 1) ω‖ := fun k ω ↦
    (norm_inner_le_norm _ _).trans (by gcongr; exact hw k ω)
  set ξ : ℕ → Ω → ℝ := fun n ω ↦ Nat.casesOn n 0 fun k ↦ ⟪W k ω, noise X D (k + 1) ω⟫ with hξ
  have hξL : ∀ k, MemLp (ξ (k + 1)) 2 μ := fun k ↦
    MemLp.of_le_mul (hU2 (k + 1)) ((hWm k).aestronglyMeasurable.inner
      (hU2 (k + 1)).aestronglyMeasurable) (ae_of_all _ (hle k))
  have hdiff : IsMartingaleDiff μ (history X hX) ξ := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k with
      | zero => exact measurable_const
      | succ k =>
        exact Measurable.inner (𝕜 := ℝ) ((hW k).mono ((history X hX).mono k.le_succ) le_rfl)
          (h.measurable_noise (k + 1))
    · cases k with
      | zero => exact MemLp.zero
      | succ k => exact hξL k
    · exact condExp_inner_eq_zero (hW k).stronglyMeasurable (hW2 k) (hU2 (k + 1))
        (h.condExp_noise hm k)
  have hsum : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity) (fun k ↦ ?_)
      (hs.mul_right K)
    calc ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ ≤ ∫ ω, w k ^ 2 * ‖noise X D (k + 1) ω‖ ^ 2 ∂μ := by
          refine integral_mono ((hξL k).integrable_norm_pow two_ne_zero)
            (((hU2 (k + 1)).integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle k ω) 2
          rwa [mul_pow] at h1
      _ ≤ w k ^ 2 * K := by
          rw [integral_const_mul]
          gcongr
          exact hK _
  filter_upwards [hdiff.ae_exists_tendsto hsum] with ω ⟨l, hl⟩
  refine ⟨l, hl.congr fun n ↦ ?_⟩
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ ξ k ω) 0 n 1, zero_add]
  rfl

/-! ### Lemma 2.9 -/

/-- The process `Q_n` of Lemma 2.9: the sum of the martingale differences and of the remainders in
the recursion for the squared norm. -/
noncomputable def pathNoise (α β γ : ℝ) (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n,
    (⟪noiseFactor α γ k (rescaled γ X k ω), noise X (nonlinearDrift α β X) (k + 1) ω⟫ +
      (driftError α γ k (rescaled γ X k ω) +
        (((k : ℝ) + 1) ^ (-γ)) ^ 2 * ‖noise X (nonlinearDrift α β X) (k + 1) ω‖ ^ 2))

variable [IsProbabilityMeasure μ] {hX : ∀ n, Measurable (X n)} {α β γ ε : ℝ}

/-- The series `∑ (k+1)^(-2γ) ‖U_{k+1}‖²` converges almost surely, because `γ > 1/2`. -/
theorem IsDrift.ae_summable_noise_sq {D : ℕ → Ω → Vec d} (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂μ, Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ (-γ)) ^ 2 * ‖noise X D (k + 1) ω‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_noise_sq_le hm
  have h1 : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ (-γ)) ^ 2 := by
    have h2 := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by linarith : -(2 * γ) < -1))
    refine h2.congr fun k ↦ ?_
    push_cast
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  refine ae_summable_of_summable_integral (fun k ω ↦ by positivity)
    (fun k ↦ ((h.memLp_two_noise hm (k + 1)).integrable_norm_pow two_ne_zero).const_mul _) ?_
  refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity) (fun k ↦ ?_)
    (h1.mul_right K)
  rw [integral_const_mul]
  gcongr
  exact hK _

/-- **Lemma 2.9.** Let `0 < ε < min(1/2, γ - 1/2)`. Almost surely on the event
`{‖G_n‖ ≤ m n^ε for all n ≥ 1}`, the process `Q_n` converges. -/
theorem ae_exists_tendsto_pathNoise (hα : 0 < α) (hα1 : α ≤ 1) (hγ1 : γ ≤ 1) (hε0 : 0 < ε)
    (hε : ε < 1 / 2) (hεγ : ε < γ - 1 / 2) (hm : MomentAssumption μ X)
    (h : IsDrift μ X hX (nonlinearDrift α β X)) {m : ℝ} (hm0 : 0 ≤ m) :
    ∀ᵐ ω ∂μ, (∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ ≤ m * (n : ℝ) ^ ε) →
      ∃ q, Tendsto (fun n ↦ pathNoise α β γ X n ω) atTop (𝓝 q) := by
  have hγ0 : 0 < γ := by linarith
  set G := rescaled γ X with hG
  -- the localised factors
  set E : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.Icc 1 k, {ω | ‖G j ω‖ ≤ m * (j : ℝ) ^ ε} with hE
  set W : ℕ → Ω → Vec d := fun k ↦
    if k = 0 then 0 else (E k).indicator fun ω ↦ noiseFactor α γ k (G k ω) with hW
  have hEm : ∀ k, MeasurableSet[history X hX k] (E k) := fun k ↦ by
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have h1 : {ω | ‖G j ω‖ ≤ m * (j : ℝ) ^ ε} = G j ⁻¹' Metric.closedBall 0 (m * (j : ℝ) ^ ε) := by
      ext ω
      simp
    rw [h1]
    exact ((measurable_rescaled_history hX γ j).mono ((history X hX).mono (Finset.mem_Icc.1 hj).2)
      le_rfl) measurableSet_closedBall
  have hWm : ∀ k, Measurable[history X hX k] (W k) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [hW, if_true]
      exact measurable_const
    · simp only [hW, hk.ne', if_false]
      exact ((measurable_noiseFactor α γ k).comp (measurable_rescaled_history hX γ k)).indicator
        (hEm k)
  have hWb : ∀ k ω, ‖W k ω‖ ≤ 2 * (2 + 5 * m) * (k : ℝ) ^ (ε - γ) := fun k ω ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [hW, if_true, Pi.zero_apply, norm_zero]
      positivity
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hW, hk.ne', if_false]
    by_cases hω : ω ∈ E k
    · rw [Set.indicator_of_mem hω]
      have h1 : ‖G k ω‖ ≤ m * (k : ℝ) ^ ε := by
        simp only [hE, Set.mem_iInter] at hω
        exact hω k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hk) hε0.le
      have h3 : ((k : ℝ) + 1) ^ (-γ) ≤ (k : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)
      calc ‖noiseFactor α γ k (G k ω)‖ ≤ 2 * ((k : ℝ) + 1) ^ (-γ) * (2 + 5 * ‖G k ω‖) :=
            norm_noiseFactor_le hα hα1 hγ0.le hγ1 hk _
        _ ≤ 2 * (k : ℝ) ^ (-γ) * (2 * (k : ℝ) ^ ε + 5 * (m * (k : ℝ) ^ ε)) := by
            gcongr
            linarith
        _ = 2 * (2 + 5 * m) * ((k : ℝ) ^ ε * (k : ℝ) ^ (-γ)) := by ring
        _ = 2 * (2 + 5 * m) * (k : ℝ) ^ (ε - γ) := by
            rw [← Real.rpow_add hk0, sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have hWs : Summable fun k : ℕ ↦ (2 * (2 + 5 * m) * (k : ℝ) ^ (ε - γ)) ^ 2 := by
    have h1 := (Real.summable_nat_rpow.2 (by linarith : 2 * (ε - γ) < -1)).mul_left
      ((2 * (2 + 5 * m)) ^ 2)
    refine h1.congr fun k ↦ ?_
    rw [mul_pow (2 * (2 + 5 * m)), ← Real.rpow_two ((k : ℝ) ^ (ε - γ)),
      ← Real.rpow_mul (Nat.cast_nonneg k), mul_comm (ε - γ) 2]
  filter_upwards [h.ae_exists_tendsto_sum_inner hm hWm hWb hWs,
    h.ae_summable_noise_sq hm (by linarith : 1 / 2 < γ)] with ω ⟨l, hl⟩ hU hω
  -- the remainders are summable
  have hR : Summable fun k : ℕ ↦ driftError α γ k (G k ω) := by
    have h1 := (Real.summable_nat_rpow.2 (by linarith : 2 * ε - 2 < -1)).mul_left
      (6 * (1 + 2 * m) ^ 2)
    refine Summable.of_norm_bounded_eventually_nat h1 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hk) hε0.le
    rw [Real.norm_eq_abs]
    calc |driftError α γ k (G k ω)| ≤ 6 * (1 + 2 * ‖G k ω‖) ^ 2 * ((k : ℝ) ^ 2)⁻¹ :=
          abs_driftError_le hα hα1 hγ0.le hγ1 hk _
      _ ≤ 6 * ((k : ℝ) ^ ε + 2 * (m * (k : ℝ) ^ ε)) ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
          gcongr
          exact hω k hk
      _ = 6 * (1 + 2 * m) ^ 2 * (((k : ℝ) ^ ε) ^ 2 * ((k : ℝ) ^ 2)⁻¹) := by ring
      _ = 6 * (1 + 2 * m) ^ 2 * (k : ℝ) ^ (2 * ε - 2) := by
          have e1 : ((k : ℝ) ^ ε) ^ 2 = (k : ℝ) ^ (2 * ε) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hk0.le, mul_comm]
          have e2 : ((k : ℝ) ^ 2)⁻¹ = (k : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hk0.le, Real.rpow_two]
          rw [e1, e2, ← Real.rpow_add hk0, sub_eq_add_neg]
  set e : ℕ → ℝ := fun k ↦ driftError α γ k (G k ω) +
    (((k : ℝ) + 1) ^ (-γ)) ^ 2 * ‖noise X (nonlinearDrift α β X) (k + 1) ω‖ ^ 2 with he
  have hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, e k) atTop (𝓝 (∑' k, e k)) :=
    (hR.add hU).hasSum.tendsto_sum_nat
  refine ⟨l + ∑' k, e k - e 0, ((hl.add hs).sub_const (e 0)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hW0 : W 0 ω = 0 := by simp [hW]
  have hWk : ∀ k ∈ Finset.Ico 1 n, ⟪W k ω, noise X (nonlinearDrift α β X) (k + 1) ω⟫ =
      ⟪noiseFactor α γ k (G k ω), noise X (nonlinearDrift α β X) (k + 1) ω⟫ := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
    have h1 : ω ∈ E k := by
      simp only [hE, Set.mem_iInter]
      exact fun j hj ↦ hω j (Finset.mem_Icc.1 hj).1
    have h2 : W k ω = noiseFactor α γ k (G k ω) := by
      simp only [hW, (Nat.pos_of_ne_zero (by omega) : 0 < k).ne', if_false]
      exact Set.indicator_of_mem h1 _
    rw [h2]
  have hP : pathNoise α β γ X n ω = ∑ k ∈ Finset.Ico 1 n,
      ⟪noiseFactor α γ k (G k ω), noise X (nonlinearDrift α β X) (k + 1) ω⟫ +
        ∑ k ∈ Finset.Ico 1 n, e k := Finset.sum_add_distrib
  rw [hP, Finset.sum_range_eq_add_Ico _ hn, Finset.sum_range_eq_add_Ico e hn, hW0,
    inner_zero_left, Finset.sum_congr rfl hWk]
  ring

theorem pathNoise_succ_sub {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    pathNoise α β γ X (n + 1) ω - pathNoise α β γ X n ω =
      ⟪noiseFactor α γ n (rescaled γ X n ω), noise X (nonlinearDrift α β X) (n + 1) ω⟫ +
        (driftError α γ n (rescaled γ X n ω) +
          (((n : ℝ) + 1) ^ (-γ)) ^ 2 * ‖noise X (nonlinearDrift α β X) (n + 1) ω‖ ^ 2) := by
  rw [pathNoise, pathNoise, Finset.sum_Ico_succ_top hn, add_sub_cancel_left]

/-- **Lemmas 2.9 and 2.10.** If `‖G_n‖ ≤ m n^ε` for all `n ≥ 1` and `Q_n` converges, then
`V_n = ‖G_n‖²` satisfies the recursion with vanishing increments. -/
theorem pathRecursion_norm_sq (hα : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hγ : γ * (1 - α) = 1 - β) (hε0 : 0 < ε) (hε : ε < 1 / 2) {m : ℝ} {ω : Ω}
    (hω : ∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ ≤ m * (n : ℝ) ^ ε)
    (hQ : ∃ q, Tendsto (fun n ↦ pathNoise α β γ X n ω) atTop (𝓝 q)) :
    PathRecursion (radialDrift α γ) (fun n ↦ ‖rescaled γ X n ω‖ ^ 2)
      fun n ↦ pathNoise α β γ X n ω where
  recursion n hn := by
    rw [pathNoise_succ_sub hn, norm_sq_rescaled_succ hα hγ hn ω]
  exists_tendsto := hQ
  tendsto_sub := by
    obtain ⟨q, hq⟩ := hQ
    have h1 : Tendsto (fun n ↦ pathNoise α β γ X (n + 1) ω - pathNoise α β γ X n ω) atTop
        (𝓝 0) := by
      have h2 := (hq.comp (tendsto_add_atTop_nat 1)).sub hq
      rwa [sub_self] at h2
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * radialDrift α γ (‖rescaled γ X n ω‖ ^ 2))
        atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ ↦ (2 + 4 * m ^ 2) * (n : ℝ) ^ (-(1 - 2 * ε))) atTop (𝓝 0) := by
        have h4 := (tendsto_rpow_neg_atTop (y := 1 - 2 * ε) (by linarith)).comp
          tendsto_natCast_atTop_atTop
        simpa using h4.const_mul (2 + 4 * m ^ 2)
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * ε) := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
      have h5 : ‖rescaled γ X n ω‖ ^ 2 ≤ m ^ 2 * (n : ℝ) ^ (2 * ε) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hω n hn) 2).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_two ((n : ℝ) ^ ε), ← Real.rpow_mul hn0.le, mul_comm ε 2]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ * |radialDrift α γ (‖rescaled γ X n ω‖ ^ 2)|
          ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ) ^ (2 * ε) + 4 * (m ^ 2 * (n : ℝ) ^ (2 * ε))) := by
            gcongr
            · linarith
            · refine (abs_radialDrift_le hα hα1 hγ0 hγ1 (sq_nonneg _)).trans ?_
              linarith
        _ = (2 + 4 * m ^ 2) * ((n : ℝ) ^ (2 * ε) * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
            ring
        _ = (2 + 4 * m ^ 2) * (n : ℝ) ^ (-(1 - 2 * ε)) := by
            rw [← Real.rpow_add hn0]
            congr 2
            ring
    have h3 := h2.add h1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [pathNoise_succ_sub hn, norm_sq_rescaled_succ hα hγ hn ω]
    ring

/-- **Proposition 2.13.** Below the critical line, `‖n^(-γ) S_n‖²` converges almost surely to `0` or
to `r² = γ^(-2/(1-α))`. -/
theorem NonlinearAssumption.ae_tendsto_norm_sq_rescaled {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hαβ : α ≤ β) (hcrit : 2 * β - 1 < α)
    (hγ : γ = (1 - β) / (1 - α)) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖rescaled γ X n ω‖ ^ 2) atTop (𝓝 0) ∨
      Tendsto (fun n ↦ ‖rescaled γ X n ω‖ ^ 2) atTop (𝓝 (γ ^ (-(2 / (1 - α))))) := by
  have h1α : 0 < 1 - α := by linarith
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one h1α]
    linarith
  have hγ2 : 1 / 2 < γ := by
    rw [hγ, lt_div_iff₀ h1α]
    linarith
  have hγ' : γ * (1 - α) = 1 - β := by
    rw [hγ, div_mul_cancel₀ _ h1α.ne']
  have hε0 : 0 < min (1 / 2) (γ - 1 / 2) := lt_min (by norm_num) (by linarith)
  set ε := min (1 / 2) (γ - 1 / 2) / 2 with hε
  have hε1 : ε < 1 / 2 := by
    have := min_le_left (1 / 2) (γ - 1 / 2)
    linarith
  have hε2 : ε < γ - 1 / 2 := by
    have := min_le_right (1 / 2) (γ - 1 / 2)
    linarith
  filter_upwards [h.ae_norm_walk_le_below hα hα1 hcrit hm (half_pos hε0),
    ae_all_iff.2 fun m : ℕ ↦ ae_exists_tendsto_pathNoise hα hα1.le hγ1 (half_pos hε0) hε1 hε2 hm
      (h.isDrift hm) (Nat.cast_nonneg m)] with ω ⟨C, _, hC⟩ hQ
  have hω : ∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ ≤ (⌈C⌉₊ : ℝ) * (n : ℝ) ^ ε := fun n hn ↦ by
    rw [norm_rescaled, hγ]
    refine (hC n hn).trans ?_
    gcongr
    exact Nat.le_ceil C
  obtain ⟨R, hR0, hR⟩ := exists_forall_radialDrift_le hα1 (by linarith : 0 < γ)
  exact (pathRecursion_norm_sq hα hα1.le (by linarith) hγ1 hγ' (half_pos hε0) hε1 hω
    (hQ _ hω)).tendsto_zero_or (fun n ↦ by positivity)
      (continuous_radialDrift hα γ) (Real.rpow_pos_of_pos (by linarith) _)
      (fun v hv hvr ↦ radialDrift_pos hα1 (by linarith) hv hvr)
      (fun v hv ↦ radialDrift_neg hα1 (by linarith) hv) hR0 hR

end RWSD
