module

public import RWSD.Nonlinear.Critical.Scheme
public import RWSD.Nonlinear.LimitPoints

/-! # The walk on the critical line

Let `β = (α+1)/2` with `0 < α < 1`. The rescaled walk `G_n = S_n / √n` satisfies the recursion (11)
of the manuscript,

`G_{n+1} - G_n = (F(G_n) + R_n) / (n+1) + U_{n+1} / √(n+1)`, where `F(x) = -x/2 + H(x)`.

We prove that `sup_n 𝔼[‖G_n‖²] < ∞` (Lemma 2.3), and we check that `G_n` is a diffusion scheme in
the sense of `DiffusionScheme`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- If `a (n+1) ≤ (1 - c/(n+1)) a n + C/(n+1)` for all `n ≥ n₀`, then `a` is bounded from above. -/
theorem exists_forall_le_of_recursion {a : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n₀ : ℕ}
    (h : ∀ n ≥ n₀, a (n + 1) ≤ (1 - c / ((n : ℝ) + 1)) * a n + C / ((n : ℝ) + 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, a n ≤ K := by
  set K₀ := max (C / c) (a n₀) with hK₀
  have h1 : ∀ n ≥ n₀, a n ≤ K₀ := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact le_max_right _ _
    | succ n hn ih =>
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : 0 ≤ 1 - c / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hn1]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h3 : C ≤ c * K₀ := by
        have h4 : C / c ≤ K₀ := le_max_left _ _
        rwa [div_le_iff₀ hc, mul_comm] at h4
      calc a (n + 1) ≤ (1 - c / ((n : ℝ) + 1)) * a n + C / ((n : ℝ) + 1) := h n hn
        _ ≤ (1 - c / ((n : ℝ) + 1)) * K₀ + c * K₀ / ((n : ℝ) + 1) := by gcongr
        _ = K₀ := by
            field_simp
            ring
  refine ⟨|K₀| + ∑ i ∈ Finset.range n₀, |a i|, by positivity, fun n ↦ ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · have h2 : 0 ≤ ∑ i ∈ Finset.range n₀, |a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [h1 n hn, le_abs_self K₀]
  · have h2 := Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 hn)
    linarith [le_abs_self (a n), abs_nonneg K₀]

/-- `2 ⟪x, F(x)⟫ = 2 ‖x‖^(α+1) - ‖x‖² ≤ -‖x‖²/2 + C`. -/
theorem exists_radialDrift_half_le (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v → radialDrift α (1 / 2) v ≤ -(v / 2) + C := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_radialDrift_le (α := α) (γ := 1 / 4) hα1 (by norm_num)
  refine ⟨2 + 4 * R, by positivity, fun v hv ↦ ?_⟩
  have h1 : radialDrift α (1 / 2) v = radialDrift α (1 / 4) v - v / 2 := by
    rw [radialDrift, radialDrift]
    ring
  rw [h1]
  rcases le_total R v with h2 | h2
  · linarith [hR v h2]
  · have h3 := (abs_le.1 (abs_radialDrift_le hα hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num) hv)).2
    linarith

theorem MomentAssumption.memLp_two_rescaled (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) (γ : ℝ) (n : ℕ) : MemLp (rescaled γ X n) 2 μ := by
  have h1 := (hm.memLp_two_walk hX n).const_smul ((n : ℝ) ^ (-γ))
  exact h1

/-- The mean of the square of the norm of `G_n`: for `n ≥ 1`,
`𝔼[‖G_{n+1}‖²] = 𝔼[‖G_n + (F(G_n) + R_n)/(n+1)‖²] + 𝔼[‖U_{n+1}‖²]/(n+1)`. We state the inequality
that follows from the bounds for the drift. -/
theorem integral_norm_sq_rescaled_succ_le {β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : IsDrift μ X hX (nonlinearDrift α β X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖rescaled (1 / 2) X (n + 1) ω‖ ^ 2 ∂μ ≤
      (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ∫ ω, ‖rescaled (1 / 2) X n ω‖ ^ 2 ∂μ +
        C / ((n : ℝ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_radialDrift_half_le hα hα1
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_noise_sq_le hm
  have hG2 := hm.memLp_two_rescaled hX (1 / 2)
  refine ⟨C + K + 24, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set G := rescaled (1 / 2) X n with hG
  set U := noise X (nonlinearDrift α β X) (n + 1) with hU
  have hU2 : MemLp U 2 μ := h.memLp_two_noise hm (n + 1)
  have hsq : (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn1.le, ← Real.rpow_neg_one]
    norm_num
  -- the martingale difference has mean zero
  have hWm : Measurable[history X hX n] fun ω ↦ noiseFactor α (1 / 2) n (G ω) :=
    (measurable_noiseFactor α (1 / 2) n).comp (measurable_rescaled_history hX _ n)
  have hW2 : MemLp (fun ω ↦ noiseFactor α (1 / 2) n (G ω)) 2 μ := by
    have h1 : MemLp (fun ω ↦ 2 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (2 + 5 * ‖G ω‖)) 2 μ :=
      ((memLp_const (2 : ℝ)).add ((hG2 n).norm.const_mul 5)).const_mul _
    refine h1.mono' (hWm.mono ((history X hX).le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    exact norm_noiseFactor_le hα hα1.le (by norm_num) (by norm_num) hn _
  have h0 : ∫ ω, ⟪noiseFactor α (1 / 2) n (G ω), U ω⟫ ∂μ = 0 :=
    integral_inner_eq_zero ((history X hX).le n) hWm.stronglyMeasurable hW2 hU2
      (h.condExp_noise hm n)
  have i0 : Integrable (fun ω ↦ ⟪noiseFactor α (1 / 2) n (G ω), U ω⟫) μ :=
    integrable_inner_of_memLp hW2 hU2
  have i1 : Integrable (fun ω ↦ ‖G ω‖ ^ 2) μ := (hG2 n).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU2.integrable_norm_pow two_ne_zero
  -- the pointwise inequality
  have hpt : ∀ ω, ‖rescaled (1 / 2) X (n + 1) ω‖ ^ 2 ≤
      (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ‖G ω‖ ^ 2 +
        ((C + 24) / ((n : ℝ) + 1)) + ⟪noiseFactor α (1 / 2) n (G ω), U ω⟫ +
          ((n : ℝ) + 1)⁻¹ * ‖U ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sq_rescaled_succ (β := β) hα (by rw [hβ]; ring) hn ω, hsq]
    have h1 := hC (‖G ω‖ ^ 2) (sq_nonneg _)
    have h2 := (abs_le.1 (abs_driftError_le hα hα1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) hn (G ω))).2
    have h3 : 6 * (1 + 2 * ‖G ω‖) ^ 2 * ((n : ℝ) ^ 2)⁻¹ ≤
        48 / (n : ℝ) ^ 2 * ‖G ω‖ ^ 2 + 24 / ((n : ℝ) + 1) := by
      have h4 : 6 * (1 + 2 * ‖G ω‖) ^ 2 ≤ 48 * ‖G ω‖ ^ 2 + 12 := by
        nlinarith [sq_nonneg (1 - 2 * ‖G ω‖)]
      have h5 : 12 * ((n : ℝ) ^ 2)⁻¹ ≤ 24 / ((n : ℝ) + 1) := by
        have h6 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hn1]
        nlinarith
      calc 6 * (1 + 2 * ‖G ω‖) ^ 2 * ((n : ℝ) ^ 2)⁻¹
          ≤ (48 * ‖G ω‖ ^ 2 + 12) * ((n : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 48 / (n : ℝ) ^ 2 * ‖G ω‖ ^ 2 + 12 * ((n : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ _ := by gcongr
    have h4 : ((n : ℝ) + 1)⁻¹ * radialDrift α (1 / 2) (‖G ω‖ ^ 2) ≤
        ((n : ℝ) + 1)⁻¹ * (-(‖G ω‖ ^ 2 / 2) + C) := by gcongr
    have h5 : ((n : ℝ) + 1)⁻¹ * (-(‖G ω‖ ^ 2 / 2) + C) =
        -(1 / 2 / ((n : ℝ) + 1)) * ‖G ω‖ ^ 2 + C / ((n : ℝ) + 1) := by ring
    have h6 : (C + 24) / ((n : ℝ) + 1) = C / ((n : ℝ) + 1) + 24 / ((n : ℝ) + 1) := add_div _ _ _
    rw [h6]
    linarith
  have i3 : Integrable (fun ω ↦ (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ‖G ω‖ ^ 2 +
      ((C + 24) / ((n : ℝ) + 1))) μ := (i1.const_mul _).add (integrable_const _)
  calc ∫ ω, ‖rescaled (1 / 2) X (n + 1) ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ‖G ω‖ ^ 2 +
        ((C + 24) / ((n : ℝ) + 1)) + ⟪noiseFactor α (1 / 2) n (G ω), U ω⟫ +
          ((n : ℝ) + 1)⁻¹ * ‖U ω‖ ^ 2) ∂μ :=
        integral_mono ((hG2 (n + 1)).integrable_norm_pow two_ne_zero)
          ((i3.add i0).add (i2.const_mul _)) hpt
    _ = (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ∫ ω, ‖G ω‖ ^ 2 ∂μ +
        (C + 24) / ((n : ℝ) + 1) + ((n : ℝ) + 1)⁻¹ * ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
        rw [integral_add (f := fun ω ↦ (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) *
            ‖G ω‖ ^ 2 + ((C + 24) / ((n : ℝ) + 1)) + ⟪noiseFactor α (1 / 2) n (G ω), U ω⟫)
            (i3.add i0) (i2.const_mul _), integral_add i3 i0, h0,
          integral_add (i1.const_mul _) (integrable_const _), integral_const_mul,
          integral_const_mul, integral_const, probReal_univ, one_smul, add_zero]
    _ ≤ (1 - 1 / 2 / ((n : ℝ) + 1) + 48 / (n : ℝ) ^ 2) * ∫ ω, ‖G ω‖ ^ 2 ∂μ +
        (C + 24) / ((n : ℝ) + 1) + ((n : ℝ) + 1)⁻¹ * K := by
        gcongr
        exact hK _
    _ = _ := by ring

/-- **Lemma 2.3.** On the critical line, `sup_n 𝔼[‖S_n / √n‖²] < ∞`. -/
theorem exists_integral_norm_sq_rescaled_le {β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : IsDrift μ X hX (nonlinearDrift α β X)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∫ ω, ‖rescaled (1 / 2) X n ω‖ ^ 2 ∂μ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := integral_norm_sq_rescaled_succ_le hα hα1 hβ hm h
  refine exists_forall_le_of_recursion (a := fun n ↦ ∫ ω, ‖rescaled (1 / 2) X n ω‖ ^ 2 ∂μ)
    (c := 1 / 4) (C := C) (n₀ := 384) (by norm_num) (by norm_num) fun n hn ↦ ?_
  have hn0 : (384 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ ∫ ω, ‖rescaled (1 / 2) X n ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  refine (hC n (by omega)).trans ?_
  gcongr ?_ * _ + _
  have h2 : 48 / (n : ℝ) ^ 2 ≤ 1 / 4 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1 / 2 / ((n : ℝ) + 1) = 1 / 4 / ((n : ℝ) + 1) + 1 / 4 / ((n : ℝ) + 1) := by ring
  linarith

omit [IsProbabilityMeasure μ] in
/-- The remainder in the recursion for `G_j` is at most `2 (1 + ‖G_j‖) / (j (j+1))`. -/
theorem norm_rescaled_succ_sub_le {β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : β = (α + 1) / 2) {j : ℕ}
    (hj1 : 1 ≤ j) (ω : Ω) :
    ‖rescaled (1 / 2) X (j + 1) ω - rescaled (1 / 2) X j ω -
      ((j : ℝ) + 1)⁻¹ • limitDrift α (rescaled (1 / 2) X j ω) -
        (Real.sqrt ((j : ℝ) + 1))⁻¹ • noise X (nonlinearDrift α β X) (j + 1) ω‖ ≤
      2 / (j * (j + 1)) * (1 + ‖rescaled (1 / 2) X j ω‖) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : (Real.sqrt ((j : ℝ) + 1))⁻¹ = ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hj2.le]
  rw [rescaled_succ (β := β) (by rw [hβ]; ring) hj1 ω, h1, smul_add]
  generalize rescaled (1 / 2) X j ω = G
  have h0 : limitDrift α G = rescaledField α (1 / 2) G := rfl
  have h2 : G + (((j : ℝ) + 1)⁻¹ • rescaledField α (1 / 2) G +
      ((j : ℝ) + 1)⁻¹ • remainder α (1 / 2) j G) +
        ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) • noise X (nonlinearDrift α β X) (j + 1) ω - G -
          ((j : ℝ) + 1)⁻¹ • limitDrift α G -
            ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) • noise X (nonlinearDrift α β X) (j + 1) ω =
      ((j : ℝ) + 1)⁻¹ • remainder α (1 / 2) j G := by
    rw [h0]
    abel
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := norm_remainder_le hα (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj1 G
  have h4 : ‖G‖ ^ α ≤ 1 + ‖G‖ := by
    rw [← norm_driftField hα]
    exact norm_driftField_le hα hα1.le G
  calc ((j : ℝ) + 1)⁻¹ * ‖remainder α (1 / 2) j G‖
      ≤ ((j : ℝ) + 1)⁻¹ * ((2 * (1 + ‖G‖)) / j) := by
        gcongr
        refine h3.trans (div_le_div_of_nonneg_right ?_ hj0.le)
        linarith [norm_nonneg G]
    _ = 2 / (j * (j + 1)) * (1 + ‖G‖) := by
        field_simp

omit [IsProbabilityMeasure μ] in
/-- `‖D_j‖² ≤ 2 (1 + ‖G_j‖²) / j` on the critical line. -/
theorem norm_nonlinearDrift_sq_le_div {β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : β = (α + 1) / 2)
    {j : ℕ} (hj1 : 1 ≤ j) (ω : Ω) :
    ‖nonlinearDrift α β X j ω‖ ^ 2 ≤ 2 / j * (1 + ‖rescaled (1 / 2) X j ω‖ ^ 2) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have h2 : ‖nonlinearDrift α β X j ω‖ =
      (j : ℝ) ^ (-(1 / 2 : ℝ)) * ‖rescaled (1 / 2) X j ω‖ ^ α := by
    rw [norm_nonlinearDrift hα, norm_rescaled,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hj0.le,
      ← mul_assoc, ← Real.rpow_add hj0, ← Real.rpow_neg hj0.le, hβ]
    congr 2
    ring
  have h3 : ((j : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (j : ℝ)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hj0.le, ← Real.rpow_neg_one]
    norm_num
  rw [h2, mul_pow, h3]
  generalize rescaled (1 / 2) X j ω = G
  have h4 : ‖G‖ ^ α ≤ 1 + ‖G‖ := by
    rw [← norm_driftField hα]
    exact norm_driftField_le hα hα1.le G
  calc (j : ℝ)⁻¹ * (‖G‖ ^ α) ^ 2 ≤ (j : ℝ)⁻¹ * (1 + ‖G‖) ^ 2 := by gcongr
    _ ≤ (j : ℝ)⁻¹ * (2 * (1 + ‖G‖ ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (1 - ‖G‖)]
    _ = 2 / j * (1 + ‖G‖ ^ 2) := by ring

/-- The conditional covariance matrix of the noise is `Sig` up to `2 (1 + ‖G_j‖²) / j`. -/
theorem NonlinearAssumption.abs_condExp_noise_mul_sub_le {β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) {j : ℕ} (hj1 : 1 ≤ j) (a b : Fin d) :
    ∀ᵐ ω ∂μ, |(μ[fun ω ↦ noise X (nonlinearDrift α β X) (j + 1) ω a *
      noise X (nonlinearDrift α β X) (j + 1) ω b | history X hX j]) ω - Sig a b| ≤
        2 / j * (1 + ‖rescaled (1 / 2) X j ω‖ ^ 2) := by
  filter_upwards [h.condExp_noise_mul hm hj1 a b] with ω hω
  rw [hω, sub_sub_cancel_left, abs_neg, abs_mul]
  have h2 := PiLp.norm_apply_le (nonlinearDrift α β X j ω) a
  have h3 := PiLp.norm_apply_le (nonlinearDrift α β X j ω) b
  rw [Real.norm_eq_abs] at h2 h3
  refine le_trans ?_ (norm_nonlinearDrift_sq_le_div hα hα1 hβ hj1 ω)
  rw [sq]
  exact mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)

/-- On the critical line the rescaled walk is a diffusion scheme. -/
theorem NonlinearAssumption.diffusionScheme {β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    DiffusionScheme μ (fun _ ↦ history X hX) α Sig (fun _ j ↦ rescaled (1 / 2) X j)
      fun _ j ↦ noise X (nonlinearDrift α β X) j where
  measurable _ j _ := measurable_rescaled_history hX _ j
  measurable_noise _ j _ := (h.isDrift hm).measurable_noise (j + 1)
  measurable_drift _ hn j hj := by
    have h1 : (√((j : ℝ) + 1))⁻¹ = ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
    have h2 : (fun ω ↦ rescaled (1 / 2) X (j + 1) ω - rescaled (1 / 2) X j ω -
        (√((j : ℝ) + 1))⁻¹ • noise X (nonlinearDrift α β X) (j + 1) ω) = fun ω ↦
          ((j : ℝ) + 1)⁻¹ • (rescaledField α (1 / 2) (rescaled (1 / 2) X j ω) +
            remainder α (1 / 2) j (rescaled (1 / 2) X j ω)) := by
      funext ω
      rw [rescaled_succ (β := β) (by rw [hβ]; ring) (hn.trans hj) ω, h1]
      abel
    rw [h2]
    exact Measurable.const_smul (M := ℝ) (((measurable_rescaledField α (1 / 2)).add
      (measurable_remainder α (1 / 2) j)).comp (measurable_rescaled_history hX _ j)) _
  recursion := ⟨2, zero_le_two, fun _ hn _ hj ω ↦
    norm_rescaled_succ_sub_le hα hα1 hβ (hn.trans hj) ω⟩
  condExp_noise _ _ j _ := (h.isDrift hm).condExp_noise hm j
  condExp_noise_mul := ⟨2, zero_le_two, fun _ hn _ hj a b ↦
    h.abs_condExp_noise_mul_sub_le hα hα1 hβ hm (hn.trans hj) a b⟩
  noise_moment := by
    obtain ⟨p, hp, K, hK0, hK⟩ := (h.isDrift hm).exists_integral_noise_rpow_le hm
    exact ⟨p, hp, K, hK0, fun n _ j _ ↦ hK (j + 1)⟩
  moment := by
    obtain ⟨K, hK0, hK⟩ := exists_integral_norm_sq_rescaled_le hα hα1 hβ hm (h.isDrift hm)
    exact ⟨K, hK0, fun n _ j _ ↦
      ⟨(hm.memLp_two_rescaled hX _ j).integrable_norm_pow two_ne_zero, hK j⟩⟩

end RWSD
