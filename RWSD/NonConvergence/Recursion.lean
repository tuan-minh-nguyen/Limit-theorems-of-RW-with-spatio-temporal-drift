module

public import RWSD.Model
public import RWSD.NonConvergence.Cantelli

/-! # Noisy recursions

We consider processes in `ℝ^d` that satisfy the recursion `G_{k+1} = P_k + Z_k + U_k`. Here `P_k` is
measurable with respect to `ℱ_k`, the noise `Z_k` is conditionally centred, and `U_k` is an error
term. The size of the noise is measured by the tails `a_n = ∑_{k ≥ n} b_k` of a convergent series:
we assume that `‖Z_k‖² ≤ L a_n` for `k ≥ n`.

This file contains the definitions, two inequalities for `‖G_k‖²` and `‖G_k‖` along a path, and
estimates for the conditional second moments of the noise. -/

@[expose] public section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace RWSD.NonConvergence

/-! ### Tails of a series -/

/-- The tail `a_n = ∑_{k ≥ n} b_k` of a series. -/
noncomputable def tailSum (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' i, b (n + i)

section TailSum

variable {b : ℕ → ℝ}

theorem summable_tail (hb : Summable b) (n : ℕ) : Summable fun i ↦ b (n + i) :=
  hb.comp_injective (add_right_injective n)

theorem sum_Ico_le_tailSum (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b) (n M : ℕ) :
    ∑ k ∈ Finset.Ico n M, b k ≤ tailSum b n := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact (summable_tail hb n).sum_le_tsum _ fun _ _ ↦ hb0 _

theorem tendsto_sum_Ico_tailSum (hb : Summable b) (n : ℕ) :
    Tendsto (fun M ↦ ∑ k ∈ Finset.Ico n M, b k) atTop (𝓝 (tailSum b n)) := by
  simp_rw [Finset.sum_Ico_eq_sum_range]
  exact (summable_tail hb n).tendsto_sum_tsum_nat.comp (tendsto_sub_atTop_nat n)

theorem tendsto_tailSum (b : ℕ → ℝ) : Tendsto (tailSum b) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add b).congr fun n ↦ ?_
  simp only [tailSum, add_comm]

end TailSum

/-! ### Two inequalities along a path -/

section Pathwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `‖p + z‖ ≤ κ`, then `‖p + z + u‖² ≥ ‖p‖² + 2 ⟪p, z⟫ + ‖z‖² - 2 κ ‖u‖`. -/
theorem norm_sq_add_sub_le {p z u : E} {κ : ℝ} (h : ‖p + z‖ ≤ κ) :
    ‖p‖ ^ 2 + (2 * ⟪p, z⟫ + ‖z‖ ^ 2) - 2 * κ * ‖u‖ ≤ ‖p + z + u‖ ^ 2 := by
  have h1 := norm_add_sq_real (p + z) u
  have h2 := norm_add_sq_real p z
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (p + z) u)
  have h4 : ‖p + z‖ * ‖u‖ ≤ κ * ‖u‖ := by gcongr
  nlinarith [sq_nonneg ‖u‖]

/-- We have `‖p + z + u‖ ≥ ‖p‖ + ⟪p / ‖p‖, z⟫ - ‖u‖`. -/
theorem norm_add_inner_sub_le (p z u : E) :
    ‖p‖ + ⟪‖p‖⁻¹ • p, z⟫ - ‖u‖ ≤ ‖p + z + u‖ := by
  have h1 : ‖‖p‖⁻¹ • p‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h2 : ⟪‖p‖⁻¹ • p, p⟫ = ‖p‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖p‖ 0 with h | h
    · simp [h]
    · field_simp
  have h3 : ⟪‖p‖⁻¹ • p, p + z + u⟫ ≤ ‖p + z + u‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
  have h4 : -‖u‖ ≤ ⟪‖p‖⁻¹ • p, u⟫ := neg_le_of_abs_le
    ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1))
  rw [inner_add_right, inner_add_right, h2] at h3
  linarith

variable {g p z u : ℕ → E} {n M : ℕ}

/-- Suppose that `g_{k+1} = p_k + z_k + u_k`, `‖g_k‖ ≤ ‖p_k‖` and `‖p_k + z_k‖ ≤ κ` for `k ≥ n`.
Then `∑_{n ≤ k < M} (2 ⟪p_k, z_k⟫ + ‖z_k‖²) ≤ ‖g_M‖² + 2 κ ∑_{n ≤ k < M} ‖u_k‖`. -/
theorem sum_inner_add_norm_sq_le (hrec : ∀ k ≥ n, g (k + 1) = p k + z k + u k)
    (hgp : ∀ k ≥ n, ‖g k‖ ≤ ‖p k‖) {κ : ℝ} (hκ : ∀ k ≥ n, ‖p k + z k‖ ≤ κ) (hM : n ≤ M) :
    ∑ k ∈ Finset.Ico n M, (2 * ⟪p k, z k⟫ + ‖z k‖ ^ 2) ≤
      ‖g M‖ ^ 2 + 2 * κ * ∑ k ∈ Finset.Ico n M, ‖u k‖ := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM, Finset.sum_Ico_succ_top hM, hrec M hM]
    have h1 := norm_sq_add_sub_le (u := u M) (hκ M hM)
    have h2 : ‖g M‖ ^ 2 ≤ ‖p M‖ ^ 2 := by
      gcongr
      exact hgp M hM
    linarith

/-- Suppose that `g_{k+1} = p_k + z_k + u_k` and `‖g_k‖ ≤ ‖p_k‖` for `k ≥ n`. Then
`‖p_n‖ + ∑_{n ≤ k ≤ M} ⟪p_k / ‖p_k‖, z_k⟫ ≤ ‖g_{M+1}‖ + ∑_{n ≤ k ≤ M} ‖u_k‖`. -/
theorem norm_add_sum_inner_le (hrec : ∀ k ≥ n, g (k + 1) = p k + z k + u k)
    (hgp : ∀ k ≥ n, ‖g k‖ ≤ ‖p k‖) (hM : n ≤ M) :
    ‖p n‖ + ∑ k ∈ Finset.Ico n (M + 1), ⟪‖p k‖⁻¹ • p k, z k⟫ ≤
      ‖g (M + 1)‖ + ∑ k ∈ Finset.Ico n (M + 1), ‖u k‖ := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton, hrec n le_rfl]
    linarith [norm_add_inner_sub_le (p n) (z n) (u n)]
  | succ M hM ih =>
    have hM' : n ≤ M + 1 := hM.trans M.le_succ
    rw [Finset.sum_Ico_succ_top hM', Finset.sum_Ico_succ_top hM' (fun k ↦ ‖u k‖), hrec _ hM']
    linarith [norm_add_inner_sub_le (p (M + 1)) (z (M + 1)) (u (M + 1)), hgp _ hM']

end Pathwise

/-! ### Noisy recursions -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0} {d : ℕ}
  {b : ℕ → ℝ} {L : ℝ} {n₀ : ℕ} {G P Z U : ℕ → Ω → Vec d}

/-- The process `G` satisfies `G_{k+1} = P_k + Z_k + U_k` for `k ≥ n₀`, where `P_k` is measurable
with respect to `ℱ_k`, the noise `Z_k` satisfies `𝔼[Z_k | ℱ_k] = 0`, and almost surely
`‖Z_k‖² ≤ L a_n` for `k ≥ n ≥ n₀`. Here `a_n = ∑_{k ≥ n} b_k > 0`. -/
structure NoisyRecursion (μ : Measure Ω) (ℱ : Filtration ℕ m0) (b : ℕ → ℝ) (L : ℝ) (n₀ : ℕ)
    (G P Z U : ℕ → Ω → Vec d) : Prop where
  measurable_state : ∀ k, Measurable[ℱ k] (G k)
  measurable_pred : ∀ k, Measurable[ℱ k] (P k)
  measurable_noise : ∀ k, Measurable[ℱ (k + 1)] (Z k)
  measurable_error : ∀ k, Measurable[ℱ (k + 1)] (U k)
  recursion : ∀ k ≥ n₀, ∀ ω, G (k + 1) ω = P k ω + Z k ω + U k ω
  nonneg : ∀ k, 0 ≤ b k
  summable : Summable b
  tailSum_pos : ∀ n ≥ n₀, 0 < tailSum b n
  condExp_noise : ∀ k ≥ n₀, μ[Z k | ℱ k] =ᵐ[μ] 0
  const_nonneg : 0 ≤ L
  norm_noise_sq_le : ∀ n ≥ n₀, ∀ k ≥ n, ∀ᵐ ω ∂μ, ‖Z k ω‖ ^ 2 ≤ L * tailSum b n

/-- The conditional second moment `W_k = 𝔼[‖Z_k‖² | ℱ_k]` of the noise. -/
noncomputable def condSq (μ : Measure Ω) (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → Vec d) (k : ℕ) :
    Ω → ℝ :=
  μ[fun ω ↦ ‖Z k ω‖ ^ 2 | ℱ k]

theorem stronglyMeasurable_condSq (k : ℕ) : StronglyMeasurable[ℱ k] (condSq μ ℱ Z k) :=
  stronglyMeasurable_condExp

theorem integrable_condSq (k : ℕ) : Integrable (condSq μ ℱ Z k) μ :=
  integrable_condExp

theorem condSq_nonneg (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ condSq μ ℱ Z k ω :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ by positivity)

namespace NoisyRecursion

section Moments

variable [IsFiniteMeasure μ] (h : NoisyRecursion μ ℱ b L n₀ G P Z U) {k : ℕ} (hk : n₀ ≤ k)

include h hk

theorem memLp_noise : MemLp (Z k) 2 μ := by
  refine MemLp.of_bound ((h.measurable_noise k).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (√(L * tailSum b k)) ?_
  filter_upwards [h.norm_noise_sq_le k hk k le_rfl] with ω hω using Real.le_sqrt_of_sq_le hω

theorem integrable_norm_noise_sq : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) μ :=
  (h.memLp_noise hk).integrable_norm_pow two_ne_zero

omit [IsFiniteMeasure μ] hk in
theorem condSq_le {n : ℕ} (hn : n₀ ≤ n) (hnk : n ≤ k) :
    ∀ᵐ ω ∂μ, condSq μ ℱ Z k ω ≤ L * tailSum b n := by
  have h1 : ∀ᵐ ω ∂μ, ‖‖Z k ω‖ ^ 2‖ ≤ L * tailSum b n := by
    filter_upwards [h.norm_noise_sq_le n hn k hnk] with ω hω
    rwa [Real.norm_of_nonneg (by positivity)]
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ k) h1] with ω hω
  exact (le_abs_self _).trans hω

/-- If `W_k ≤ v` on an event `B ∈ ℱ_k`, then `𝔼[‖Z_k‖² ; H ∩ B] ≤ v μ(H)` and
`𝔼[W_k ; H ∩ B] ≤ v μ(H)` for all `H ∈ ℱ_k`. -/
theorem setIntegral_condSq_le {H B : Set Ω} {v : ℝ} (hv : 0 ≤ v) (hH : MeasurableSet[ℱ k] H)
    (hB : MeasurableSet[ℱ k] B) (hBv : ∀ ω ∈ B, condSq μ ℱ Z k ω ≤ v) :
    ∫ ω in H ∩ B, ‖Z k ω‖ ^ 2 ∂μ ≤ v * μ.real H ∧
      ∫ ω in H ∩ B, condSq μ ℱ Z k ω ∂μ ≤ v * μ.real H := by
  have h1 : ∫ ω in H ∩ B, condSq μ ℱ Z k ω ∂μ = ∫ ω in H ∩ B, ‖Z k ω‖ ^ 2 ∂μ :=
    setIntegral_condExp (ℱ.le k) (h.integrable_norm_noise_sq hk) (hH.inter hB)
  have h2 : ∫ ω in H ∩ B, condSq μ ℱ Z k ω ∂μ ≤ v * μ.real H := by
    calc ∫ ω in H ∩ B, condSq μ ℱ Z k ω ∂μ ≤ ∫ _ in H ∩ B, v ∂μ :=
          setIntegral_mono_on (integrable_condSq k).integrableOn integrableOn_const
            (ℱ.le k _ (hH.inter hB)) fun ω hω ↦ hBv ω hω.2
      _ = v * μ.real (H ∩ B) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ v * μ.real H :=
          mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) hv
  exact ⟨h1 ▸ h2, h2⟩

/-- The noise is orthogonal to bounded `ℱ_k`-measurable vectors. -/
theorem condExp_inner_noise {V : Ω → Vec d} (hV : Measurable[ℱ k] V) {κ : ℝ}
    (hκ : ∀ ω, ‖V ω‖ ≤ κ) : μ[fun ω ↦ ⟪V ω, Z k ω⟫ | ℱ k] =ᵐ[μ] 0 := by
  have hZ : Integrable (Z k) μ := (h.memLp_noise hk).integrable one_le_two
  filter_upwards [condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ (E := Vec d)) (ℱ.le k)
    hV.stronglyMeasurable hZ κ (Eventually.of_forall hκ), h.condExp_noise k hk] with ω h1 h2
  refine h1.trans ?_
  rw [h2, Pi.zero_apply, map_zero, Pi.zero_apply]

end Moments

end NoisyRecursion

end RWSD.NonConvergence
