module

public import RWSD.NonConvergence.KeyEstimate
public import RWSD.NonConvergence.Truncation

/-! # Non-convergence to an unstable equilibrium

Let `(G_n)` be an adapted process in `ℝ^d` that satisfies the recursion

`G_{n+1} - G_n = υ_{n+1} F_n + c_{n+1} (ε_{n+1} + r_{n+1})`,

where `(υ_n)` and `(c_n)` are deterministic and nonnegative, `(c_n)` is square summable,
`𝔼[ε_{n+1} | ℱ_n] = 0`, and `(ε_n)` is bounded in `L^p` for some `p > 2`. Suppose that on the event
`Γ` the drift `F_n` points away from the origin if `G_n` is close to the origin, that the
conditional second moments of the noise are bounded from above and from below, and that `(r_n)` is
square summable. We show that almost surely on `Γ` the process `G` does not converge to the origin.

We replace `ε_{k+1}` by the truncated noise `ε̂_{k+1}` and write `G_{k+1} = P_k + Z_k + U_k` with

`P_k = G_k + υ_{k+1} F_k`, `Z_k = c_{k+1} ε̂_{k+1}`, `U_k = c_{k+1} (r_{k+1} + ε_{k+1} - ε̂_{k+1})`.

This is a noisy recursion in the sense of `NoisyRecursion`. We verify that almost surely on
`Γ ∩ {G_n → 0}` the event `goodEvent` occurs at all large times, so that the general result for
noisy recursions applies. -/

public section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace RWSD

variable {d : ℕ}

namespace NonConvergence

/-! ### Sums over the tails -/

private theorem summable_succ {x : ℕ → ℝ} (hx : Summable fun k ↦ x k ^ 2) :
    Summable fun k ↦ x (k + 1) ^ 2 :=
  (summable_nat_add_iff (f := fun k ↦ x k ^ 2) 1).2 hx

/-- Let `(s_k)` be a summable sequence of nonnegative numbers, and suppose that for all large `n` we
have `x_k ≤ A_n s_k` for all `k ≥ n`. Then for every `η > 0` and all large `n` the sums
`∑_{n ≤ k < M} x_k` are at most `η A_n`. -/
theorem eventually_sum_Ico_le {x s A : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs : Summable s)
    (hA : ∀ n, 0 ≤ A n) (h : ∀ᶠ n in atTop, ∀ k ≥ n, x k ≤ A n * s k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ M, ∑ k ∈ Finset.Ico n M, x k ≤ η * A n := by
  filter_upwards [h, (tendsto_tailSum s).eventually_le_const hη] with n h1 h2 M
  calc ∑ k ∈ Finset.Ico n M, x k ≤ ∑ k ∈ Finset.Ico n M, A n * s k :=
        Finset.sum_le_sum fun k hk ↦ h1 k (Finset.mem_Ico.1 hk).1
    _ = A n * ∑ k ∈ Finset.Ico n M, s k := (Finset.mul_sum _ _ _).symm
    _ ≤ A n * η := mul_le_mul_of_nonneg_left ((sum_Ico_le_tailSum hs0 hs n M).trans h2) (hA n)
    _ = η * A n := mul_comm _ _

/-- If `(x_k)` and `(y_k)` are square summable, then for every `η > 0` and all large `n` the sums
`∑_{n ≤ k < M} x_k y_k` are at most `η (∑_{k ≥ n} x_k²)^(1/2)`. -/
theorem eventually_sum_Ico_mul_le {x y : ℕ → ℝ} (hx : Summable fun k ↦ x k ^ 2)
    (hy : Summable fun k ↦ y k ^ 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ M, ∑ k ∈ Finset.Ico n M, x k * y k ≤
      η * √(tailSum (fun k ↦ x k ^ 2) n) := by
  filter_upwards [(tendsto_tailSum fun k ↦ y k ^ 2).eventually_le_const (sq_pos_of_pos hη)]
    with n h1 M
  calc ∑ k ∈ Finset.Ico n M, x k * y k
      ≤ √(∑ k ∈ Finset.Ico n M, x k ^ 2) * √(∑ k ∈ Finset.Ico n M, y k ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(tailSum (fun k ↦ x k ^ 2) n) * √(η ^ 2) := by
        gcongr
        · exact sum_Ico_le_tailSum (fun k ↦ sq_nonneg (x k)) hx n M
        · exact (sum_Ico_le_tailSum (fun k ↦ sq_nonneg (y k)) hy n M).trans h1
    _ = η * √(tailSum (fun k ↦ x k ^ 2) n) := by rw [Real.sqrt_sq hη.le, mul_comm]

/-- The assumption on the coefficients in the form `(k+1) c_{k+1}² ≤ C a_n` for `k ≥ n ≥ n₀`, where
`a_n = ∑_{k > n} c_k²`. -/
theorem exists_mul_sq_le_tailSum {c : ℕ → ℝ} (hsum : Summable fun k ↦ c k ^ 2)
    (hsup : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n + 1,
      (k : ℝ) * c k ^ 2 ≤ C * ∑ j ∈ Finset.Icc (n + 1) (2 * n), c j ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k ≥ n,
      ((k : ℝ) + 1) * c (k + 1) ^ 2 ≤ C * tailSum (fun k ↦ c (k + 1) ^ 2) n := by
  obtain ⟨C, hC⟩ := hsup
  obtain ⟨n₁, h⟩ := eventually_atTop.1 hC
  refine ⟨max C 0, le_max_right _ _, max n₁ 1, le_max_right _ _, fun n hn k hk ↦ ?_⟩
  have h1 := h n ((le_max_left _ _).trans hn) (k + 1) (by omega)
  push_cast at h1
  have h2 : ∑ j ∈ Finset.Icc (n + 1) (2 * n), c j ^ 2 =
      ∑ k ∈ Finset.Ico n (2 * n), c (k + 1) ^ 2 := by
    rw [Finset.sum_Ico_add' (fun j ↦ c j ^ 2) n (2 * n) 1, Finset.Ico_add_one_right_eq_Icc]
  have h3 : ∑ k ∈ Finset.Ico n (2 * n), c (k + 1) ^ 2 ≤ tailSum (fun k ↦ c (k + 1) ^ 2) n :=
    sum_Ico_le_tailSum (fun k ↦ sq_nonneg _) (summable_succ (x := c) hsum) n (2 * n)
  rw [h2] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left h3 (le_max_right _ _)

/-- An elementary inequality for the error of the truncation. -/
private theorem mul_le_sqrt_mul {R c δ τ C a : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h1 : R * δ ≤ τ) (h2 : R ^ 2 * c ^ 2 ≤ C * a) : c * δ ≤ √a * (√C * ((R ^ 2)⁻¹ * τ)) := by
  have h3 : R * c ≤ √C * √a := by
    rw [← Real.sqrt_mul hC]
    exact Real.le_sqrt_of_sq_le (by rwa [mul_pow])
  calc c * δ = (R ^ 2)⁻¹ * ((R * c) * (R * δ)) := by field_simp
    _ ≤ (R ^ 2)⁻¹ * ((√C * √a) * τ) := by gcongr
    _ = √a * (√C * ((R ^ 2)⁻¹ * τ)) := by ring

/-! ### The truncated process -/

section Truncated

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {G F ε r : ℕ → Ω → Vec d} {υ c : ℕ → ℝ}

/-- The process `G` with the truncated noise is a noisy recursion. -/
theorem noisyRecursion_truncatedNoise
    (hG : Adapted ℱ G) (hF : Adapted ℱ F) (hε : Adapted ℱ ε) (hr : Adapted ℱ r)
    (hrec : ∀ n ≥ 1, ∀ ω, G (n + 1) ω - G n ω =
      υ (n + 1) • F n ω + c (n + 1) • (ε (n + 1) ω + r (n + 1) ω))
    (hsum : Summable fun k ↦ c k ^ 2) (hpos : ∀ n ≥ 1, 0 < ∑' k, c (n + 1 + k) ^ 2)
    {C : ℝ} (hC : 0 ≤ C) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hcoef : ∀ n ≥ n₀, ∀ k ≥ n,
      ((k : ℝ) + 1) * c (k + 1) ^ 2 ≤ C * tailSum (fun k ↦ c (k + 1) ^ 2) n) :
    NoisyRecursion μ ℱ (fun k ↦ c (k + 1) ^ 2) (4 * C) n₀ G
      (fun k ω ↦ G k ω + υ (k + 1) • F k ω)
      (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω)
      (fun k ω ↦ c (k + 1) • (r (k + 1) ω + (ε (k + 1) ω - truncatedNoise μ ℱ ε k ω))) where
  measurable_state := hG
  measurable_pred k := (hG k).add ((hF k).const_smul (υ (k + 1)))
  measurable_noise k := (measurable_truncatedNoise (μ := μ) hε k).const_smul (c (k + 1))
  measurable_error k :=
    ((hr (k + 1)).add ((hε (k + 1)).sub (measurable_truncatedNoise (μ := μ) hε k))).const_smul
      (c (k + 1))
  recursion k hk ω := by
    rw [eq_add_of_sub_eq (hrec k (hn₀.trans hk) ω)]
    module
  nonneg k := sq_nonneg _
  summable := summable_succ (x := c) hsum
  tailSum_pos n hn := by
    refine (hpos n (hn₀.trans hn)).trans_eq (tsum_congr fun k ↦ ?_)
    rw [add_right_comm]
  condExp_noise k _ := by
    filter_upwards [condExp_smul (μ := μ) (c (k + 1)) (truncatedNoise μ ℱ ε k) (ℱ k),
      condExp_truncatedNoise (μ := μ) hε k] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  const_nonneg := by positivity
  norm_noise_sq_le n hn k hk := by
    filter_upwards [norm_truncatedNoise_le (μ := μ) (ℱ := ℱ) (ε := ε) k] with ω hω
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    calc ‖c (k + 1) • truncatedNoise μ ℱ ε k ω‖ ^ 2
        = c (k + 1) ^ 2 * ‖truncatedNoise μ ℱ ε k ω‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ c (k + 1) ^ 2 * (2 * √((k : ℝ) + 1)) ^ 2 := by gcongr
      _ = 4 * (((k : ℝ) + 1) * c (k + 1) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hk0]
          ring
      _ ≤ 4 * (C * tailSum (fun k ↦ c (k + 1) ^ 2) n) :=
          mul_le_mul_of_nonneg_left (hcoef n hn k hk) (by norm_num)
      _ = 4 * C * tailSum (fun k ↦ c (k + 1) ^ 2) n := by ring

/-- The conditional second moment of `c_{k+1} ε̂_{k+1}` is at most `c_{k+1}² 𝔼[‖ε_{k+1}‖² | ℱ_k]`
and at least `c_{k+1}² (𝔼[‖ε_{k+1}‖² | ℱ_k] - 2 τ_{k+1})`. -/
theorem condSq_smul_truncatedNoise (hε : Adapted ℱ ε) {k : ℕ} (hε2 : MemLp (ε (k + 1)) 2 μ)
    (hcond : μ[ε (k + 1) | ℱ k] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω ≤
        c (k + 1) ^ 2 * (μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω ∧
      c (k + 1) ^ 2 * ((μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω - 2 * condTail μ ℱ ε k ω) ≤
        condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω := by
  have e : (fun ω ↦ ‖c (k + 1) • truncatedNoise μ ℱ ε k ω‖ ^ 2) =
      (c (k + 1) ^ 2) • fun ω ↦ ‖truncatedNoise μ ℱ ε k ω‖ ^ 2 := by
    funext ω
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul]
  filter_upwards [condExp_smul (μ := μ) (c (k + 1) ^ 2)
    (fun ω ↦ ‖truncatedNoise μ ℱ ε k ω‖ ^ 2) (ℱ k), condExp_norm_truncatedNoise_sq hε hε2 hcond]
    with ω h1 h2
  rw [condSq, e, h1, Pi.smul_apply, smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left h2.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left h2.2 (sq_nonneg _)⟩

/-- Adding a vector `t y` with `t ≥ 0` and `⟪x, y⟫ ≥ 0` does not decrease the norm of `x`. -/
private theorem norm_le_norm_add_smul {x y : Vec d} {t : ℝ} (ht : 0 ≤ t) (h : 0 ≤ ⟪x, y⟫) :
    ‖x‖ ≤ ‖x + t • y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_real, real_inner_smul_right]
  nlinarith [mul_nonneg ht h, sq_nonneg ‖t • y‖]

omit [IsFiniteMeasure μ] in
/-- The estimates along one path: if `G_n → 0`, and if the assumptions of the theorem and the
estimates for the truncated noise hold at `ω`, then `ω` belongs to `goodEvent` at all large
times. -/
theorem eventually_mem_goodEvent {C C₁ C₂ ρ η : ℝ} {n₀ : ℕ} {ω : Ω} (hυ : ∀ n, 0 ≤ υ n)
    (hc : ∀ n, 0 ≤ c n) (hsum : Summable fun k ↦ c k ^ 2) (hC : 0 ≤ C)
    (hcoef : ∀ n ≥ n₀, ∀ k ≥ n,
      ((k : ℝ) + 1) * c (k + 1) ^ 2 ≤ C * tailSum (fun k ↦ c (k + 1) ^ 2) n)
    (hρ : 0 < ρ) (hη : 0 < η) (hlim : Tendsto (fun n ↦ G n ω) atTop (𝓝 0))
    (hr2 : Summable fun k ↦ ‖r k ω‖ ^ 2)
    (hdrift : ∀ᶠ n in atTop, ‖G n ω‖ < 2 * ρ → 0 ≤ ⟪G n ω, F n ω⟫)
    (hvar : ∀ᶠ n in atTop, C₁ ≤ (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ∧
      (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ≤ C₂)
    (hτ0 : ∀ k, 0 ≤ condTail μ ℱ ε k ω)
    (hτ : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * condTail μ ℱ ε k ω)
    (hsq : ∀ᶠ k in atTop, condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω ≤
        c (k + 1) ^ 2 * (μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω ∧
      c (k + 1) ^ 2 * ((μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω - 2 * condTail μ ℱ ε k ω) ≤
        condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω)
    (herr : ∀ᶠ k : ℕ in atTop,
      √((k : ℝ) + 1) * ‖ε (k + 1) ω - truncatedNoise μ ℱ ε k ω‖ ≤ condTail μ ℱ ε k ω) :
    ∀ᶠ n in atTop, ω ∈ goodEvent μ ℱ (fun k ↦ c (k + 1) ^ 2) C₁ (max C₂ 0) η G
      (fun k ω ↦ G k ω + υ (k + 1) • F k ω)
      (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω)
      (fun k ω ↦ c (k + 1) • (r (k + 1) ω + (ε (k + 1) ω - truncatedNoise μ ℱ ε k ω))) n := by
  set a : ℕ → ℝ := tailSum fun k ↦ c (k + 1) ^ 2
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hs0 : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1)⁻¹ * condTail μ ℱ ε k ω := fun k ↦
    mul_nonneg (by positivity) (hτ0 k)
  have hsmall : ∀ᶠ n in atTop, ‖G n ω‖ < 2 * ρ := by
    have : Tendsto (fun n ↦ ‖G n ω‖) atTop (𝓝 0) := by simpa using hlim.norm
    exact this.eventually_lt_const (by positivity)
  -- the sums of `c_{k+1} ‖r_{k+1}‖`
  have e1 := eventually_sum_Ico_mul_le (x := fun k ↦ c (k + 1)) (y := fun k ↦ ‖r (k + 1) ω‖)
    (summable_succ (x := c) hsum) (summable_succ (x := fun k ↦ ‖r k ω‖) hr2) (half_pos hη)
  -- the sums of `c_{k+1} ‖ε_{k+1} - ε̂_{k+1}‖`
  have e2 := eventually_sum_Ico_le (x := fun k ↦ c (k + 1) *
      ‖ε (k + 1) ω - truncatedNoise μ ℱ ε k ω‖)
    (fun k ↦ mul_nonneg (Real.sqrt_nonneg C) (hs0 k)) (hτ.mul_left √C)
    (fun n ↦ Real.sqrt_nonneg (a n)) (by
      filter_upwards [eventually_ge_atTop n₀, eventually_forall_ge_atTop.2 herr] with n h1 h2 k hk
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h3 := mul_le_sqrt_mul (R := √((k : ℝ) + 1)) (c := c (k + 1)) (a := a n)
        (Real.sqrt_pos.2 hk0) (norm_nonneg _) hC (h2 k hk)
        (by rw [Real.sq_sqrt hk0.le]; exact hcoef n h1 k hk)
      rwa [Real.sq_sqrt hk0.le] at h3) (half_pos hη)
  -- the sums of `C₁ c_{k+1}² - W_k`
  have e3 := eventually_sum_Ico_le (x := fun k ↦ C₁ * c (k + 1) ^ 2 -
      condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω)
    (fun k ↦ mul_nonneg (mul_nonneg zero_le_two hC) (hs0 k)) (hτ.mul_left (2 * C)) ha0 (by
      filter_upwards [eventually_ge_atTop n₀, eventually_forall_ge_atTop.2 hsq,
        eventually_forall_ge_atTop.2 hvar] with n h1 h2 h3 k hk
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h4 : c (k + 1) ^ 2 ≤ C * a n * ((k : ℝ) + 1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]
        exact hcoef n h1 k hk
      have h5 := mul_le_mul_of_nonneg_left (h3 k hk).1 (sq_nonneg (c (k + 1)))
      have h6 := mul_le_mul_of_nonneg_right h4 (hτ0 k)
      have h7 := (h2 k hk).2
      linarith) hη
  filter_upwards [hsmall, hdrift, hsq, hvar, e1, e2, e3] with n h1 h2 h3 h4 h5 h6 h7
  refine ⟨norm_le_norm_add_smul (hυ _) (h2 h1), ?_, fun M ↦ ?_, h7⟩
  · refine h3.1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h4.2.trans (le_max_left _ _)) (sq_nonneg _)
  · calc ∑ k ∈ Finset.Ico n M,
          ‖c (k + 1) • (r (k + 1) ω + (ε (k + 1) ω - truncatedNoise μ ℱ ε k ω))‖
        ≤ ∑ k ∈ Finset.Ico n M, (c (k + 1) * ‖r (k + 1) ω‖ +
            c (k + 1) * ‖ε (k + 1) ω - truncatedNoise μ ℱ ε k ω‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hc _), ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hc _)
      _ ≤ η / 2 * √(a n) + η / 2 * √(a n) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (h5 M) (h6 M)
      _ = η * √(a n) := by ring

end Truncated

end NonConvergence

/-! ### The theorem -/

namespace NonConvergence

/-- The theorem below for processes that satisfy the recursion for every `ω`. -/
theorem measure_inter_tendsto_zero_eq_zero_of_forall {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {G F ε r : ℕ → Ω → Vec d}
    {υ c : ℕ → ℝ}
    (hG : Adapted ℱ G) (hF : Adapted ℱ F) (hε : Adapted ℱ ε) (hr : Adapted ℱ r)
    (hυ : ∀ n, 0 ≤ υ n) (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n ≥ 1, ∀ ω, G (n + 1) ω - G n ω =
      υ (n + 1) • F n ω + c (n + 1) • (ε (n + 1) ω + r (n + 1) ω))
    (hsum : Summable fun k ↦ c k ^ 2) (hpos : ∀ n ≥ 1, 0 < ∑' k, c (n + 1 + k) ^ 2)
    (hsup : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n + 1,
      (k : ℝ) * c k ^ 2 ≤ C * ∑ j ∈ Finset.Icc (n + 1) (2 * n), c j ^ 2)
    (hcond : ∀ n ≥ 1, μ[ε (n + 1) | ℱ n] =ᵐ[μ] 0)
    (hmom : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ) < ∞)
    {Γ : Set Ω} (hΓ : MeasurableSet[⨆ n, ℱ n] Γ) {ρ C₁ C₂ : ℝ} (hρ : 0 < ρ) (hC₁ : 0 < C₁)
    (hΓr : ∀ᵐ ω ∂μ, ω ∈ Γ → Summable fun k ↦ ‖r k ω‖ ^ 2)
    (hΓF : ∀ᵐ ω ∂μ, ω ∈ Γ → ∀ᶠ n in atTop,
      (‖G n ω‖ < 2 * ρ → 0 ≤ ⟪G n ω, F n ω⟫) ∧ υ (n + 1) * ‖F n ω‖ < ρ)
    (hΓε : ∀ᵐ ω ∂μ, ω ∈ Γ → ∀ᶠ n in atTop,
      C₁ ≤ (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ∧ (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ≤ C₂) :
    μ (Γ ∩ {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)}) = 0 := by
  obtain ⟨C, hC, n₀, hn₀, hcoef⟩ := exists_mul_sq_le_tailSum hsum hsup
  obtain ⟨p, hp, hmom⟩ := hmom
  obtain ⟨K, hK⟩ := exists_integral_rpow_le (fun n ↦ hε.measurable (i := n)) hp hmom
  have hK' : ∀ n ≥ 1, Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ ∧ ∫ ω, ‖ε n ω‖ ^ p ∂μ ≤ K :=
    fun n hn ↦ (hK n hn).2
  have h := noisyRecursion_truncatedNoise (μ := μ) hG hF hε hr hrec hsum hpos hC hn₀ hcoef
  refine h.measure_inter_tendsto_eq_zero (C₂ := max C₂ 0) hC₁ (le_max_right _ _) hΓ fun η hη ↦ ?_
  have hsq : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 ≤ k →
      (condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω ≤
        c (k + 1) ^ 2 * (μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω ∧
      c (k + 1) ^ 2 * ((μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω - 2 * condTail μ ℱ ε k ω) ≤
        condSq μ ℱ (fun k ω ↦ c (k + 1) • truncatedNoise μ ℱ ε k ω) k ω) ∧
      (‖ε (k + 1) ω‖ ≤ √((k : ℝ) + 1) →
        √((k : ℝ) + 1) * ‖ε (k + 1) ω - truncatedNoise μ ℱ ε k ω‖ ≤ condTail μ ℱ ε k ω) :=
    ae_all_iff.2 fun k ↦ by
      by_cases hk : 1 ≤ k
      · have hk2 : MemLp (ε (k + 1)) 2 μ := (hK (k + 1) (by omega)).1
        filter_upwards [condSq_smul_truncatedNoise (c := c) hε hk2 (hcond k hk),
          sqrt_mul_norm_sub_truncatedNoise_le hε hk2 (hcond k hk)] with ω h1 h2 _
        exact ⟨h1, h2⟩
      · exact Eventually.of_forall fun ω hk' ↦ absurd hk' hk
  filter_upwards [hΓr, hΓF, hΓε, hsq, ae_all_iff.2 (condTail_nonneg (μ := μ) (ℱ := ℱ) (ε := ε)),
    ae_summable_condTail (ℱ := ℱ) hp hK',
    ae_eventually_norm_le_sqrt (fun n ↦ hε.measurable (i := n)) (fun n hn ↦ (hK n hn).1) hp hK']
    with ω h1 h2 h3 h4 h5 h6 h7 hωΓ hlim
  refine eventually_mem_goodEvent hυ hc hsum hC hcoef hρ hη hlim (h1 hωΓ)
    ((h2 hωΓ).mono fun n hn ↦ hn.1) (h3 hωΓ) h5 h6 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk using (h4 k hk).1
  · filter_upwards [eventually_ge_atTop 1, h7] with k hk hk' using (h4 k hk).2 hk'

end NonConvergence

open NonConvergence in
/-- **Non-convergence to an unstable equilibrium.** Let `G_{n+1} - G_n = υ_{n+1} F_n +
c_{n+1} (ε_{n+1} + r_{n+1})` almost surely for `n ≥ 1`, where all processes are adapted, `(υ_n)` and
`(c_n)` are deterministic and nonnegative, `0 < ∑_{k > n} c_k² < ∞` for `n ≥ 1`, and
`sup_{k > n} k c_k² = O(∑_{n < k ≤ 2n} c_k²)`. Suppose that `𝔼[ε_{n+1} | ℱ_n] = 0` for `n ≥ 1` and
`sup_n 𝔼[‖ε_n‖^p] < ∞` for some `p > 2`. Let `Γ` be an event of the limiting `σ`-algebra such that
almost surely on `Γ` we have `∑_k ‖r_k‖² < ∞` and, for all large `n`,

* `⟪G_n, F_n⟫ ≥ 0` if `‖G_n‖ < 2 ρ`, and `υ_{n+1} ‖F_n‖ < ρ`;
* `C₁ ≤ 𝔼[‖ε_{n+1}‖² | ℱ_n] ≤ C₂`.

Then `μ(Γ ∩ {G_n → 0}) = 0`. -/
theorem measure_inter_tendsto_zero_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {G F ε r : ℕ → Ω → Vec d} {υ c : ℕ → ℝ}
    (hG : Adapted ℱ G) (hF : Adapted ℱ F) (hε : Adapted ℱ ε) (hr : Adapted ℱ r)
    (hυ : ∀ n, 0 ≤ υ n) (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n ≥ 1, ∀ᵐ ω ∂μ, G (n + 1) ω - G n ω =
      υ (n + 1) • F n ω + c (n + 1) • (ε (n + 1) ω + r (n + 1) ω))
    (hsum : Summable fun k ↦ c k ^ 2) (hpos : ∀ n ≥ 1, 0 < ∑' k, c (n + 1 + k) ^ 2)
    (hsup : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n + 1,
      (k : ℝ) * c k ^ 2 ≤ C * ∑ j ∈ Finset.Icc (n + 1) (2 * n), c j ^ 2)
    (hcond : ∀ n ≥ 1, μ[ε (n + 1) | ℱ n] =ᵐ[μ] 0)
    (hmom : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ) < ∞)
    {Γ : Set Ω} (hΓ : MeasurableSet[⨆ n, ℱ n] Γ) {ρ C₁ C₂ : ℝ} (hρ : 0 < ρ) (hC₁ : 0 < C₁)
    (hΓr : ∀ᵐ ω ∂μ, ω ∈ Γ → Summable fun k ↦ ‖r k ω‖ ^ 2)
    (hΓF : ∀ᵐ ω ∂μ, ω ∈ Γ → ∀ᶠ n in atTop,
      (‖G n ω‖ < 2 * ρ → 0 ≤ ⟪G n ω, F n ω⟫) ∧ υ (n + 1) * ‖F n ω‖ < ρ)
    (hΓε : ∀ᵐ ω ∂μ, ω ∈ Γ → ∀ᶠ n in atTop,
      C₁ ≤ (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ∧ (μ[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ≤ C₂) :
    μ (Γ ∩ {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)}) = 0 := by
  -- we replace `G` by a process that satisfies the recursion for every `ω`
  set G' : ℕ → Ω → Vec d := fun n ω ↦ if n = 0 then G 0 ω else
    G 1 ω + ∑ k ∈ Finset.Ico 1 n, (υ (k + 1) • F k ω + c (k + 1) • (ε (k + 1) ω + r (k + 1) ω))
    with hG'
  have h1 : ∀ n ≥ 1, ∀ ω, G' n ω = G 1 ω +
      ∑ k ∈ Finset.Ico 1 n, (υ (k + 1) • F k ω + c (k + 1) • (ε (k + 1) ω + r (k + 1) ω)) :=
    fun n hn ω ↦ if_neg (Nat.one_le_iff_ne_zero.1 hn)
  have h2 : Adapted ℱ G' := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [hG', if_true] using hG 0
    · rw [show G' n = _ from funext (h1 n hn)]
      refine ((hG 1).mono (ℱ.mono hn) le_rfl).add (Finset.measurable_fun_sum _ fun k hk ↦ ?_)
      have hk' : k + 1 ≤ n := (Finset.mem_Ico.1 hk).2
      have h2 : Measurable[ℱ n] (F k) := (hF k).mono (ℱ.mono (by omega)) le_rfl
      have h3 : Measurable[ℱ n] (ε (k + 1)) := (hε (k + 1)).mono (ℱ.mono hk') le_rfl
      have h4 : Measurable[ℱ n] (r (k + 1)) := (hr (k + 1)).mono (ℱ.mono hk') le_rfl
      exact (h2.const_smul (υ (k + 1))).add ((h3.add h4).const_smul (c (k + 1)))
  have h3 : ∀ᵐ ω ∂μ, ∀ n, G' n ω = G n ω := by
    have h4 : ∀ᵐ ω ∂μ, ∀ n ≥ 1, G (n + 1) ω - G n ω =
        υ (n + 1) • F n ω + c (n + 1) • (ε (n + 1) ω + r (n + 1) ω) :=
      ae_all_iff.2 fun n ↦ by
        by_cases hn : 1 ≤ n
        · filter_upwards [hrec n hn] with ω hω _ using hω
        · exact Eventually.of_forall fun ω hn' ↦ absurd hn' hn
    filter_upwards [h4] with ω hω n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hG', if_true]
    · induction n, hn using Nat.le_induction with
      | base => rw [h1 1 le_rfl, Finset.Ico_self, Finset.sum_empty, add_zero]
      | succ n hn ih =>
        rw [h1 (n + 1) (by omega), Finset.sum_Ico_succ_top hn, ← add_assoc, ← h1 n hn, ih,
          ← hω n hn, add_sub_cancel]
  have h4 := measure_inter_tendsto_zero_eq_zero_of_forall (G := G') h2 hF hε hr hυ hc
    (fun n hn ω ↦ by
      rw [h1 (n + 1) (by omega), Finset.sum_Ico_succ_top hn, ← add_assoc, ← h1 n hn,
        add_sub_cancel_left]) hsum hpos hsup hcond hmom hΓ hρ hC₁ hΓr
    (by filter_upwards [h3, hΓF] with ω hω h5 using by simpa only [hω] using h5) hΓε
  rw [← h4]
  refine measure_congr ?_
  filter_upwards [h3] with ω hω
  exact propext (and_congr_right fun _ ↦ (tendsto_congr hω).symm)

end RWSD
