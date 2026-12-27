module

public import RWSD.Linear.CovarianceIntegral
public import RWSD.Linear.Sums

/-! # The covariance matrix in the supercritical case

Let `A` be a real matrix whose eigenvalues have real parts greater than `1/2`. We show that
`(1/n) ∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges to `Ξ = ∫_1^∞ t^(-A) K t^(-Aᵀ) dt`, and
that `Ξ` is the unique solution of the Lyapunov equation `(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K`.

As in the manuscript, the terms with `k > Ln` and the integral over `(L, ∞)` are bounded by
`C L^(1-2b)`, where `1/2 < b < min Re z`. On `[1, L]` we use equation (66). We let first `n → ∞` and
then `L → ∞`. -/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ℝ}

private theorem integrableOn_Ioi_rpow (hb : 1 / 2 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(2 * b))) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) one_pos

/-- If the eigenvalues of `A` have real parts greater than `b`, then `‖t^(-A)‖ ≤ C t^(-b)` for all
`t ≥ 1`. -/
theorem exists_norm_exp_neg_log_le_of_one_le (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-b) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_smul_le hb
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  have h1 := hC (Real.log t) (Real.log_nonneg ht)
  rwa [mul_comm (-b), ← Real.rpow_def_of_pos (by linarith)] at h1

/-- If `‖Φ(n) Φ(k)⁻¹‖ ≤ C (k/n)^(-b)` for `k ≥ n`, then
`‖Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ‖ ≤ C² ‖K‖ n^(2b) k^(-2b)`. -/
theorem norm_covTerm_le_of_ge {C : ℝ}
    (hC : ∀ n k : ℕ, 1 ≤ n → n ≤ k → ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((k : ℝ) / n) ^ (-b))
    (K : Matrix ι ι ℝ) {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    ‖covTerm A K n k‖ ≤ C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * b) * (k : ℝ) ^ (-(2 * b)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hn.trans hk
  calc ‖covTerm A K n k‖ ≤ (C * ((k : ℝ) / n) ^ (-b)) ^ 2 * ‖K‖ := by
        refine (norm_covTerm_le _ _ _ _).trans ?_
        gcongr
        exact hC n k hn hk
    _ = _ := by
        rw [mul_pow, ← rpow_neg_two_mul (by positivity), Real.div_rpow hk0.le hn0.le,
          Real.rpow_neg hn0.le (2 * b), div_inv_eq_mul]
        ring

/-- The series `∑_{k > m} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` converges for `m ≥ n ≥ 1`. -/
theorem summable_covTerm {C : ℝ} (hb : 1 / 2 < b)
    (hC : ∀ n k : ℕ, 1 ≤ n → n ≤ k → ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((k : ℝ) / n) ^ (-b))
    (K : Matrix ι ι ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    Summable fun k : ℕ ↦ covTerm A K n (m + k + 1) := by
  have h2 : Summable fun k : ℕ ↦ ((k + (m + 1) : ℕ) : ℝ) ^ (-(2 * b)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-(2 * b))) (m + 1)).2
      (Real.summable_nat_rpow.2 (by linarith))
  refine Summable.of_norm_bounded (h2.mul_left (C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * b))) fun k ↦ ?_
  rw [show m + k + 1 = k + (m + 1) by omega]
  exact norm_covTerm_le_of_ge hC K hn (by omega)

/-- Equation (75) of the manuscript, the sum: if `‖Φ(n) Φ(k)⁻¹‖ ≤ C (k/n)^(-b)` for `k ≥ n`, where
`b > 1/2`, then `(1/n) ∑_{k > Ln} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ` is bounded by a multiple of
`(L/2)^(1-2b)`, uniformly in `n`. -/
theorem norm_tsum_covTerm_le {C : ℝ} (hb : 1 / 2 < b)
    (hC : ∀ n k : ℕ, 1 ≤ n → n ≤ k → ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((k : ℝ) / n) ^ (-b))
    (K : Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 1 ≤ L) :
    ‖(n : ℝ)⁻¹ • ∑' k : ℕ, covTerm A K n (⌊L * n⌋₊ + k + 1)‖ ≤
      C ^ 2 * ‖K‖ / (2 * b - 1) * (L / 2) ^ (1 - 2 * b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb2 : 0 < 2 * b - 1 := by linarith
  have hLn : n ≤ ⌊L * n⌋₊ := Nat.le_floor (le_mul_of_one_le_left hn0.le hL)
  -- `⌊Ln⌋ ≥ Ln / 2`
  have h1 : L / 2 * n ≤ (⌊L * n⌋₊ : ℝ) := by
    have h2 := Nat.lt_floor_add_one (L * (n : ℝ))
    have h3 : (1 : ℝ) ≤ (⌊L * n⌋₊ : ℝ) := by exact_mod_cast hn.trans hLn
    linarith
  have h2 : Summable fun k : ℕ ↦ ((⌊L * n⌋₊ + k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := by
    have h3 := (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-(2 * b))) (⌊L * n⌋₊ + 1)).2
      (Real.summable_nat_rpow.2 (by linarith))
    exact h3.congr fun k ↦ by rw [show k + (⌊L * n⌋₊ + 1) = ⌊L * n⌋₊ + k + 1 by omega]
  have h3 : ‖∑' k : ℕ, covTerm A K n (⌊L * n⌋₊ + k + 1)‖ ≤
      C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * b) * ((L / 2 * n) ^ (1 - 2 * b) / (2 * b - 1)) := by
    refine (tsum_of_norm_bounded (h2.mul_left (C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * b))).hasSum
      fun k ↦ norm_covTerm_le_of_ge hC K hn (by omega)).trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ((tsum_rpow_neg_le (by linarith) (hn.trans hLn)).trans ?_)
      (by positivity)
    gcongr ?_ / _
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑' k : ℕ, covTerm A K n (⌊L * n⌋₊ + k + 1)‖
      ≤ (n : ℝ)⁻¹ * (C ^ 2 * ‖K‖ * (n : ℝ) ^ (2 * b) *
          ((L / 2 * n) ^ (1 - 2 * b) / (2 * b - 1))) := by gcongr
    _ = C ^ 2 * ‖K‖ / (2 * b - 1) * (L / 2) ^ (1 - 2 * b) *
          ((n : ℝ)⁻¹ * ((n : ℝ) ^ (2 * b) * (n : ℝ) ^ (1 - 2 * b))) := by
        rw [Real.mul_rpow (by positivity) hn0.le]
        ring
    _ = C ^ 2 * ‖K‖ / (2 * b - 1) * (L / 2) ^ (1 - 2 * b) := by
        rw [← Real.rpow_add hn0, add_sub_cancel, Real.rpow_one, inv_mul_cancel₀ hn0.ne', mul_one]

/-- Equation (75) of the manuscript, the integral: if `‖t^(-A)‖ ≤ C t^(-b)` for `t ≥ 1`, where
`b > 1/2`, then the integral of `t^(-A) K t^(-Aᵀ)` over `(L, ∞)` is bounded by a multiple of
`L^(1-2b)`. -/
theorem norm_integral_expConj_Ioi_le {C : ℝ} (hb : 1 / 2 < b)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖NormedSpace.exp ((-Real.log t) • A)‖ ≤ C * t ^ (-b))
    (K : Matrix ι ι ℝ) {L : ℝ} (hL : 1 ≤ L) :
    ‖∫ t in Ioi L, expConj A K (-Real.log t)‖ ≤
      C ^ 2 * ‖K‖ / (2 * b - 1) * L ^ (1 - 2 * b) := by
  have hL0 : 0 < L := by linarith
  have h1 := (integrableOn_expConj K measurableSet_Ioi (Ioi_subset_Ioi hL0.le)
    (integrableOn_Ioi_rpow_of_lt (by linarith) hL0) fun t ht ↦ hC t (hL.trans (le_of_lt ht))).2
  rw [integral_Ioi_rpow_of_lt (by linarith) hL0, neg_add_eq_sub, ← neg_sub (2 * b) 1,
    neg_div_neg_eq, neg_sub] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- If `1/2 < b < min Re z`, then `Ξ = ∫_1^∞ t^(-A) K t^(-Aᵀ) dt` solves the equation
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K`. -/
theorem lyapunov_integral_Ioi (hb : 1 / 2 < b) (hA : ∀ z ∈ eigenvalues A, b < z.re)
    (K : Matrix ι ι ℝ) :
    lyapunov A (∫ t in Ioi (1 : ℝ), expConj A K (-Real.log t)) = -K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_log_le_of_one_le hA
  have hS0 : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hF := (integrableOn_expConj K measurableSet_Ioi hS0 (integrableOn_Ioi_rpow hb)
    fun t ht ↦ hC t (le_of_lt ht)).1
  have hF' : IntegrableOn (fun t ↦ lyapunov A (expConj A K (-Real.log t))) (Ioi 1) := by
    simp only [lyapunov]
    exact (hF.const_mul _).add (hF.mul_const _)
  have hlim : Tendsto (fun t : ℝ ↦ t • expConj A K (-Real.log t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ C ^ 2 * ‖K‖ * t ^ (-(2 * b - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < 2 * b - 1 by linarith)).const_mul
        (C ^ 2 * ‖K‖)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖expConj A K (-Real.log t)‖ ≤ t * ((C * t ^ (-b)) ^ 2 * ‖K‖) := by
          gcongr
          refine (norm_expConj_le _ _ _).trans ?_
          gcongr
          exact hC t ht
      _ = C ^ 2 * ‖K‖ * t ^ (-(2 * b - 1)) := by
          rw [show -(2 * b - 1) = 1 + -(2 * b) by ring, Real.rpow_add ht0, Real.rpow_one,
            rpow_neg_two_mul ht0]
          ring
  have h4 := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : 1 ≤ t) ↦ hasDerivAt_smul_expConj_neg_log A K (by linarith)) hF' hlim
  rw [lyapunov_integral A hF, h4]
  simp

/-- The equation `(I/2 - A) Δ + Δ (I/2 - Aᵀ) = 0` has only the solution `Δ = 0` if the eigenvalues
of `A` have real parts greater than `1/2`. -/
theorem eq_zero_of_lyapunov_eq_zero_of_lt_re (hA : ∀ z ∈ eigenvalues A, 1 / 2 < z.re)
    {Δ : Matrix ι ι ℝ} (h : lyapunov A Δ = 0) : Δ = 0 := by
  obtain ⟨b, hb, hAb⟩ := exists_gt_of_lt_re hA
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_smul_le hAb
  refine eq_zero_of_lyapunov_eq_zero h (l := atTop) (u := fun s ↦ -s) ?_
  have h1 : Tendsto (fun s : ℝ ↦ C ^ 2 * Real.exp (-((2 * b - 1) * s))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ (2 * b - 1) * s) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (C ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun s ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 0] with s hs
  calc Real.exp (- -s) * ‖NormedSpace.exp ((-s) • A)‖ ^ 2
      ≤ Real.exp (- -s) * (C * Real.exp (-b * s)) ^ 2 := by
        gcongr
        exact hC s hs
    _ = C ^ 2 * Real.exp (-((2 * b - 1) * s)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- `∑_{k > n} f(k) = ∑_{n < k ≤ m} f(k) + ∑_{k > m} f(k)` for `m ≥ n`. -/
theorem tsum_nat_eq_sum_Ioc_add {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {n m : ℕ}
    (hnm : n ≤ m) (hf : Summable fun k ↦ f (n + k + 1)) :
    ∑' k, f (n + k + 1) = ∑ k ∈ Finset.Ioc n m, f k + ∑' k, f (m + k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have h1 : ∑ k ∈ Finset.Ioc n (n + j), f k = ∑ k ∈ Finset.range j, f (n + k + 1) := by
    clear hf hnm
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]
  rw [h1, ← hf.sum_add_tsum_nat_add j]
  congr 2
  funext k
  congr 1
  omega

/-- **Equation (76)** of the manuscript: if the eigenvalues of `A` have real parts greater than
`1/2`, then `(1/n) ∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → ∫_1^∞ t^(-A) K t^(-Aᵀ) dt`. -/
theorem tendsto_supercritical_covariance {A : Matrix ι ι ℝ}
    (hA : ∀ z ∈ eigenvalues A, 1 / 2 < z.re) (K : Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑' k : ℕ, covTerm A K n (n + k + 1)) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), expConj A K (-Real.log t))) := by
  obtain ⟨b, hb, hAb⟩ := exists_gt_of_lt_re hA
  have hA0 : ∀ z ∈ eigenvalues A, 0 < z.re := fun z hz ↦ by linarith [hA z hz]
  have hb2 : 0 < 2 * b - 1 := by linarith
  obtain ⟨C, -, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge hA0 hAb
  obtain ⟨C', -, hC'⟩ := exists_norm_exp_neg_log_le_of_one_le hAb
  have hint := (integrableOn_expConj K measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
    (integrableOn_Ioi_rpow hb) fun t ht ↦ hC' t (le_of_lt ht)).1
  -- first `n → ∞`, then `L → ∞`
  refine tendsto_of_approximation (l := atTop)
    (x' := fun L n ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Ioc ⌊1 * (n : ℝ)⌋₊ ⌊L * n⌋₊, covTerm A K n k)
    (y' := fun L ↦ ∫ t in (1 : ℝ)..L, expConj A K (-Real.log t))
    (ε := fun L ↦ (C ^ 2 + C' ^ 2) * ‖K‖ / (2 * b - 1) * (L / 2) ^ (1 - 2 * b)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hLn : n ≤ ⌊L * n⌋₊ := Nat.le_floor (le_mul_of_one_le_left (by positivity) hL)
    rw [one_mul, Nat.floor_natCast, ← smul_sub, tsum_nat_eq_sum_Ioc_add hLn
      (summable_covTerm hb hC K hn le_rfl), add_sub_cancel_left]
    refine (norm_tsum_covTerm_le hb hC K hn hL).trans ?_
    have : 0 ≤ (L / 2) ^ (1 - 2 * b) := by positivity
    gcongr
    linarith [sq_nonneg C']
  · filter_upwards [eventually_ge_atTop 1] with L hL
      using tendsto_compact_covariance hA0 K one_pos hL
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have h1 := intervalIntegral.integral_Ioi_sub_Ioi hint hL
    rw [← h1, norm_sub_rev, sub_sub_cancel]
    refine (norm_integral_expConj_Ioi_le hb hC' K hL).trans ?_
    have h2 : L ^ (1 - 2 * b) ≤ (L / 2) ^ (1 - 2 * b) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h3 : 0 ≤ L ^ (1 - 2 * b) := by positivity
    gcongr
    linarith [sq_nonneg C]
  · have h1 : Tendsto (fun L : ℝ ↦ (L / 2) ^ (1 - 2 * b)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop hb2).comp (tendsto_id.atTop_div_const (r := (2 : ℝ))
        zero_lt_two)
      refine h2.congr fun L ↦ ?_
      rw [Function.comp_apply, neg_sub, id]
    simpa using h1.const_mul ((C ^ 2 + C' ^ 2) * ‖K‖ / (2 * b - 1))

/-- The covariance matrix in Theorem 1.2 (b) of the manuscript, which is denoted by `-Ξ` there: if
the eigenvalues of `A` have real parts greater than `1/2`, then
`(I/2 - A) Ξ + Ξ (I/2 - Aᵀ) = -K` has a unique solution `Ξ`, which is positive (semi)definite if `K`
is, and `(1/n) ∑_{k > n} Φ(n) Φ(k)⁻¹ K (Φ(n) Φ(k)⁻¹)ᵀ → Ξ`. -/
theorem exists_supercritical_covariance {A : Matrix ι ι ℝ}
    (hA : ∀ z ∈ eigenvalues A, 1 / 2 < z.re) (K : Matrix ι ι ℝ) :
    ∃ Ξ : Matrix ι ι ℝ, lyapunov A Ξ = -K ∧ (∀ Ξ', lyapunov A Ξ' = -K → Ξ' = Ξ) ∧
      (K.PosSemidef → Ξ.PosSemidef) ∧ (K.PosDef → Ξ.PosDef) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑' k : ℕ,
        (Phi A n * (Phi A (n + k + 1))⁻¹) * K * (Phi A n * (Phi A (n + k + 1))⁻¹).transpose)
        atTop (𝓝 Ξ) := by
  obtain ⟨b, hb, hAb⟩ := exists_gt_of_lt_re hA
  have hA0 : ∀ z ∈ eigenvalues A, 0 < z.re := fun z hz ↦ by linarith [hA z hz]
  have h1 := lyapunov_integral_Ioi hb hAb K
  have h3 := tendsto_supercritical_covariance hA K
  set Ξ : Matrix ι ι ℝ := ∫ t in Ioi (1 : ℝ), expConj A K (-Real.log t) with hΞ
  have h5 : K.PosSemidef → Ξ.PosSemidef := by
    intro hK
    obtain ⟨C, -, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge hA0 hAb
    refine posSemidef_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Matrix.PosSemidef.smul ?_ (by positivity)
    refine posSemidef_of_tendsto (summable_covTerm hb hC K hn le_rfl).hasSum
      (Eventually.of_forall fun s ↦ ?_)
    exact Matrix.posSemidef_sum _ fun k _ ↦ posSemidef_mul_mul_transpose hK _
  refine ⟨Ξ, h1, fun Ξ' h ↦ ?_, h5, fun hK ↦ ?_, h3⟩
  · refine sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero_of_lt_re hA ?_)
    rw [lyapunov_sub, h, h1, sub_self]
  · refine posDef_of_lyapunov (A := A) (h5 hK.posSemidef) fun v hv ↦ ?_
    rw [h1, Matrix.neg_mulVec, dotProduct_neg]
    exact neg_ne_zero.2 (hK.dotProduct_mulVec_pos hv).ne'

end RWSD
