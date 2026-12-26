module

public import RWSD.Linear.Arrays
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The array for the critical part and the mixed covariances

Suppose that `‖L_n k^(-A')‖ ≤ C / √(k log n)` for `1 ≤ k ≤ n` and `n ≥ 3`. This is the estimate (4.42) of the
manuscript with `L_n = D_n⁻¹`. We show that the array `B n k = L_n k^(-A') R`, `k ≤ n`, satisfies the
hypotheses of Lemma 4.2, and that the mixed covariances of this array and of the stable array tend to zero.
As in the manuscript, the sum is split at `k = δ n`, and the Cauchy–Schwarz inequality is applied to both
parts (equations (4.49) and (4.50)). -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {d : ℕ} {Sig : Matrix (Fin d) (Fin d) ℝ} {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]

/-- The array `L_n k^(-A') R` for `k ≤ n` and `n ≥ 3`. -/
@[expose] noncomputable def centerArray (A' : Matrix ι ι ℝ) (L : ℕ → Matrix κ ι ℝ)
    (R : Matrix ι (Fin d) ℝ) (n k : ℕ) : Matrix κ (Fin d) ℝ :=
  if 3 ≤ n ∧ k ≤ n then L n * natPow k (-A') * R else 0

/-- The estimate (4.42) of the manuscript for the normalising matrices `L_n`. -/
@[expose] def HasCriticalBound (A' : Matrix ι ι ℝ) (L : ℕ → Matrix κ ι ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n →
    ‖L n * natPow k (-A')‖ ≤ C / Real.sqrt (k * Real.log n)

theorem one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

variable {A' : Matrix ι ι ℝ} {L : ℕ → Matrix κ ι ℝ}

omit [DecidableEq κ] in
/-- `‖B n k‖² ≤ C / (k log n)` for the critical array. -/
theorem HasCriticalBound.exists_norm_sq_le (hL : HasCriticalBound A' L) (R : Matrix ι (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
      ‖centerArray A' L R n k‖ ^ 2 ≤ C / Real.log n * (k : ℝ)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hL
  refine ⟨(C * ‖R‖) ^ 2, by positivity, fun n k hn hk ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log n := one_pos.trans (one_lt_log hn)
  by_cases hkn : k ≤ n
  · have h1 : ‖centerArray A' L R n k‖ ≤ C / Real.sqrt (k * Real.log n) * ‖R‖ := by
      rw [centerArray, if_pos ⟨hn, hkn⟩]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      gcongr
      exact hC n k hn hk hkn
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow]
    field_simp
  · rw [centerArray, if_neg (fun h ↦ hkn h.2), norm_zero, zero_pow two_ne_zero]
    positivity

omit [Fintype κ] [DecidableEq κ] in
theorem centerArray_eq_zero_of_lt (R : Matrix ι (Fin d) ℝ) {n k : ℕ} (hk : n < k) :
    centerArray A' L R n k = 0 :=
  if_neg fun h ↦ absurd h.2 (not_le.2 hk)

omit [Fintype κ] [DecidableEq κ] in
theorem centerArray_eq_zero_of_lt_three (R : Matrix ι (Fin d) ℝ) {n : ℕ} (hn : n < 3) (k : ℕ) :
    centerArray A' L R n k = 0 :=
  if_neg fun h ↦ absurd h.1 (not_le.2 hn)

omit [DecidableEq κ] in
/-- Equation (4.43): the squares of the norms of the critical array are bounded. -/
theorem HasCriticalBound.exists_sum_norm_sq_le (hL : HasCriticalBound A' L)
    (R : Matrix ι (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖centerArray A' L R n k‖ ^ 2 ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_norm_sq_le R
  refine ⟨2 * C, by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n 3 with hn | hn
  · rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [centerArray_eq_zero_of_lt_three R hn, norm_zero, zero_pow two_ne_zero]]
    positivity
  have hlog := one_lt_log hn
  have h1 : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log n := by
    have h2 := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h2
    push_cast at h2
    exact h2
  calc ∑ k ∈ Finset.Icc 1 n, ‖centerArray A' L R n k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 n, C / Real.log n * ((k : ℝ))⁻¹ :=
        Finset.sum_le_sum fun k hk ↦ hC n k hn (Finset.mem_Icc.1 hk).1
    _ = C / Real.log n * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ C / Real.log n * (2 * Real.log n) := by
        gcongr
        linarith
    _ = 2 * C := by
        field_simp

omit [DecidableEq κ] in
/-- The critical array satisfies the hypotheses of Lemma 4.2. -/
theorem isWeightArray_centerArray (hL : HasCriticalBound A' L) (R : Matrix ι (Fin d) ℝ)
    {S : Matrix κ κ ℝ} (hS : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      (L n * natPow k (-A')) * (R * Sig * R.transpose) * (L n * natPow k (-A')).transpose) atTop
        (𝓝 S)) : IsWeightArray Sig (centerArray A' L R) S := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_norm_sq_le R
  obtain ⟨C', hC'0, hC'⟩ := hL.exists_sum_norm_sq_le R
  have hzero : ∀ n k, n < k → centerArray A' L R n k = 0 := fun n k hk ↦
    centerArray_eq_zero_of_lt R hk
  refine ⟨⟨fun n ↦ Real.sqrt (C / Real.log n), ?_, fun n k ↦ ?_⟩, fun n ↦ ?_, ⟨C', fun n ↦ ?_⟩, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ C / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := h1.sqrt
    rwa [Real.sqrt_zero] at h2
  · rcases lt_or_ge n 3 with hn | hn
    · rw [centerArray_eq_zero_of_lt_three R hn, norm_zero]
      positivity
    · refine Real.le_sqrt_of_sq_le ((hC n (k + 1) hn (by omega)).trans ?_)
      have hlog : 0 < Real.log n := one_pos.trans (one_lt_log hn)
      have h1 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      calc C / Real.log n * ((k + 1 : ℕ) : ℝ)⁻¹ ≤ C / Real.log n * 1 := by gcongr
        _ = _ := mul_one _
  · exact summable_succ_of_eq_zero (f := fun k ↦ ‖centerArray A' L R n k‖ ^ 2) (n := n)
      fun k hk ↦ by simp [hzero n k hk]
  · rw [tsum_succ_eq_sum_Icc (f := fun k ↦ ‖centerArray A' L R n k‖ ^ 2) (n := n)
      fun k hk ↦ by simp [hzero n k hk]]
    exact hC' n
  · refine hS.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [tsum_succ_eq_sum_Icc
      (f := fun k ↦ centerArray A' L R n k * Sig * (centerArray A' L R n k).transpose) (n := n)
      fun k hk ↦ by simp [hzero n k hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [centerArray, if_pos ⟨hn, (Finset.mem_Icc.1 hk).2⟩]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### The mixed covariances -/

omit [DecidableEq κ] in
/-- The second estimate in (4.49): for `1 ≤ m ≤ n` and `n ≥ 3`,
`∑_{m < k ≤ n} ‖B n k‖² ≤ C (log n - log m) / log n`. -/
theorem HasCriticalBound.exists_sum_Ioc_norm_sq_le (hL : HasCriticalBound A' L)
    (R : Matrix ι (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, 3 ≤ n → 1 ≤ m → m ≤ n →
      ∑ k ∈ Finset.Ioc m n, ‖centerArray A' L R n k‖ ^ 2 ≤
        C / Real.log n * (Real.log n - Real.log m) := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_norm_sq_le R
  refine ⟨C, hC0, fun n m hn hm hmn ↦ ?_⟩
  have hlog : 0 < Real.log n := one_pos.trans (one_lt_log hn)
  calc ∑ k ∈ Finset.Ioc m n, ‖centerArray A' L R n k‖ ^ 2
      ≤ ∑ k ∈ Finset.Ioc m n, C / Real.log n * ((k : ℝ))⁻¹ :=
        Finset.sum_le_sum fun k hk ↦ hC n k hn (by
          have := (Finset.mem_Ioc.1 hk).1
          omega)
    _ = C / Real.log n * ∑ k ∈ Finset.Ioc m n, ((k : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact sum_Ioc_inv_le_log_sub hm hmn

omit [DecidableEq ι] in
/-- `‖∑_{k ∈ s} M_k Sig N_kᵀ‖ ≤ ‖Sig‖ (∑ ‖M_k‖²)^(1/2) (∑ ‖N_k‖²)^(1/2)`. -/
theorem norm_sum_mul_mul_transpose_le (s : Finset ℕ) (M : ℕ → Matrix ι (Fin d) ℝ)
    (N : ℕ → Matrix κ (Fin d) ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ k ∈ s, M k * Sig * (N k).transpose‖ ≤
      ‖Sig‖ * (Real.sqrt (∑ k ∈ s, ‖M k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖N k‖ ^ 2)) := by
  calc ‖∑ k ∈ s, M k * Sig * (N k).transpose‖
      ≤ ∑ k ∈ s, ‖M k * Sig * (N k).transpose‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, ‖Sig‖ * (‖M k‖ * ‖N k‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h1 : ‖(N k).transpose‖ = ‖N k‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
        calc ‖M k * Sig * (N k).transpose‖ ≤ ‖M k * Sig‖ * ‖(N k).transpose‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ ‖M k‖ * ‖Sig‖ * ‖N k‖ := by
              rw [h1]
              gcongr
              exact Matrix.l2_opNorm_mul _ _
          _ = _ := by ring
    _ = ‖Sig‖ * ∑ k ∈ s, ‖M k‖ * ‖N k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Equation (4.50): the mixed covariances of the stable and of the critical array tend to zero. -/
theorem tendsto_mixed_stable_center {A₁ : Matrix ι' ι' ℝ} (R₁ : Matrix ι' (Fin d) ℝ)
    (h₁ : ∀ z ∈ eigenvalues A₁, 0 < z.re) (h₁' : ∀ z ∈ eigenvalues A₁, z.re < 1 / 2)
    (hL : HasCriticalBound A' L) (R : Matrix ι (Fin d) ℝ) :
    Tendsto (fun n ↦ ∑' k, stableArray A₁ R₁ n (k + 1) * Sig *
      (centerArray A' L R n (k + 1)).transpose) atTop (𝓝 0) := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_lt_of_re_lt (by norm_num : (0 : ℝ) < 1 / 2) h₁'
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_sum_norm_stableArray_sq_le R₁ h₁ ha0 ha1 ha
  obtain ⟨C₂, hC₂0, hC₂⟩ := hL.exists_sum_norm_sq_le R
  obtain ⟨C₃, hC₃0, hC₃⟩ := hL.exists_sum_Ioc_norm_sq_le R
  have h1a : 0 < 1 - 2 * a := by linarith
  -- the estimate with the splitting at `δ n`
  have hsplit : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
      ‖∑' k, stableArray A₁ R₁ n (k + 1) * Sig * (centerArray A' L R n (k + 1)).transpose‖ ≤
        ‖Sig‖ * (Real.sqrt (C₁ * δ ^ (1 - 2 * a)) * Real.sqrt C₂) +
          ‖Sig‖ * (Real.sqrt C₁ * Real.sqrt (C₃ / Real.log n * Real.log (2 / δ))) := by
    intro δ hδ0 hδ1
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ⌈2 / δ⌉₊] with n hn hnδ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log n := one_pos.trans (one_lt_log hn)
    have h2 : 2 ≤ δ * n := by
      have h3 : 2 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnδ)
      rw [div_le_iff₀ hδ0] at h3
      linarith
    set m := ⌊δ * n⌋₊ with hm
    have hm1 : (m : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have hm2 : δ * n / 2 ≤ m := by
      have h3 := Nat.lt_floor_add_one (δ * n)
      rw [← hm] at h3
      linarith
    have hm3 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm3
    have hmn : m ≤ n := by
      have h3 : (m : ℝ) ≤ n := hm1.trans (by nlinarith)
      exact_mod_cast h3
    have hsum : ∑' k, stableArray A₁ R₁ n (k + 1) * Sig * (centerArray A' L R n (k + 1)).transpose =
        ∑ k ∈ Finset.Icc 1 m, stableArray A₁ R₁ n k * Sig * (centerArray A' L R n k).transpose +
          ∑ k ∈ Finset.Ioc m n, stableArray A₁ R₁ n k * Sig *
            (centerArray A' L R n k).transpose := by
      rw [tsum_succ_eq_sum_Icc (n := n)
        (f := fun k ↦ stableArray A₁ R₁ n k * Sig * (centerArray A' L R n k).transpose)
        fun k hk ↦ by simp [centerArray_eq_zero_of_lt R hk]]
      exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmn).symm
    have hsub1 : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
    have hsub2 : Finset.Ioc m n ⊆ Finset.Icc 1 n := fun k hk ↦ by
      have := Finset.mem_Ioc.1 hk
      exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_mul_mul_transpose_le _ _ _ _).trans ?_
      gcongr
      · refine (hC₁ n m hmn).trans ?_
        have h3 : (m : ℝ) / n ≤ δ := by rwa [div_le_iff₀ hn0]
        gcongr
      · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans (hC₂ n)
    · refine (norm_sum_mul_mul_transpose_le _ _ _ _).trans ?_
      gcongr
      · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity).trans
          ((hC₁ n n le_rfl).trans (le_of_eq ?_))
        rw [div_self hn0.ne', Real.one_rpow, mul_one]
      · refine (hC₃ n m hn hm3 hmn).trans ?_
        gcongr
        rw [← Real.log_div hn0.ne' hm0.ne']
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ hm0 hδ0]
        linarith
  -- first `n → ∞`, then `δ → 0`
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
  have hδ : Tendsto (fun δ : ℝ ↦ ‖Sig‖ * (Real.sqrt (C₁ * δ ^ (1 - 2 * a)) * Real.sqrt C₂))
      (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun δ : ℝ ↦ δ ^ (1 - 2 * a)) (𝓝[>] 0) (𝓝 0) := by
      have h3 := (Real.continuous_rpow_const (q := 1 - 2 * a) h1a.le).tendsto 0
      rw [Real.zero_rpow h1a.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 := (((h2.const_mul C₁).sqrt.mul_const (Real.sqrt C₂)).const_mul ‖Sig‖)
    simpa using h3
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  obtain ⟨δ, hδε, hδ1, hδ0⟩ := ((hδ.eventually (gt_mem_nhds (half_pos hε))).and
    (h1.and self_mem_nhdsWithin)).exists
  have hn : Tendsto (fun n : ℕ ↦ ‖Sig‖ * (Real.sqrt C₁ *
      Real.sqrt (C₃ / Real.log n * Real.log (2 / δ)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ C₃ / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 := (((h2.mul_const (Real.log (2 / δ))).sqrt.const_mul (Real.sqrt C₁)).const_mul ‖Sig‖)
    simpa using h3
  filter_upwards [hsplit δ hδ0 hδ1, hn.eventually (gt_mem_nhds (half_pos hε))] with n h3 h4
  linarith

/-- The terms of the mixed covariances with the unstable array are zero. -/
theorem stableArray_mul_unstableArray {A₁ : Matrix ι' ι' ℝ} (R₁ : Matrix ι' (Fin d) ℝ)
    (A₂ : Matrix ι ι ℝ) (R₂ : Matrix ι (Fin d) ℝ) (n k : ℕ) :
    stableArray A₁ R₁ n k * Sig * (unstableArray A₂ R₂ n k).transpose = 0 := by
  rcases le_or_gt k n with hk | hk
  · rw [unstableArray, if_neg (not_lt.2 hk), Matrix.transpose_zero, Matrix.mul_zero]
  · rw [stableArray, if_neg (not_le.2 hk), Matrix.zero_mul, Matrix.zero_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem centerArray_mul_unstableArray (R : Matrix ι (Fin d) ℝ) (A₂ : Matrix ι' ι' ℝ)
    (R₂ : Matrix ι' (Fin d) ℝ) (n k : ℕ) :
    centerArray A' L R n k * Sig * (unstableArray A₂ R₂ n k).transpose = 0 := by
  rcases le_or_gt k n with hk | hk
  · rw [unstableArray, if_neg (not_lt.2 hk), Matrix.transpose_zero, Matrix.mul_zero]
  · rw [centerArray_eq_zero_of_lt R hk, Matrix.zero_mul, Matrix.zero_mul]

end RWSD
