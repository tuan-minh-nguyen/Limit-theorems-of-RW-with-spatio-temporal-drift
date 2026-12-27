module

public import RWSD.Linear.CovarianceIntegral
public import RWSD.Linear.Sums
public import RWSD.Linear.WeightArray

/-! # The arrays for the three parts of the walk

Let `R` be a matrix with `R A = A' R`, for instance `R = I`, or a projection onto an invariant
subspace in the coordinates of the subspace. We consider the arrays (79) of the manuscript:

* `stableArray`: `B n k = n^(-1/2) Φ'(n) Φ'(k)⁻¹ R` for `k ≤ n`, if all eigenvalues of `A'` have
  real parts in `(0, 1/2)`;
* `unstableArray`: `B n k = -n^(-1/2) Φ'(n) Φ'(k)⁻¹ R` for `k > n`, if all eigenvalues of `A'` have
  real parts greater than `1/2`;
* `centerArray`: `B n k = L_n k^(-A') R` for `k ≤ n`, if all eigenvalues of `A'` have the real part
  `1/2`, where `L_n = D_n⁻¹` in the application.

Here `Φ'` is the product for the matrix `A'`. We verify the hypotheses of Lemma 3.2 for the stable
and for the unstable array; the convergence of the covariances, equations (69) and (76) of the
manuscript, is a hypothesis here and is proved in `RWSD.Linear.SubcriticalCovariance` and
`RWSD.Linear.SupercriticalCovariance`. The critical array and the mixed covariances are treated in
`RWSD.Linear.CenterArray`. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {d : ℕ} {Sig : Matrix (Fin d) (Fin d) ℝ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ### General facts about finite and infinite sums -/

/-- If `f k = 0` for `k > n`, the series `∑_{k ≥ 1} f k` is a finite sum. -/
theorem tsum_succ_eq_sum_Icc {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f : ℕ → E}
    {n : ℕ} (hf : ∀ k, n < k → f k = 0) : ∑' k, f (k + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ hf _ (by
    rw [Finset.mem_range, not_lt] at hk
    omega), sum_Icc_one_eq_sum_range]

theorem summable_succ_of_eq_zero {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f : ℕ → E}
    {n : ℕ} (hf : ∀ k, n < k → f k = 0) : Summable fun k ↦ f (k + 1) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ hf _ (by
    rw [Finset.mem_range, not_lt] at hk
    omega)

/-- If `f k = 0` for `k ≤ n`, then `∑_{k ≥ 1} f k = ∑_{k > n} f k`. -/
theorem tsum_succ_eq_tsum_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → E}
    {n : ℕ} (hf : ∀ k, k ≤ n → f k = 0) (hs : Summable fun k ↦ f (k + 1)) :
    ∑' k, f (k + 1) = ∑' k, f (n + k + 1) := by
  have h1 := hs.sum_add_tsum_nat_add n
  rw [Finset.sum_eq_zero fun k hk ↦ hf _ (Finset.mem_range.1 hk), zero_add] at h1
  rw [← h1]
  exact tsum_congr fun k ↦ by rw [add_comm k n]

/-! ### The stable part -/

/-- The array `n^(-1/2) Φ'(n) Φ'(k)⁻¹ R` for `k ≤ n`. -/
@[expose] noncomputable def stableArray (A' : Matrix ι ι ℝ) (R : Matrix ι (Fin d) ℝ) (n k : ℕ) :
    Matrix ι (Fin d) ℝ :=
  if k ≤ n then (Real.sqrt n)⁻¹ • (Phi A' n * (Phi A' k)⁻¹ * R) else 0

/-- `‖B n k‖² ≤ C (n/k)^(2a) / n` for the stable array. -/
theorem exists_norm_stableArray_sq_le {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {a : ℝ} (ha : ∀ z ∈ eigenvalues A', z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      ‖stableArray A' R n k‖ ^ 2 ≤ C * ((n : ℝ) ^ (2 * a - 1) * (k : ℝ) ^ (-(2 * a))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le hA' ha
  refine ⟨(C * ‖R‖) ^ 2, by positivity, fun n k hk hkn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ‖stableArray A' R n k‖ ≤ (Real.sqrt n)⁻¹ * (C * ((n : ℝ) / k) ^ a * ‖R‖) := by
    rw [stableArray, if_pos hkn, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    gcongr
    exact hC k n hk hkn
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  have h2 : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ) ^ (-1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hn0.le, Real.rpow_neg_one]
  have h3 : (((n : ℝ) / k) ^ a) ^ 2 = (n : ℝ) ^ (2 * a) * (k : ℝ) ^ (-(2 * a)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), Real.div_rpow hn0.le hk0.le,
      Real.rpow_neg hk0.le, mul_comm a 2, div_eq_mul_inv]
  have h4 : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (2 * a) = (n : ℝ) ^ (2 * a - 1) := by
    rw [← Real.rpow_add hn0]
    ring_nf
  calc ((Real.sqrt n)⁻¹ * (C * ((n : ℝ) / k) ^ a * ‖R‖)) ^ 2
      = (C * ‖R‖) ^ 2 * ((Real.sqrt n)⁻¹ ^ 2 * (((n : ℝ) / k) ^ a) ^ 2) := by ring
    _ = (C * ‖R‖) ^ 2 * (((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (2 * a)) * (k : ℝ) ^ (-(2 * a))) := by
        rw [h2, h3]
        ring
    _ = _ := by rw [h4]

/-- The first estimates in (68) and (89): `∑_{k ≤ m} ‖B n k‖² ≤ C (m/n)^(1-2a)` for `m ≤ n`. -/
theorem exists_sum_norm_stableArray_sq_le {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
    (ha : ∀ z ∈ eigenvalues A', z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
      ∑ k ∈ Finset.Icc 1 m, ‖stableArray A' R n k‖ ^ 2 ≤ C * ((m : ℝ) / n) ^ (1 - 2 * a) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_stableArray_sq_le R hA' ha
  have h1a : 0 < 1 - 2 * a := by linarith
  refine ⟨C / (1 - 2 * a), by positivity, fun n m hmn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc ∑ k ∈ Finset.Icc 1 m, ‖stableArray A' R n k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 m, C * ((n : ℝ) ^ (2 * a - 1) * (k : ℝ) ^ (-(2 * a))) :=
        Finset.sum_le_sum fun k hk ↦
          hC n k (Finset.mem_Icc.1 hk).1 ((Finset.mem_Icc.1 hk).2.trans hmn)
    _ = C * (n : ℝ) ^ (2 * a - 1) * ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-(2 * a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * (n : ℝ) ^ (2 * a - 1) * ((m : ℝ) ^ (1 - 2 * a) / (1 - 2 * a)) := by
        gcongr
        exact sum_rpow_neg_le (by linarith) (by linarith) m
    _ = C / (1 - 2 * a) * ((m : ℝ) / n) ^ (1 - 2 * a) := by
        rw [Real.div_rpow hm0 hn0, show 2 * a - 1 = -(1 - 2 * a) by ring, Real.rpow_neg hn0]
        ring

/-- The stable array satisfies the hypotheses of Lemma 3.2. The bound for `sup_k ‖B n k‖` is the
second estimate in (67); the convergence (69) of the covariances is the hypothesis `hΞ`. -/
theorem isWeightArray_stableArray {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) (hA'' : ∀ z ∈ eigenvalues A', z.re < 1 / 2)
    {Ξ : Matrix ι ι ℝ} (hΞ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 n,
      (Phi A' n * (Phi A' k)⁻¹) * (R * Sig * R.transpose) *
        (Phi A' n * (Phi A' k)⁻¹).transpose) atTop (𝓝 Ξ)) :
    IsWeightArray Sig (stableArray A' R) Ξ := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_lt_of_re_lt (by norm_num : (0 : ℝ) < 1 / 2) hA''
  obtain ⟨C, hC0, hC⟩ := exists_norm_stableArray_sq_le R hA' ha
  have hzero : ∀ n k, n < k → stableArray A' R n k = 0 := fun n k hk ↦ if_neg (not_le.2 hk)
  refine ⟨fun n ↦ ?_, ⟨fun n ↦ Real.sqrt (C * (n : ℝ) ^ (2 * a - 1)), ?_, fun n k ↦ ?_⟩, ?_⟩
  · exact summable_succ_of_eq_zero (f := fun k ↦ ‖stableArray A' R n k‖ ^ 2) (n := n)
      fun k hk ↦ by simp [hzero n k hk]
  · have h1 := (tendsto_rpow_neg_atTop (y := 1 - 2 * a) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul C).sqrt
    rw [mul_zero, Real.sqrt_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    congr 3
    ring
  · rcases le_or_gt (k + 1) n with hk | hk
    · refine Real.le_sqrt_of_sq_le ((hC n (k + 1) (by omega) hk).trans ?_)
      have h1 : ((k + 1 : ℕ) : ℝ) ^ (-(2 * a)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos k) (by linarith)
      have h2 : 0 ≤ (n : ℝ) ^ (2 * a - 1) := by positivity
      calc C * ((n : ℝ) ^ (2 * a - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * a)))
          ≤ C * ((n : ℝ) ^ (2 * a - 1) * 1) := by gcongr
        _ = _ := by rw [mul_one]
    · rw [hzero n _ hk, norm_zero]
      positivity
  · refine hΞ.congr fun n ↦ ?_
    rw [tsum_succ_eq_sum_Icc
      (f := fun k ↦ stableArray A' R n k * Sig * (stableArray A' R n k).transpose) (n := n)
      fun k hk ↦ by simp [hzero n k hk], Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [stableArray, if_pos (Finset.mem_Icc.1 hk).2, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hn0]
    congr 1
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### The unstable part -/

/-- The array `-n^(-1/2) Φ'(n) Φ'(k)⁻¹ R` for `k > n`. -/
@[expose] noncomputable def unstableArray (A' : Matrix ι ι ℝ) (R : Matrix ι (Fin d) ℝ) (n k : ℕ) :
    Matrix ι (Fin d) ℝ :=
  if n < k then -((Real.sqrt n)⁻¹ • (Phi A' n * (Phi A' k)⁻¹ * R)) else 0

/-- `‖B n k‖² ≤ C n^(2b-1) k^(-2b)` for the unstable array. -/
theorem exists_norm_unstableArray_sq_le {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ z ∈ eigenvalues A', b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → n < k →
      ‖unstableArray A' R n k‖ ^ 2 ≤ C * ((n : ℝ) ^ (2 * b - 1) * (k : ℝ) ^ (-(2 * b))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge (fun z hz ↦ hb0.trans_lt (hb z hz)) hb
  refine ⟨(C * ‖R‖) ^ 2, by positivity, fun n k hn hkn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : ‖unstableArray A' R n k‖ ≤ (Real.sqrt n)⁻¹ * (C * ((k : ℝ) / n) ^ (-b) * ‖R‖) := by
    rw [unstableArray, if_pos hkn, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    gcongr
    exact hC n k hn hkn.le
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  have h2 : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ) ^ (-1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hn0.le, Real.rpow_neg_one]
  have h3 : (((k : ℝ) / n) ^ (-b)) ^ 2 = (n : ℝ) ^ (2 * b) * (k : ℝ) ^ (-(2 * b)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), Real.div_rpow hk0.le hn0.le,
      show -b * 2 = -(2 * b) by ring, Real.rpow_neg hn0.le (2 * b), div_inv_eq_mul, mul_comm]
  have h4 : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (2 * b) = (n : ℝ) ^ (2 * b - 1) := by
    rw [← Real.rpow_add hn0]
    ring_nf
  calc ((Real.sqrt n)⁻¹ * (C * ((k : ℝ) / n) ^ (-b) * ‖R‖)) ^ 2
      = (C * ‖R‖) ^ 2 * ((Real.sqrt n)⁻¹ ^ 2 * (((k : ℝ) / n) ^ (-b)) ^ 2) := by ring
    _ = (C * ‖R‖) ^ 2 * (((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (2 * b)) * (k : ℝ) ^ (-(2 * b))) := by
        rw [h2, h3]
        ring
    _ = _ := by rw [h4]

/-- The second estimate in (74): the series `∑_{k > n} ‖B n k‖²` converge, and their sums are
bounded. -/
theorem exists_tsum_norm_unstableArray_sq_le {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 1 / 2 < z.re) :
    (∀ n, Summable fun k ↦ ‖unstableArray A' R n (k + 1)‖ ^ 2) ∧
      ∃ C : ℝ, ∀ n, ∑' k, ‖unstableArray A' R n (k + 1)‖ ^ 2 ≤ C := by
  obtain ⟨b, hb1, hb⟩ := exists_gt_of_lt_re hA'
  obtain ⟨C, hC0, hC⟩ := exists_norm_unstableArray_sq_le R (by linarith : 0 ≤ b) hb
  have hzero : ∀ n k, k ≤ n → unstableArray A' R n k = 0 := fun n k hk ↦ if_neg (not_lt.2 hk)
  have hzero0 : ∀ k, unstableArray A' R 0 k = 0 := fun k ↦ by
    simp [unstableArray]
  have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(2 * b)) := Real.summable_nat_rpow.2 (by linarith)
  have hsum : ∀ n, Summable fun k ↦ ‖unstableArray A' R n (k + 1)‖ ^ 2 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hzero0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact summable_zero
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).2 hs).mul_left (C * (n : ℝ) ^ (2 * b - 1)))
    rcases lt_or_ge n (k + 1) with hk | hk
    · refine (hC n (k + 1) hn hk).trans (le_of_eq (by ring))
    · rw [hzero n _ hk, norm_zero, zero_pow two_ne_zero]
      positivity
  refine ⟨hsum, C / (2 * b - 1), fun n ↦ ?_⟩
  have hb1' : 0 < 2 * b - 1 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [hzero0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tsum_succ_eq_tsum_tail (f := fun k ↦ ‖unstableArray A' R n k‖ ^ 2) (n := n)
    (fun k hk ↦ by simp [hzero n k hk]) (hsum n)]
  have hs' : Summable fun k : ℕ ↦ ((n + k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := by
    refine ((summable_nat_add_iff (n + 1)).2 hs).congr fun k ↦ ?_
    rw [show k + (n + 1) = n + k + 1 by ring]
  calc ∑' k, ‖unstableArray A' R n (n + k + 1)‖ ^ 2
      ≤ ∑' k : ℕ, C * (n : ℝ) ^ (2 * b - 1) * ((n + k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ (hs'.mul_left _)
        · exact (hC n (n + k + 1) hn (by omega)).trans (le_of_eq (by ring))
        · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
            (hs'.mul_left (C * (n : ℝ) ^ (2 * b - 1)))
          exact (hC n (n + k + 1) hn (by omega)).trans (le_of_eq (by ring))
    _ = C * (n : ℝ) ^ (2 * b - 1) * ∑' k : ℕ, ((n + k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := tsum_mul_left
    _ ≤ C * (n : ℝ) ^ (2 * b - 1) * ((n : ℝ) ^ (1 - 2 * b) / (2 * b - 1)) := by
        gcongr
        exact tsum_rpow_neg_le (by linarith) hn
    _ = C / (2 * b - 1) * ((n : ℝ) ^ (2 * b - 1) * (n : ℝ) ^ (1 - 2 * b)) := by ring
    _ = C / (2 * b - 1) := by
        rw [← Real.rpow_add hn0, show 2 * b - 1 + (1 - 2 * b) = 0 by ring, Real.rpow_zero,
          mul_one]

/-- The unstable array satisfies the hypotheses of Lemma 3.2. The estimates are those in (74); the
convergence (76) of the covariances is the hypothesis `hΞ`. -/
theorem isWeightArray_unstableArray {A' : Matrix ι ι ℝ} (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 1 / 2 < z.re) {Ξ : Matrix ι ι ℝ}
    (hΞ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑' k : ℕ,
      (Phi A' n * (Phi A' (n + k + 1))⁻¹) * (R * Sig * R.transpose) *
        (Phi A' n * (Phi A' (n + k + 1))⁻¹).transpose) atTop (𝓝 Ξ)) :
    IsWeightArray Sig (unstableArray A' R) Ξ := by
  obtain ⟨b, hb1, hb⟩ := exists_gt_of_lt_re hA'
  obtain ⟨C, hC0, hC⟩ := exists_norm_unstableArray_sq_le R (by linarith : 0 ≤ b) hb
  have hzero : ∀ n k, k ≤ n → unstableArray A' R n k = 0 := fun n k hk ↦ if_neg (not_lt.2 hk)
  have hzero0 : ∀ k, unstableArray A' R 0 k = 0 := fun k ↦ by
    simp [unstableArray]
  have hsum := (exists_tsum_norm_unstableArray_sq_le R hA').1
  refine ⟨hsum, ⟨fun n ↦ Real.sqrt (C * (n : ℝ) ^ (-1 : ℝ)), ?_, fun n k ↦ ?_⟩, ?_⟩
  · have h1 := (tendsto_rpow_neg_atTop (y := 1) one_pos).comp tendsto_natCast_atTop_atTop
    have h2 := (h1.const_mul C).sqrt
    rwa [mul_zero, Real.sqrt_zero] at h2
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hzero0, norm_zero]
      positivity
    rcases lt_or_ge n (k + 1) with hk | hk
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine Real.le_sqrt_of_sq_le ((hC n (k + 1) hn hk).trans ?_)
      have h1 : ((k + 1 : ℕ) : ℝ) ^ (-(2 * b)) ≤ (n : ℝ) ^ (-(2 * b)) :=
        Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast hk.le) (by linarith)
      calc C * ((n : ℝ) ^ (2 * b - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * b)))
          ≤ C * ((n : ℝ) ^ (2 * b - 1) * (n : ℝ) ^ (-(2 * b))) := by gcongr
        _ = C * (n : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hn0]
            ring_nf
    · rw [hzero n _ hk, norm_zero]
      positivity
  · refine hΞ.congr fun n ↦ ?_
    have hterm : ∀ k, unstableArray A' R n (n + k + 1) * Sig *
        (unstableArray A' R n (n + k + 1)).transpose =
        (n : ℝ)⁻¹ • ((Phi A' n * (Phi A' (n + k + 1))⁻¹) * (R * Sig * R.transpose) *
          (Phi A' n * (Phi A' (n + k + 1))⁻¹).transpose) := fun k ↦ by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [unstableArray, if_pos (by omega), Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hn0]
      congr 1
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hsc := summable_mul_mul_transpose (hsum n) Sig
    rw [tsum_succ_eq_tsum_tail (n := n)
      (f := fun k ↦ unstableArray A' R n k * Sig * (unstableArray A' R n k).transpose)
      (fun k hk ↦ by simp [hzero n k hk]) hsc]
    simp only [hterm]
    rw [tsum_const_smul'']

end RWSD
