module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Elementary estimates for sums of powers

These estimates are used for the coefficients in Section 3 of the manuscript, and the first one also
for equation (8) in the proof of Theorem 1.1(a):

* `∑_{k ≤ n} k^(-s) ≤ n^(1-s) / (1-s)` for `0 ≤ s < 1`;
* `∑_{k > n} k^(-s) ≤ n^(1-s) / (s-1)` for `s > 1`;
* `∑_{m < k ≤ n} 1/k ≤ log n - log m`. -/

public section

open Filter
open scoped Topology

namespace RWSD

/-- `(n+1)^(-s) (1-s) ≤ (n+1)^(1-s) - n^(1-s)` for `0 ≤ s ≤ 1`. -/
theorem rpow_neg_mul_le_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) ^ (-s) * (1 - s) ≤ ((n : ℝ) + 1) ^ (1 - s) - (n : ℝ) ^ (1 - s) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : -1 ≤ -((n : ℝ) + 1)⁻¹ :=
    neg_le_neg (inv_le_one_of_one_le₀ (by linarith))
  have h2 := rpow_one_add_le_one_add_mul_self h1 (by linarith : 0 ≤ 1 - s) (by linarith)
  have h3 : (n : ℝ) = ((n : ℝ) + 1) * (1 + -((n : ℝ) + 1)⁻¹) := by
    field_simp
    ring
  have h4 : 0 ≤ 1 + -((n : ℝ) + 1)⁻¹ := by linarith
  have h5 : (n : ℝ) ^ (1 - s) = ((n : ℝ) + 1) ^ (1 - s) * (1 + -((n : ℝ) + 1)⁻¹) ^ (1 - s) := by
    nth_rw 1 [h3]
    exact Real.mul_rpow hx.le h4
  have h6 : ((n : ℝ) + 1) ^ (1 - s) * ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) ^ (-s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    ring_nf
  have h7 : 0 ≤ ((n : ℝ) + 1) ^ (1 - s) := by positivity
  calc ((n : ℝ) + 1) ^ (-s) * (1 - s)
      = ((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s) * (1 + (1 - s) * -((n : ℝ) + 1)⁻¹) := by
        rw [← h6]
        ring
    _ ≤ ((n : ℝ) + 1) ^ (1 - s) - (n : ℝ) ^ (1 - s) := by
        rw [h5]
        gcongr

/-- `∑_{k ≤ n} k^(-s) ≤ n^(1-s) / (1-s)` for `0 ≤ s < 1`. -/
theorem sum_rpow_neg_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  rw [le_div_iff₀ h1s]
  induction n with
  | zero => simp [Real.zero_rpow h1s.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_mul]
    have h2 := rpow_neg_mul_le_sub hs0 hs1.le n
    push_cast
    linarith

/-- `(n+1)^(-s) (s-1) ≤ n^(1-s) - (n+1)^(1-s)` for `s ≥ 1` and `n ≥ 1`. -/
theorem rpow_neg_mul_le_sub' {s : ℝ} (hs1 : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (-s) * (s - 1) ≤ (n : ℝ) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- Bernoulli's inequality for `(1 + 1/n)^(s-1) ≥ …` in the form `x^(1-s) ≥ 1 + (1-s)(x-1)`
  have h1 : 0 < (n : ℝ) / (n + 1) := by positivity
  have h2 : 1 + (s - 1) * (1 - (n : ℝ) / (n + 1)) ≤ ((n : ℝ) / (n + 1)) ^ (1 - s) := by
    have h3 : (1 - s) * Real.log ((n : ℝ) / (n + 1)) + 1 ≤ ((n : ℝ) / (n + 1)) ^ (1 - s) := by
      rw [Real.rpow_def_of_pos h1, mul_comm (1 - s)]
      exact Real.add_one_le_exp _
    have h4 := Real.log_le_sub_one_of_pos h1
    nlinarith
  have h3 : 1 - (n : ℝ) / (n + 1) = ((n : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  have h4 : (n : ℝ) ^ (1 - s) = ((n : ℝ) + 1) ^ (1 - s) * ((n : ℝ) / (n + 1)) ^ (1 - s) := by
    rw [← Real.mul_rpow hx.le h1.le]
    congr 1
    field_simp
  have h6 : ((n : ℝ) + 1) ^ (1 - s) * ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1) ^ (-s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    ring_nf
  have h7 : 0 ≤ ((n : ℝ) + 1) ^ (1 - s) := by positivity
  rw [h3] at h2
  calc ((n : ℝ) + 1) ^ (-s) * (s - 1)
      = ((n : ℝ) + 1) ^ (1 - s) * (1 + (s - 1) * ((n : ℝ) + 1)⁻¹) - ((n : ℝ) + 1) ^ (1 - s) := by
        rw [← h6]
        ring
    _ ≤ (n : ℝ) ^ (1 - s) - ((n : ℝ) + 1) ^ (1 - s) := by
        rw [h4]
        gcongr

/-- `∑_{k > n} k^(-s) ≤ n^(1-s) / (s-1)` for `s > 1` and `n ≥ 1`. -/
theorem tsum_rpow_neg_le {s : ℝ} (hs1 : 1 < s) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, ((n + k + 1 : ℕ) : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (s - 1) := by
  have h1s : 0 < s - 1 := by linarith
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [le_div_iff₀ h1s]
  have h1 : (∑ k ∈ Finset.range m, ((n + k + 1 : ℕ) : ℝ) ^ (-s)) * (s - 1) ≤
      (n : ℝ) ^ (1 - s) - ((n + m : ℕ) : ℝ) ^ (1 - s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 := rpow_neg_mul_le_sub' hs1.le (by omega : 1 ≤ n + m)
      rw [Finset.sum_range_succ, add_mul]
      push_cast at h2 ih ⊢
      rw [← add_assoc] at *
      linarith
  have h2 : 0 ≤ ((n + m : ℕ) : ℝ) ^ (1 - s) := by positivity
  linarith

/-- `∑_{m < k ≤ n} 1/k ≤ log n - log m` for `1 ≤ m ≤ n`. -/
theorem sum_Ioc_inv_le_log_sub {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ioc m n, ((k : ℝ))⁻¹ ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [← Real.log_div hx.ne' hn0.ne']
      have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hx hn0)
      refine le_trans (le_of_eq ?_) h2
      field_simp
      ring
    rw [Finset.sum_Ioc_succ_top hmn]
    push_cast
    linarith

end RWSD
