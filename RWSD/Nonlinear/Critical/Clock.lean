module

public import RWSD.Nonlinear.Critical.Scheme
public import Mathlib.Analysis.PSeries
public import Mathlib.Order.Lattice.Nat

/-! # The logarithmic clock

The diffusion approximation uses the time scale `t_n = 1 + 1/2 + ⋯ + 1/n`, which is called
`clock n`. This file contains its elementary properties and the index
`m(n, t) = max {k ≥ n : t_k - t_n ≤ t}`, called `lastIndex n t`. -/

public section

open Filter
open scoped Topology

namespace RWSD

/-! ### The times `t_n` -/

@[simp]
theorem clock_zero : clock 0 = 0 := by
  simp [clock]

theorem clock_succ (n : ℕ) : clock (n + 1) = clock n + ((n : ℝ) + 1)⁻¹ := by
  rw [clock, Finset.sum_Icc_succ_top (by omega), clock, Nat.cast_add, Nat.cast_one]

theorem clock_mono : Monotone clock :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [clock_succ]
    exact le_add_of_nonneg_right (by positivity)

theorem clock_strictMono : StrictMono clock :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [clock_succ]
    exact lt_add_of_pos_right _ (by positivity)

theorem tendsto_clock : Tendsto clock atTop atTop := by
  have h : clock = fun n ↦ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [clock_succ, ih, Finset.sum_range_succ, one_div]
  rw [h]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- `t_m - t_n = ∑ 1 / (j + 1)`, where the sum is over `n ≤ j < m`. -/
theorem clock_sub_clock {n m : ℕ} (h : n ≤ m) :
    clock m - clock n = ∑ j ∈ Finset.Ico n m, ((j : ℝ) + 1)⁻¹ := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih, clock_succ]; ring

/-! ### The index `m(n, t)` -/

/-- The index `m(n, t) = max {k ≥ n : t_k - t_n ≤ t}`. -/
@[expose] noncomputable def lastIndex (n : ℕ) (t : ℝ) : ℕ :=
  sSup {k | n ≤ k ∧ clock k - clock n ≤ t}

private theorem bddAbove_lastIndex (n : ℕ) (t : ℝ) :
    BddAbove {k | n ≤ k ∧ clock k - clock n ≤ t} := by
  obtain ⟨N, hN⟩ := (tendsto_clock.eventually (eventually_gt_atTop (t + clock n))).exists
  refine ⟨N, fun k hk ↦ le_of_not_gt fun h ↦ ?_⟩
  have h1 := clock_mono h.le
  have h2 := hk.2
  linarith

private theorem lastIndex_mem (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lastIndex n t ∈ {k | n ≤ k ∧ clock k - clock n ≤ t} :=
  Nat.sSup_mem ⟨n, le_rfl, by simpa using ht⟩ (bddAbove_lastIndex n t)

theorem le_lastIndex (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : n ≤ lastIndex n t :=
  (lastIndex_mem n ht).1

theorem clock_lastIndex_sub_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clock (lastIndex n t) - clock n ≤ t :=
  (lastIndex_mem n ht).2

/-- For `k ≥ n` we have `k ≤ m(n, t)` if and only if `t_k - t_n ≤ t`. -/
theorem le_lastIndex_iff {n k : ℕ} (hk : n ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    k ≤ lastIndex n t ↔ clock k - clock n ≤ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_csSup (bddAbove_lastIndex n t) ⟨hk, h⟩⟩
  linarith [clock_mono h, clock_lastIndex_sub_le n ht]

theorem lt_clock_lastIndex_succ_sub (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t < clock (lastIndex n t + 1) - clock n := by
  by_contra h
  have h1 := (le_lastIndex_iff ((le_lastIndex n ht).trans (Nat.le_succ _)) ht).2 (not_lt.1 h)
  omega

theorem lastIndex_mono (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lastIndex n s ≤ lastIndex n t :=
  (le_lastIndex_iff (le_lastIndex n hs) (hs.trans hst)).2 ((clock_lastIndex_sub_le n hs).trans hst)

/-- If `t_k - t_n ≤ t < t_{k+1} - t_n`, then `m(n, t) = k`. -/
theorem lastIndex_eq {n k : ℕ} (hk : n ≤ k) {t : ℝ} (h1 : clock k - clock n ≤ t)
    (h2 : t < clock (k + 1) - clock n) : lastIndex n t = k := by
  have ht : 0 ≤ t := le_trans (sub_nonneg.2 (clock_mono hk)) h1
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ((le_lastIndex_iff hk ht).2 h1)
  have h3 := (le_lastIndex_iff (hk.trans (Nat.le_succ k)) ht).1 h
  linarith

/-- The sum of `1 / (j + 1)` over `n ≤ j < m(n, t)` is at most `t`. -/
theorem sum_Ico_lastIndex_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ Finset.Ico n (lastIndex n t), ((j : ℝ) + 1)⁻¹ ≤ t := by
  rw [← clock_sub_clock (le_lastIndex n ht)]
  exact clock_lastIndex_sub_le n ht

/-! ### Remainders of convergent series -/

/-- Finite sums that start at `n` are bounded by the remainder of the series. -/
theorem sum_Ico_le_tsum_add {c : ℕ → ℝ} (hc : Summable c) (h0 : ∀ j, 0 ≤ c j) (n m : ℕ) :
    ∑ j ∈ Finset.Ico n m, c j ≤ ∑' k, c (k + n) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm n]
  exact ((summable_nat_add_iff n).2 hc).sum_le_tsum _ fun _ _ ↦ h0 _

/-- `∑ 1 / (j (j + 1)) ≤ 1 / n`, where the sum is over `n ≤ j < m`. -/
theorem sum_Ico_inv_mul_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.Ico n m, ((j : ℝ) * (j + 1))⁻¹ ≤ (n : ℝ)⁻¹ := by
  rcases le_total m n with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    positivity
  · have h1 : ∑ j ∈ Finset.Ico n m, ((j : ℝ) * (j + 1))⁻¹ = (n : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
      induction m, h using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h2 : (m : ℝ) ≠ 0 := by
          have : 0 < m := by omega
          positivity
        rw [Finset.sum_Ico_succ_top hm, ih]
        push_cast
        field_simp
        ring
    rw [h1]
    have h2 : 0 ≤ (m : ℝ)⁻¹ := by positivity
    linarith

theorem summable_add_one_rpow {q : ℝ} (hq : 1 < q) :
    Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-q) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -q < -1 by linarith))
  simpa using h

end RWSD
