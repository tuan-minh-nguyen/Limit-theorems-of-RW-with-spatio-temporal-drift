module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Order.Compact

/-! # Paths of the squared norm below the critical line

This file contains the pathwise part of Section 2.3 of the manuscript. We consider a real sequence
`V n` with

`V (n+1) = V n + h (V n) / (n+1) + Q (n+1) - Q n` for `n ≥ 1`,

where `Q n` converges and `V (n+1) - V n → 0`.

* If `h` is bounded away from zero and has a constant sign on `[a, b]`, then `V n` visits every
  smaller interval `[a', b']` only finitely many times (Lemma 2.11).
* If `h > 0` on `(0, ρ)`, `h < 0` on `(ρ, ∞)`, `h ≤ -1` near infinity, and `V n ≥ 0`, then `V n` is
  bounded and all its limit points are `0` or `ρ` (Lemma 2.12), and `V n` converges to `0` or to `ρ`
  (Proposition 2.13). -/

public section

open Filter Set
open scoped Topology

namespace RWSD

/-- The recursion `V (n+1) = V n + h (V n) / (n+1) + Q (n+1) - Q n`, where `Q n` converges and the
increments of `V n` tend to zero. -/
structure PathRecursion (h : ℝ → ℝ) (V Q : ℕ → ℝ) : Prop where
  recursion : ∀ n ≥ 1, V (n + 1) = V n + ((n : ℝ) + 1)⁻¹ * h (V n) + (Q (n + 1) - Q n)
  exists_tendsto : ∃ q, Tendsto Q atTop (𝓝 q)
  tendsto_sub : Tendsto (fun n ↦ V (n + 1) - V n) atTop (𝓝 0)

namespace PathRecursion

variable {h : ℝ → ℝ} {V Q : ℕ → ℝ}

/-- The reflected sequence `-V n` satisfies the recursion with `v ↦ -h(-v)` instead of `h`. -/
theorem neg (hV : PathRecursion h V Q) :
    PathRecursion (fun v ↦ -h (-v)) (fun n ↦ -V n) fun n ↦ -Q n where
  recursion n hn := by
    rw [hV.recursion n hn, neg_neg]
    ring
  exists_tendsto := by
    obtain ⟨q, hq⟩ := hV.exists_tendsto
    exact ⟨-q, hq.neg⟩
  tendsto_sub := by
    have h1 := hV.tendsto_sub.neg
    rw [neg_zero] at h1
    exact h1.congr fun n ↦ by ring

/-- After a random time the increments of `V` and all the differences of `Q` are small. -/
theorem exists_forall_ge (hV : PathRecursion h V Q) {η : ℝ} (hη : 0 < η) :
    ∃ N ≥ 1, (∀ r ≥ N, ∀ s ≥ N, |Q r - Q s| < η) ∧ ∀ k ≥ N, |V (k + 1) - V k| < η := by
  obtain ⟨q, hq⟩ := hV.exists_tendsto
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hq.cauchySeq η hη
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hV.tendsto_sub η hη
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun r hr s hs ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := hN₁ r (by omega) s (by omega)
    rwa [Real.dist_eq] at h1
  · have h1 := hN₂ k (by omega)
    rwa [Real.dist_eq, sub_zero] at h1

/-- The harmonic series diverges. -/
theorem tendsto_sum_inv_atTop (n : ℕ) :
    Tendsto (fun l : ℕ ↦ ∑ i ∈ Finset.range l, (((n + i : ℕ) : ℝ) + 1)⁻¹) atTop atTop := by
  have h1 := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h2 : Tendsto (fun l : ℕ ↦ ∑ i ∈ Finset.range (n + l), 1 / ((i : ℝ) + 1)) atTop atTop :=
    h1.comp (tendsto_atTop_mono (fun l ↦ Nat.le_add_left l n) tendsto_id)
  have h3 := tendsto_atTop_add_const_left atTop (-∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) h2
  refine h3.congr fun l ↦ ?_
  rw [Finset.sum_range_add, neg_add_cancel_left]
  exact Finset.sum_congr rfl fun i _ ↦ one_div _

/-- **Lemma 2.11** if `h > 0` on `[a, b]`. The path leaves `[a, b]` through the upper end point
after a visit of `[a', b']`, and it cannot return to `[a', b']` afterwards. -/
theorem eventually_notMem_Icc_of_pos (hV : PathRecursion h V Q) {a a' b' b c : ℝ} (ha : a < a')
    (hb : b' < b) (hc : 0 < c) (hh : ∀ v ∈ Icc a b, c ≤ h v) : ∀ᶠ n in atTop, V n ∉ Icc a' b' := by
  rcases lt_or_ge b' a' with hab | hab
  · exact Eventually.of_forall fun n hn ↦ by linarith [hn.1, hn.2]
  set δ := min (a' - a) (b - b') with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδa : δ ≤ a' - a := min_le_left _ _
  have hδb : δ ≤ b - b' := min_le_right _ _
  obtain ⟨N, hN1, hQ, hjump⟩ := hV.exists_forall_ge (η := δ / 4) (by positivity)
  -- the exit through the upper end point
  have hexit : ∀ n ≥ N, V n ∈ Icc a' b' → ∃ τ ≥ n, b < V τ := by
    intro n hn hVn
    by_contra hcon
    push Not at hcon
    have hkey : ∀ l, V n + c * ∑ i ∈ Finset.range l, (((n + i : ℕ) : ℝ) + 1)⁻¹ +
        (Q (n + l) - Q n) ≤ V (n + l) := by
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        have h1 := abs_lt.1 (hQ (n + l) (by omega) n hn)
        have h2 : 0 ≤ c * ∑ i ∈ Finset.range l, (((n + i : ℕ) : ℝ) + 1)⁻¹ :=
          mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ by positivity)
        have h3 : V (n + l) ∈ Icc a b :=
          ⟨by linarith [hVn.1, h1.1], hcon (n + l) (Nat.le_add_right n l)⟩
        have h4 : c * (((n + l : ℕ) : ℝ) + 1)⁻¹ ≤ (((n + l : ℕ) : ℝ) + 1)⁻¹ * h (V (n + l)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hh _ h3) (by positivity)
        rw [Finset.sum_range_succ, ← add_assoc n l 1, hV.recursion (n + l) (by omega), mul_add]
        linarith
    have h1 := (tendsto_sum_inv_atTop n).const_mul_atTop hc
    obtain ⟨l, hl⟩ := (h1.eventually_gt_atTop (b - a' + δ / 4)).exists
    have h2 := abs_lt.1 (hQ (n + l) (by omega) n hn)
    linarith [hkey l, hcon (n + l) (Nat.le_add_right n l), hVn.1, h2.1]
  -- there is no return
  have hstay : ∀ τ ≥ N, b < V τ → ∀ k ≥ τ, b - δ / 2 < V k := by
    intro τ hτ hVτ k hk
    have hkey : b < V k ∨ ∃ j ≥ N, j ≤ k ∧ b - δ / 4 < V j ∧ V j + (Q k - Q j) ≤ V k ∧ V k ≤ b := by
      induction k, hk using Nat.le_induction with
      | base => exact Or.inl hVτ
      | succ k hk ih =>
        rcases lt_or_ge b (V (k + 1)) with h1 | h1
        · exact Or.inl h1
        right
        rcases ih with h2 | ⟨j, hj, hjk, h3, h4, h5⟩
        · have h6 := abs_lt.1 (hjump k (by omega))
          exact ⟨k + 1, by omega, le_rfl, by linarith [h6.1], by simp, h1⟩
        · have h6 := abs_lt.1 (hQ k (by omega) j hj)
          have h7 : V k ∈ Icc a b := ⟨by linarith [h6.1], h5⟩
          have h8 : 0 ≤ ((k : ℝ) + 1)⁻¹ * h (V k) :=
            mul_nonneg (by positivity) (hc.le.trans (hh _ h7))
          refine ⟨j, hj, by omega, h3, ?_, h1⟩
          rw [hV.recursion k (by omega)]
          linarith
    rcases hkey with h1 | ⟨j, hj, hjk, h3, h4, -⟩
    · linarith
    · have h6 := abs_lt.1 (hQ k (by omega) j hj)
      linarith [h6.1]
  by_cases hex : ∃ n ≥ N, V n ∈ Icc a' b'
  · obtain ⟨n, hn, hVn⟩ := hex
    obtain ⟨τ, hτ, hVτ⟩ := hexit n hn hVn
    refine eventually_atTop.2 ⟨τ, fun k hk hVk ↦ ?_⟩
    linarith [hstay τ (by omega) hVτ k hk, hVk.2]
  · push Not at hex
    exact eventually_atTop.2 ⟨N, hex⟩

/-- **Lemma 2.11** if `h < 0` on `[a, b]`. -/
theorem eventually_notMem_Icc_of_neg (hV : PathRecursion h V Q) {a a' b' b c : ℝ} (ha : a < a')
    (hb : b' < b) (hc : 0 < c) (hh : ∀ v ∈ Icc a b, h v ≤ -c) :
    ∀ᶠ n in atTop, V n ∉ Icc a' b' := by
  have h1 := hV.neg.eventually_notMem_Icc_of_pos (neg_lt_neg hb) (neg_lt_neg ha) hc
    fun v hv ↦ by
      have h2 := hh (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      linarith
  filter_upwards [h1] with n hn hVn
  exact hn ⟨neg_le_neg hVn.2, neg_le_neg hVn.1⟩

/-- If `V n` does not visit `[a', b']` any more and its increments tend to zero, it stays on one
side of the interval. -/
theorem eventually_lt_or_eventually_gt (hV : PathRecursion h V Q) {a' b' : ℝ} (hab : a' < b')
    (hn : ∀ᶠ n in atTop, V n ∉ Icc a' b') :
    (∀ᶠ n in atTop, V n < a') ∨ ∀ᶠ n in atTop, b' < V n := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hn
  obtain ⟨N₂, -, -, hN₂⟩ := hV.exists_forall_ge (η := b' - a') (by linarith)
  have h1 : ∀ k ≥ max N₁ N₂, V k < a' ∨ b' < V k := fun k hk ↦ by
    have h2 := hN₁ k (by omega)
    rw [mem_Icc, not_and_or, not_le, not_le] at h2
    exact h2
  rcases h1 _ le_rfl with h2 | h2
  · refine Or.inl (eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k hk ih =>
      have h3 := abs_lt.1 (hN₂ k (by omega))
      rcases h1 (k + 1) (by omega) with h4 | h4
      · exact h4
      · linarith [h3.2]
  · refine Or.inr (eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k hk ih =>
      have h3 := abs_lt.1 (hN₂ k (by omega))
      rcases h1 (k + 1) (by omega) with h4 | h4
      · linarith [h3.1]
      · exact h4

/-- If `h ≤ -1` on `[R, ∞)`, a nonnegative path cannot stay in `[R, ∞)` forever. -/
theorem not_eventually_ge (hV : PathRecursion h V Q) (hV0 : ∀ n, 0 ≤ V n) {R : ℝ}
    (hR : ∀ v ≥ R, h v ≤ -1) : ¬∀ᶠ n in atTop, R ≤ V n := by
  intro hcon
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hcon
  obtain ⟨N₂, hN₂1, hQ, -⟩ := hV.exists_forall_ge one_pos
  set n := max N₁ N₂
  have hkey : ∀ l, V (n + l) ≤ V n - ∑ i ∈ Finset.range l, (((n + i : ℕ) : ℝ) + 1)⁻¹ +
      (Q (n + l) - Q n) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have h1 : (((n + l : ℕ) : ℝ) + 1)⁻¹ * h (V (n + l)) ≤ -(((n + l : ℕ) : ℝ) + 1)⁻¹ := by
        have h2 := mul_le_mul_of_nonneg_left (hR _ (hN₁ (n + l) (by omega)))
          (by positivity : 0 ≤ (((n + l : ℕ) : ℝ) + 1)⁻¹)
        linarith
      rw [Finset.sum_range_succ, ← add_assoc n l 1, hV.recursion (n + l) (by omega)]
      linarith
  obtain ⟨l, hl⟩ := ((tendsto_sum_inv_atTop n).eventually_gt_atTop (V n + 1)).exists
  have h2 := abs_lt.1 (hQ (n + l) (by omega) n (by omega))
  linarith [hkey l, hV0 (n + l), h2.2]

/-- **Lemma 2.12**, first part: the path is bounded. -/
theorem exists_eventually_lt (hV : PathRecursion h V Q) (hV0 : ∀ n, 0 ≤ V n) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ v ≥ R, h v ≤ -1) : ∀ᶠ n in atTop, V n < 5 * R / 4 := by
  have h1 := hV.eventually_notMem_Icc_of_neg (a := R) (a' := 5 * R / 4) (b' := 7 * R / 4)
    (b := 2 * R) (by linarith) (by linarith) one_pos fun v hv ↦ hR v hv.1
  rcases hV.eventually_lt_or_eventually_gt (by linarith) h1 with h2 | h2
  · exact h2
  · refine absurd ?_ (hV.not_eventually_ge hV0 hR)
    filter_upwards [h2] with n hn
    linarith

/-- **Lemma 2.12**, second part: every limit point of the path is `0` or `ρ`. -/
theorem eq_zero_or_eq_of_mapClusterPt (hV : PathRecursion h V Q) (hV0 : ∀ n, 0 ≤ V n)
    (hcont : Continuous h) {ρ : ℝ} (hpos : ∀ v, 0 < v → v < ρ → 0 < h v)
    (hneg : ∀ v, ρ < v → h v < 0) (hρ : 0 < ρ) {L : ℝ} (hL : MapClusterPt L atTop V) :
    L = 0 ∨ L = ρ := by
  have hL0 : 0 ≤ L := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := (hL.frequently (Iio_mem_nhds hcon)).exists
    exact absurd (hV0 n) (not_le.2 hn)
  -- a point with a small interval that is visited only finitely many times is not a limit point
  have hfin : ∀ a' b', a' < L → L < b' → ¬∀ᶠ n in atTop, V n ∉ Icc a' b' := by
    intro a' b' h1 h2 h3
    obtain ⟨n, hn, hn'⟩ := ((hL.frequently (Icc_mem_nhds h1 h2)).and_eventually h3).exists
    exact hn' hn
  by_contra hcon
  push Not at hcon
  obtain ⟨hL1, hL2⟩ := hcon
  have hL0' : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL1)
  rcases lt_or_gt_of_ne hL2 with hLρ | hLρ
  · have hne : (Icc (L / 2) ((L + ρ) / 2)).Nonempty := ⟨L, by constructor <;> linarith⟩
    obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    exact hfin (3 * L / 4) ((3 * L + ρ) / 4) (by linarith) (by linarith)
      (hV.eventually_notMem_Icc_of_pos (a := L / 2) (b := (L + ρ) / 2) (by linarith) (by linarith)
        (hpos v₀ (by linarith [hv₀.1]) (by linarith [hv₀.2])) fun v hv ↦ hmin hv)
  · have hne : (Icc ((L + ρ) / 2) (2 * L)).Nonempty := ⟨L, by constructor <;> linarith⟩
    obtain ⟨v₀, hv₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
    refine hfin ((3 * L + ρ) / 4) (3 * L / 2) (by linarith) (by linarith)
      (hV.eventually_notMem_Icc_of_neg (a := (L + ρ) / 2) (b := 2 * L) (c := -h v₀) (by linarith)
        (by linarith) (by linarith [hneg v₀ (by linarith [hv₀.1])]) fun v hv ↦ ?_)
    rw [neg_neg]
    exact hmax hv

/-- **Proposition 2.13** for a path: `V n` converges to `0` or to `ρ`. -/
theorem tendsto_zero_or (hV : PathRecursion h V Q) (hV0 : ∀ n, 0 ≤ V n) (hcont : Continuous h)
    {ρ : ℝ} (hρ : 0 < ρ) (hpos : ∀ v, 0 < v → v < ρ → 0 < h v) (hneg : ∀ v, ρ < v → h v < 0)
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ v ≥ R, h v ≤ -1) :
    Tendsto V atTop (𝓝 0) ∨ Tendsto V atTop (𝓝 ρ) := by
  have hbdd : ∀ᶠ n in atTop, V n ∈ Icc 0 (5 * R / 4) := by
    filter_upwards [hV.exists_eventually_lt hV0 hR0 hR] with n hn
    exact ⟨hV0 n, hn.le⟩
  have hcl : ∀ L, MapClusterPt L atTop V → L = 0 ∨ L = ρ := fun L hL ↦
    hV.eq_zero_or_eq_of_mapClusterPt hV0 hcont hpos hneg hρ hL
  -- the path does not visit both neighbourhoods infinitely often
  have hside : (∀ᶠ n in atTop, V n < 2 * ρ / 5) ∨ ∀ᶠ n in atTop, 3 * ρ / 5 < V n := by
    have hne : (Icc (ρ / 5) (4 * ρ / 5)).Nonempty := ⟨ρ / 5, by constructor <;> linarith⟩
    obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    exact hV.eventually_lt_or_eventually_gt (by linarith)
      (hV.eventually_notMem_Icc_of_pos (a := ρ / 5) (b := 4 * ρ / 5) (by linarith) (by linarith)
        (hpos v₀ (by linarith [hv₀.1]) (by linarith [hv₀.2])) fun v hv ↦ hmin hv)
  rcases hside with h1 | h1
  · refine Or.inl (isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbdd fun L _ hL ↦ ?_)
    rcases hcl L hL with h2 | h2
    · exact h2
    · obtain ⟨n, hn, hn'⟩ := ((hL.frequently (Ioi_mem_nhds (by rw [h2]; linarith :
        2 * ρ / 5 < L))).and_eventually h1).exists
      exact absurd hn' (not_lt.2 (le_of_lt hn))
  · refine Or.inr (isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbdd fun L _ hL ↦ ?_)
    rcases hcl L hL with h2 | h2
    · obtain ⟨n, hn, hn'⟩ := ((hL.frequently (Iio_mem_nhds (by rw [h2]; linarith :
        L < 3 * ρ / 5))).and_eventually h1).exists
      exact absurd hn' (not_lt.2 (le_of_lt hn))
    · exact h2

end PathRecursion

end RWSD
