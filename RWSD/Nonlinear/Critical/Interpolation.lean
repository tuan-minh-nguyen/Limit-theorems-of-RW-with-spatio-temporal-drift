module

public import RWSD.Nonlinear.Critical.Clock
public import RWSD.Nonlinear.Critical.PathSpace

/-! # The interpolated paths

Let `(G_j)`, `j ≥ n`, be a sequence in `ℝ^d`. We consider the continuous path `W` with
`W(t_j - t_n) = G_j` for all `j ≥ n` that is linear between these times. For the row `n` of an array
`(G n j)` this path is called `path G n ω`. The manuscript works with the step process `G_{m(n,t)}`;
the distance between the two processes is at most the largest increment `‖G_{j+1} - G_j‖`.

* `path_apply`: for `t_j - t_n ≤ s ≤ t_{j+1} - t_n` we have `W(s) = G_j + θ (G_{j+1} - G_j)`, where
  `θ = θ_j(s) ∈ [0, 1]` does not depend on the sequence.
* `path_clock`: `W(t_j - t_n) = G_j`.
* `measurable_path`: the path is a random variable with values in the path space.
* `measurable_path_apply`: if `s ≤ t_k - t_n`, then `W(s)` is determined by `G_n, …, G_k`. -/

public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### The weights -/

/-- The weight `θ_j(s) = (j + 1) (s - (t_j - t_n))`, restricted to the interval `[0, 1]`. -/
@[expose] noncomputable def stepWeight (n j : ℕ) (s : ℝ≥0) : ℝ :=
  max 0 (min 1 (((j : ℝ) + 1) * (s - (clock j - clock n))))

theorem continuous_stepWeight (n j : ℕ) : Continuous (stepWeight n j) := by
  unfold stepWeight
  fun_prop

theorem stepWeight_nonneg (n j : ℕ) (s : ℝ≥0) : 0 ≤ stepWeight n j s := le_max_left _ _

theorem stepWeight_le_one (n j : ℕ) (s : ℝ≥0) : stepWeight n j s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem stepWeight_eq_zero {n j : ℕ} {s : ℝ≥0} (h : s ≤ clock j - clock n) :
    stepWeight n j s = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem stepWeight_eq_one {n j : ℕ} {s : ℝ≥0} (h : clock (j + 1) - clock n ≤ s) :
    stepWeight n j s = 1 := by
  have h1 : 1 ≤ ((j : ℝ) + 1) * (s - (clock j - clock n)) := by
    rw [clock_succ] at h
    have h2 : ((j : ℝ) + 1)⁻¹ ≤ s - (clock j - clock n) := by linarith
    calc (1 : ℝ) = ((j : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  rw [stepWeight, min_eq_left h1, max_eq_right zero_le_one]

private theorem locallyFinite_clock (n : ℕ) :
    LocallyFinite fun i : ℕ ↦ {s : ℝ≥0 | clock (n + i) - clock n < s} := by
  intro s
  refine ⟨Set.Iio (s + 1), Iio_mem_nhds (lt_add_of_pos_right s one_pos), ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_clock.eventually
    (eventually_ge_atTop ((s : ℝ) + 1 + clock n))).exists_forall_of_atTop
  refine (Set.finite_lt_nat N).subset ?_
  rintro i ⟨r, hr1, hr2⟩
  by_contra h
  have h0 : ¬i < N := h
  have h1 := hN (n + i) (by omega)
  have h2 : (r : ℝ) < s + 1 := by exact_mod_cast hr2
  have h3 : clock (n + i) - clock n < r := hr1
  linarith

/-! ### Linear interpolation -/

/-- The sum that defines the interpolated path is continuous as a function of the sequence and of
the time. -/
theorem continuous_interpolate_aux (n : ℕ) : Continuous fun p : (ℕ → Vec d) × ℝ≥0 ↦
    p.1 0 + ∑ᶠ i, stepWeight n (n + i) p.2 • (p.1 (i + 1) - p.1 i) := by
  refine ((continuous_apply 0).comp continuous_fst).add (continuous_finsum (fun i ↦ ?_) ?_)
  · exact ((continuous_stepWeight n (n + i)).comp continuous_snd).smul
      (((continuous_apply (i + 1)).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_fst))
  · refine ((locallyFinite_clock n).preimage_continuous
      (g := fun p : (ℕ → Vec d) × ℝ≥0 ↦ p.2) continuous_snd).subset fun i p hp ↦ ?_
    by_contra h
    refine hp ?_
    change stepWeight n (n + i) p.2 • _ = 0
    rw [stepWeight_eq_zero (not_lt.1 h), zero_smul]

/-- The path `W` with `W(t_{n+i} - t_n) = g_i` for all `i ≥ 0` that is linear between these
times. -/
@[expose] noncomputable def interpolate (n : ℕ) (g : ℕ → Vec d) : C(ℝ≥0, Vec d) where
  toFun s := g 0 + ∑ᶠ i, stepWeight n (n + i) s • (g (i + 1) - g i)
  continuous_toFun := (continuous_interpolate_aux n).comp (Continuous.prodMk_right g)

/-- The interpolated path depends continuously on the sequence. -/
theorem continuous_interpolate (n : ℕ) :
    Continuous (interpolate n : (ℕ → Vec d) → C(ℝ≥0, Vec d)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_interpolate_aux n)

/-- For `s ≤ t_{n+k} - t_n` only the first `k` increments contribute. -/
theorem interpolate_apply_of_le (n : ℕ) (g : ℕ → Vec d) {k : ℕ} {s : ℝ≥0}
    (h : s ≤ clock (n + k) - clock n) :
    interpolate n g s = g 0 + ∑ i ∈ Finset.range k, stepWeight n (n + i) s • (g (i + 1) - g i) := by
  change g 0 + _ = _
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h1
  refine hi ?_
  have h2 : clock (n + k) ≤ clock (n + i) := clock_mono (by omega)
  change stepWeight n (n + i) s • _ = 0
  rw [stepWeight_eq_zero (by linarith), zero_smul]

theorem interpolate_apply (n : ℕ) (g : ℕ → Vec d) {k : ℕ} {s : ℝ≥0}
    (h1 : clock (n + k) - clock n ≤ s) (h2 : s ≤ clock (n + k + 1) - clock n) :
    interpolate n g s = g k + stepWeight n (n + k) s • (g (k + 1) - g k) := by
  rw [interpolate_apply_of_le n g (k := k + 1) (by rwa [← add_assoc]), Finset.sum_range_succ,
    ← add_assoc]
  congr 1
  have h3 : ∑ i ∈ Finset.range k, stepWeight n (n + i) s • (g (i + 1) - g i) =
      ∑ i ∈ Finset.range k, (g (i + 1) - g i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h4 : clock (n + i + 1) ≤ clock (n + k) := clock_mono (by
      have := Finset.mem_range.1 hi
      omega)
    rw [stepWeight_eq_one (by linarith), one_smul]
  rw [h3, Finset.sum_range_sub, add_sub_cancel]

/-! ### The paths of an array -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {G : ℕ → ℕ → Ω → Vec d}

/-- The interpolated path of the row `n` of the array `(G n j)`: it has the value `G n j` at the
time `t_j - t_n`, for all `j ≥ n`, and it is linear between these times. -/
@[expose] noncomputable def path (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : C(ℝ≥0, Vec d) :=
  interpolate n fun i ↦ G n (n + i) ω

/-- For `t_j - t_n ≤ s ≤ t_{j+1} - t_n` we have `W(s) = G_j + θ_j(s) (G_{j+1} - G_j)`. -/
theorem path_apply (G : ℕ → ℕ → Ω → Vec d) {n j : ℕ} (hj : n ≤ j) {s : ℝ≥0}
    (h1 : clock j - clock n ≤ s) (h2 : s ≤ clock (j + 1) - clock n) (ω : Ω) :
    path G n ω s = G n j ω + stepWeight n j s • (G n (j + 1) ω - G n j ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact interpolate_apply n _ h1 h2

theorem path_apply_lastIndex (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    path G n ω s = G n (lastIndex n s) ω +
      stepWeight n (lastIndex n s) s • (G n (lastIndex n s + 1) ω - G n (lastIndex n s) ω) :=
  path_apply G (le_lastIndex n s.2) (clock_lastIndex_sub_le n s.2)
    (lt_clock_lastIndex_succ_sub n s.2).le ω

/-- `W(t_j - t_n) = G_j`. -/
theorem path_clock (G : ℕ → ℕ → Ω → Vec d) {n j : ℕ} (hj : n ≤ j) {s : ℝ≥0}
    (hs : (s : ℝ) = clock j - clock n) (ω : Ω) : path G n ω s = G n j ω := by
  rw [path_apply G hj hs.ge (by rw [hs]; gcongr; exact clock_mono j.le_succ),
    stepWeight_eq_zero hs.le, zero_smul, add_zero]

theorem path_zero (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : path G n ω 0 = G n n ω :=
  path_clock G le_rfl (by simp) ω

/-- The distance between the interpolated path and the step process `G_{m(n,s)}`. -/
theorem norm_path_sub_le (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    ‖path G n ω s - G n (lastIndex n s) ω‖ ≤
      ‖G n (lastIndex n s + 1) ω - G n (lastIndex n s) ω‖ := by
  rw [path_apply_lastIndex, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (stepWeight_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (stepWeight_le_one _ _ _)

/-- The distance between the interpolated path and the next point of the sequence. -/
theorem norm_path_sub_succ_le (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    ‖path G n ω s - G n (lastIndex n s + 1) ω‖ ≤
      ‖G n (lastIndex n s + 1) ω - G n (lastIndex n s) ω‖ := by
  have h1 : path G n ω s - G n (lastIndex n s + 1) ω = (stepWeight n (lastIndex n s) s - 1) •
      (G n (lastIndex n s + 1) ω - G n (lastIndex n s) ω) := by
    rw [path_apply_lastIndex, sub_smul, one_smul]
    abel
  rw [h1, norm_smul, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (stepWeight_le_one _ _ _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [stepWeight_nonneg n (lastIndex n s) s])

/-- The interpolated path is a random variable with values in the path space. -/
theorem measurable_path {n : ℕ} (hG : ∀ j, n ≤ j → Measurable (G n j)) : Measurable (path G n) :=
  (continuous_interpolate n).measurable.comp
    (measurable_pi_lambda _ fun i ↦ hG (n + i) (Nat.le_add_right n i))

/-- For `s ≤ t_k - t_n` the value `W(s)` is determined by `G_n, …, G_k`. -/
theorem measurable_path_apply {n : ℕ} {ℱ : Filtration ℕ m0}
    (hG : ∀ j, n ≤ j → Measurable[ℱ j] (G n j)) {k : ℕ} (hk : n ≤ k) {s : ℝ≥0}
    (hs : s ≤ clock k - clock n) : Measurable[ℱ k] fun ω ↦ path G n ω s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (fun ω ↦ path G n ω s) = fun ω ↦ G n n ω + ∑ i ∈ Finset.range k,
      stepWeight n (n + i) s • (G n (n + (i + 1)) ω - G n (n + i) ω) := by
    funext ω
    exact interpolate_apply_of_le n _ hs
  have h2 : ∀ i ≤ k, Measurable[ℱ (n + k)] (G n (n + i)) := fun i hi ↦
    (hG (n + i) (Nat.le_add_right n i)).mono (ℱ.mono (by omega)) le_rfl
  rw [h1]
  refine (h2 0 (Nat.zero_le k)).add (Finset.measurable_fun_sum _ fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  exact (measurable_const_smul (stepWeight n (n + i) s)).comp
    ((h2 (i + 1) (by omega)).sub (h2 i (by omega)))

end RWSD
