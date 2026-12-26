module

public import RWSD.Nonlinear.Critical.Interpolation
public import RWSD.Nonlinear.Critical.OneStep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Convergence of the generators

This file contains Lemma 2.6 of the manuscript. Let `f` be a function of class `C²` with compact
support, or more generally a test function. Then

`sup_{t ≤ T} ‖∑_{n ≤ j < m(n,t)} 𝔼[f(G_{j+1}) - f(G_j) | ℱ_j] - ∫_0^t ℒ f(G_{m(n,s)}) ds‖ → 0`

in `L¹` as `n → ∞`. The same holds if the step process `G_{m(n,s)}` in the integral is replaced by
the interpolated path. Both statements follow from an estimate for processes `V` with the property
that `V(s)` belongs to the segment between `G_j` and `G_{j+1}` for
`t_j - t_n ≤ s ≤ t_{j+1} - t_n`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### Riemann sums -/

/-- The integral of a function that is close to `g_j` on the interval `[t_j - t_n, t_{j+1} - t_n]`
is close to `∑ g_j / (j+1)`. -/
theorem norm_integral_sub_sum_le {v : ℝ → F} {g : ℕ → F} {e : ℕ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hv : IntervalIntegrable v volume 0 (clock m - clock n))
    (h : ∀ j, n ≤ j → j < m → ∀ s ∈ Set.Icc (clock j - clock n) (clock (j + 1) - clock n),
      ‖v s - g j‖ ≤ e j) :
    ‖(∫ s in (0 : ℝ)..(clock m - clock n), v s) - ∑ j ∈ Finset.Ico n m, ((j : ℝ) + 1)⁻¹ • g j‖ ≤
      ∑ j ∈ Finset.Ico n m, ((j : ℝ) + 1)⁻¹ * e j := by
  have hle : ∀ j, clock j - clock n ≤ clock (j + 1) - clock n := fun j ↦
    sub_le_sub_right (clock_mono j.le_succ) _
  have hint : ∀ j ∈ Set.Ico n m,
      IntervalIntegrable v volume (clock j - clock n) (clock (j + 1) - clock n) := by
    intro j hj
    refine hv.mono_set ?_
    rw [Set.uIcc_of_le (hle j), Set.uIcc_of_le (sub_nonneg.2 (clock_mono hnm))]
    exact Set.Icc_subset_Icc (sub_nonneg.2 (clock_mono hj.1))
      (sub_le_sub_right (clock_mono hj.2) _)
  have h1 := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun j ↦ clock j - clock n) hnm hint
  simp only [sub_self] at h1
  rw [← h1, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have h2 : clock (j + 1) - clock n - (clock j - clock n) = ((j : ℝ) + 1)⁻¹ := by
    rw [clock_succ]
    ring
  have h3 : ((j : ℝ) + 1)⁻¹ • g j = ∫ _ in (clock j - clock n)..(clock (j + 1) - clock n), g j := by
    rw [intervalIntegral.integral_const, h2]
  rw [h3, ← intervalIntegral.integral_sub (hint j ⟨hj.1, hj.2⟩) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e j) fun s hs ↦ ?_).trans ?_
  · rw [Set.uIoc_of_le (hle j)] at hs
    exact h j hj.1 hj.2 s ⟨hs.1.le, hs.2⟩
  · rw [h2, abs_of_nonneg (by positivity), mul_comm]

/-- The preceding estimate for the integral over `[0, t]`. The last summand is the contribution of
the interval between `t_m - t_n` and `t`, where `m = m(n, t)`. -/
theorem norm_integral_sub_sum_lastIndex_le {v : ℝ → F} {g : ℕ → F} {e : ℕ → ℝ} (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hv : IntervalIntegrable v volume 0 t)
    (h : ∀ j, n ≤ j → ∀ s ∈ Set.Icc (clock j - clock n) (clock (j + 1) - clock n),
      ‖v s - g j‖ ≤ e j) :
    ‖(∫ s in (0 : ℝ)..t, v s) - ∑ j ∈ Finset.Ico n (lastIndex n t), ((j : ℝ) + 1)⁻¹ • g j‖ ≤
      ∑ j ∈ Finset.Ico n (lastIndex n t), ((j : ℝ) + 1)⁻¹ * e j +
        ((lastIndex n t : ℝ) + 1)⁻¹ * (‖g (lastIndex n t)‖ + e (lastIndex n t)) := by
  set m := lastIndex n t with hm
  have hnm : n ≤ m := le_lastIndex n ht
  have h0 : 0 ≤ clock m - clock n := sub_nonneg.2 (clock_mono hnm)
  have h1 : clock m - clock n ≤ t := clock_lastIndex_sub_le n ht
  have h2 : t < clock (m + 1) - clock n := lt_clock_lastIndex_succ_sub n ht
  have hv1 : IntervalIntegrable v volume 0 (clock m - clock n) := by
    refine hv.mono_set ?_
    rw [Set.uIcc_of_le h0, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc le_rfl h1
  have hv2 : IntervalIntegrable v volume (clock m - clock n) t := by
    refine hv.mono_set ?_
    rw [Set.uIcc_of_le h1, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc h0 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hv1 hv2, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_integral_sub_sum_le hnm hv1 fun j hj _ ↦ h j hj) ?_)
  have he : 0 ≤ ‖g m‖ + e m :=
    add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (h m hnm _ ⟨le_rfl, h1.trans h2.le⟩))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g m‖ + e m) fun s hs ↦ ?_).trans
    ?_
  · rw [Set.uIoc_of_le h1] at hs
    have h3 := h m hnm s ⟨hs.1.le, hs.2.trans h2.le⟩
    calc ‖v s‖ = ‖g m + (v s - g m)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g m‖ + e m := (norm_add_le _ _).trans (by gcongr)
  · rw [abs_of_nonneg (by linarith), mul_comm]
    gcongr
    rw [clock_succ] at h2
    linarith

/-! ### The estimate for processes between the points of the scheme -/

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0} {α : ℝ}
  {Sig : Matrix (Fin d) (Fin d) ℝ} {G U : ℕ → ℕ → Ω → Vec d}

/-- The function `v` of the time belongs to the segment between `G_j` and `G_{j+1}` during the
interval `[t_j - t_n, t_{j+1} - t_n]`, for all `j ≥ n`. -/
@[expose] def IsBetween (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) (v : ℝ → Vec d) : Prop :=
  ∀ j ≥ n, ∀ s ∈ Set.Icc (clock j - clock n) (clock (j + 1) - clock n),
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, v s = G n j ω + θ • (G n (j + 1) ω - G n j ω)

/-- The step process `s ↦ G_{m(n,s)}` is between the points of the scheme. -/
theorem isBetween_lastIndex (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    IsBetween G n ω fun s ↦ G n (lastIndex n s) ω := by
  intro j hj s hs
  rcases hs.2.lt_or_eq with h1 | h1
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [lastIndex_eq hj hs.1 h1, zero_smul, add_zero]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [lastIndex_eq (hj.trans j.le_succ) h1.ge (h1 ▸ sub_lt_sub_right (clock_strictMono
      (Nat.lt_succ_self _)) _), one_smul, add_sub_cancel]

/-- The interpolated path is between the points of the scheme. -/
theorem isBetween_path (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    IsBetween G n ω fun s ↦ path G n ω s.toNNReal := by
  intro j hj s hs
  have h0 : 0 ≤ s := (sub_nonneg.2 (clock_mono hj)).trans hs.1
  refine ⟨stepWeight n j s.toNNReal, ⟨stepWeight_nonneg _ _ _, stepWeight_le_one _ _ _⟩, ?_⟩
  exact path_apply G hj (by rw [Real.coe_toNNReal s h0]; exact hs.1)
    (by rw [Real.coe_toNNReal s h0]; exact hs.2) ω

/-- The main estimate in the proof of Lemma 2.6: for large `n` the errors for all `t ≤ T` and for
all processes `V` between the points of the scheme are bounded by one random variable with a small
expectation. -/
theorem exists_generator_error_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {f : Vec d → F} (hf : IsTestFunction f) {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∃ X : Ω → ℝ, Integrable X P ∧ ∫ ω, X ω ∂P ≤ ε ∧
      ∀ ω, ∀ v : ℝ → Vec d, IsBetween G n ω v → ∀ t, 0 ≤ t → t ≤ T →
        IntervalIntegrable (fun s ↦ generator α Sig f (v s)) volume 0 t →
        ‖∑ j ∈ Finset.Ico n (lastIndex n t),
            (P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
          ∫ s in (0 : ℝ)..t, generator α Sig f (v s)‖ ≤ X ω := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := h.exists_integral_one_add_norm_sq_le
  obtain ⟨Ki, hKi0, hKi⟩ := h.exists_integral_increment_sq_le hα hα1
  obtain ⟨C, hC0, hC⟩ := hf.exists_norm_generator_le Sig hα hα1
  set ε₁ := ε / (2 * (1 + (1 + K₁) * (T + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨c, hc, hc0, hcj⟩ := h.exists_integral_norm_condExp_sub_generator_le hα hα1 hf hε₁0
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_norm_add_sub_le_of_linear_growth
    (hf.continuous_generator Sig hα) hC hε₁0
  -- the convergent series
  set c' : ℕ → ℝ := fun j ↦ c j + (K₂ * Ki + C ^ 2 / (4 * ε₁) * K₁) * (((j : ℝ) + 1)⁻¹) ^ 2 with hc'
  have hc's : Summable c' := hc.add (summable_inv_sq.mul_left _)
  have hc'0 : ∀ j, 0 ≤ c' j := fun j ↦ add_nonneg (hc0 j) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_sum_nat_add c').eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  -- the error of the `j`-th step
  set err : ℕ → Ω → F := fun j ω ↦ (P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
    ((j : ℝ) + 1)⁻¹ • generator α Sig f (G n j ω) with herr
  set e : ℕ → Ω → ℝ := fun j ω ↦ ε₁ * (1 + ‖G n j ω‖) ^ 2 +
    K₂ * ‖G n (j + 1) ω - G n j ω‖ ^ 2 with he
  set Y : ℕ → Ω → ℝ := fun j ω ↦ ‖err j ω‖ + ((j : ℝ) + 1)⁻¹ * e j ω +
    C ^ 2 / (4 * ε₁) * (((j : ℝ) + 1)⁻¹) ^ 2 * (1 + ‖G n j ω‖) ^ 2 with hY
  have he0 : ∀ j ω, 0 ≤ e j ω := fun j ω ↦ by positivity
  have hY0 : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦ by
    have := he0 j ω
    positivity
  have herri : ∀ j ≥ n, Integrable (err j) P := fun j hj ↦
    integrable_condExp.sub ((h.integrable_generator hα hα1 hf hn1 hj).smul _)
  have i1 : ∀ j ≥ n, Integrable (fun ω ↦ (1 + ‖G n j ω‖) ^ 2) P := fun j hj ↦
    h.integrable_one_add_norm_sq hn1 hj
  have i2 : ∀ j ≥ n, Integrable (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖ ^ 2) P := fun j hj ↦
    (h.memLp_two_increment hn1 hj).integrable_norm_pow two_ne_zero
  have hei : ∀ j ≥ n, Integrable (e j) P := fun j hj ↦
    ((i1 j hj).const_mul _).add ((i2 j hj).const_mul _)
  have hYi : ∀ j ≥ n, Integrable (Y j) P := fun j hj ↦
    ((herri j hj).norm.add ((hei j hj).const_mul _)).add ((i1 j hj).const_mul _)
  have hYint : ∀ j ≥ n, ∫ ω, Y j ω ∂P ≤ ε₁ * (1 + K₁) * ((j : ℝ) + 1)⁻¹ + c' j := by
    intro j hj
    have h1 : ∫ ω, e j ω ∂P ≤ ε₁ * K₁ + K₂ * (Ki * ((j : ℝ) + 1)⁻¹) := by
      rw [he]
      simp only
      rw [integral_add ((i1 j hj).const_mul _) ((i2 j hj).const_mul _), integral_const_mul,
        integral_const_mul]
      gcongr
      · exact hK₁ n hn1 j hj
      · exact hKi n hn1 j hj
    have h2 : ∫ ω, Y j ω ∂P = ∫ ω, ‖err j ω‖ ∂P + ((j : ℝ) + 1)⁻¹ * ∫ ω, e j ω ∂P +
        C ^ 2 / (4 * ε₁) * (((j : ℝ) + 1)⁻¹) ^ 2 * ∫ ω, (1 + ‖G n j ω‖) ^ 2 ∂P := by
      have i3 : Integrable (fun ω ↦ ‖err j ω‖ + ((j : ℝ) + 1)⁻¹ * e j ω) P :=
        (herri j hj).norm.add ((hei j hj).const_mul _)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (herri j hj).norm ((hei j hj).const_mul _),
        ← integral_add i3 ((i1 j hj).const_mul _)]
    rw [h2]
    calc _ ≤ (ε₁ * ((j : ℝ) + 1)⁻¹ + c j) +
          ((j : ℝ) + 1)⁻¹ * (ε₁ * K₁ + K₂ * (Ki * ((j : ℝ) + 1)⁻¹)) +
          C ^ 2 / (4 * ε₁) * (((j : ℝ) + 1)⁻¹) ^ 2 * K₁ := by
          gcongr
          · exact hcj n hn1 j hj
          · exact hK₁ n hn1 j hj
      _ = ε₁ * (1 + K₁) * ((j : ℝ) + 1)⁻¹ + c' j := by
          rw [hc']
          ring
  set N := lastIndex n T with hN
  have hnN : n ≤ N := le_lastIndex n hT
  have hsum : ∀ j ∈ Finset.Ico n (N + 1), Integrable (Y j) P := fun j hj ↦
    hYi j (Finset.mem_Ico.1 hj).1
  refine ⟨fun ω ↦ ε₁ + ∑ j ∈ Finset.Ico n (N + 1), Y j ω,
    (integrable_const _).add (integrable_finsetSum _ hsum), ?_, fun ω v hv t ht0 htT hvi ↦ ?_⟩
  · -- the expectation of the bound
    rw [integral_add (integrable_const _) (integrable_finsetSum _ hsum),
      integral_finsetSum _ hsum]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 : ∑ j ∈ Finset.Ico n (N + 1), ((j : ℝ) + 1)⁻¹ ≤ T + 1 := by
      rw [← clock_sub_clock (hnN.trans N.le_succ), clock_succ]
      have h2 := clock_lastIndex_sub_le n hT
      have h3 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
      linarith
    calc ε₁ + ∑ j ∈ Finset.Ico n (N + 1), ∫ ω, Y j ω ∂P
        ≤ ε₁ + ∑ j ∈ Finset.Ico n (N + 1), (ε₁ * (1 + K₁) * ((j : ℝ) + 1)⁻¹ + c' j) := by
          gcongr with j hj
          exact hYint j (Finset.mem_Ico.1 hj).1
      _ = ε₁ + (ε₁ * (1 + K₁) * ∑ j ∈ Finset.Ico n (N + 1), ((j : ℝ) + 1)⁻¹ +
            ∑ j ∈ Finset.Ico n (N + 1), c' j) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ε₁ + (ε₁ * (1 + K₁) * (T + 1) + ε / 2) := by
          gcongr
          exact (sum_Ico_le_tsum_add hc's hc'0 n (N + 1)).trans
            (hn₀ n ((le_max_left _ _).trans hn)).le
      _ = ε₁ * (1 + (1 + K₁) * (T + 1)) + ε / 2 := by ring
      _ = ε := by
          rw [hε₁]
          field_simp
          ring
  · -- the pointwise estimate
    set m := lastIndex n t with hm
    have hnm : n ≤ m := le_lastIndex n ht0
    have hmN : m ≤ N := lastIndex_mono n ht0 htT
    have h1 := norm_integral_sub_sum_lastIndex_le (e := fun j ↦ e j ω)
      (g := fun j ↦ generator α Sig f (G n j ω)) n ht0 hvi fun j hj s hs ↦ by
        obtain ⟨θ, hθ, h2⟩ := hv j hj s hs
        rw [h2]
        refine (hK₂ _ _).trans ?_
        simp only [he]
        gcongr
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have h2 : ((m : ℝ) + 1)⁻¹ * (‖generator α Sig f (G n m ω)‖ + e m ω) ≤ ε₁ + Y m ω := by
      have h3 : ((m : ℝ) + 1)⁻¹ * ‖generator α Sig f (G n m ω)‖ ≤
          ε₁ + C ^ 2 / (4 * ε₁) * (((m : ℝ) + 1)⁻¹) ^ 2 * (1 + ‖G n m ω‖) ^ 2 := by
        have h4 : ((m : ℝ) + 1)⁻¹ * ‖generator α Sig f (G n m ω)‖ ≤
            ((m : ℝ) + 1)⁻¹ * (C * (1 + ‖G n m ω‖)) := by
          gcongr
          exact hC _
        have h5 : 0 ≤ (((m : ℝ) + 1)⁻¹ * (C * (1 + ‖G n m ω‖)) - 2 * ε₁) ^ 2 / (4 * ε₁) := by
          positivity
        have h6 : (((m : ℝ) + 1)⁻¹ * (C * (1 + ‖G n m ω‖)) - 2 * ε₁) ^ 2 / (4 * ε₁) =
            C ^ 2 / (4 * ε₁) * (((m : ℝ) + 1)⁻¹) ^ 2 * (1 + ‖G n m ω‖) ^ 2 + ε₁ -
              ((m : ℝ) + 1)⁻¹ * (C * (1 + ‖G n m ω‖)) := by
          field_simp
          ring
        linarith
      have h4 : 0 ≤ ‖err m ω‖ := norm_nonneg _
      rw [mul_add]
      simp only [hY]
      linarith
    have h3 : ∑ j ∈ Finset.Ico n m, (P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
        ∫ s in (0 : ℝ)..t, generator α Sig f (v s) = ∑ j ∈ Finset.Ico n m, err j ω -
        ((∫ s in (0 : ℝ)..t, generator α Sig f (v s)) -
          ∑ j ∈ Finset.Ico n m, ((j : ℝ) + 1)⁻¹ • generator α Sig f (G n j ω)) := by
      simp only [herr, Finset.sum_sub_distrib]
      abel
    rw [h3]
    calc _ ≤ ∑ j ∈ Finset.Ico n m, ‖err j ω‖ + (∑ j ∈ Finset.Ico n m, ((j : ℝ) + 1)⁻¹ * e j ω +
          ((m : ℝ) + 1)⁻¹ * (‖generator α Sig f (G n m ω)‖ + e m ω)) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) h1)
      _ ≤ ∑ j ∈ Finset.Ico n m, Y j ω + (ε₁ + Y m ω) := by
          rw [← add_assoc, ← Finset.sum_add_distrib]
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) h2
          simp only [hY]
          exact le_add_of_nonneg_right (by positivity)
      _ = ε₁ + ∑ j ∈ Finset.Ico n (m + 1), Y j ω := by
          rw [Finset.sum_Ico_succ_top hnm]
          ring
      _ ≤ ε₁ + ∑ j ∈ Finset.Ico n (N + 1), Y j ω :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (by omega)) fun j _ _ ↦ hY0 j ω)

/-! ### Lemma 2.6 -/

omit [CompleteSpace F] in
/-- Along the interpolated path the function `ℒ f` is integrable on bounded intervals. -/
theorem intervalIntegrable_generator_path {f : Vec d → F} (hf : IsTestFunction f) (hα : 0 < α)
    (G : ℕ → ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) (s t : ℝ) :
    IntervalIntegrable (fun s ↦ generator α Sig f (path G n ω s.toNNReal)) volume s t :=
  ((hf.continuous_generator Sig hα).comp
    ((path G n ω).continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _

omit [CompleteSpace F] in
/-- Along the step process the function `ℒ f` is integrable on bounded intervals. -/
theorem intervalIntegrable_generator_lastIndex (f : Vec d → F) (G : ℕ → ℕ → Ω → Vec d) (n : ℕ)
    (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ generator α Sig f (G n (lastIndex n s) ω)) volume 0 t := by
  have hmono : MonotoneOn (lastIndex n) (Set.Icc 0 t) := fun s hs s' _ h ↦
    lastIndex_mono n hs.1 h
  have hm : AEStronglyMeasurable (lastIndex n) (volume.restrict (Set.Icc 0 t)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).aestronglyMeasurable
  have hc : Continuous fun j : ℕ ↦ generator α Sig f (G n j ω) := continuous_of_discreteTopology
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable hm)
    (∑ j ∈ Finset.range (lastIndex n t + 1), ‖generator α Sig f (G n j ω)‖) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs ↦ ?_)
  exact Finset.single_le_sum (f := fun j ↦ ‖generator α Sig f (G n j ω)‖)
    (fun j _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (lastIndex_mono n hs.1 hs.2)))

/-- Lemma 2.6 of the manuscript for general test functions. -/
theorem tendsto_generator_of_isTestFunction [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {f : Vec d → F}
    (hf : IsTestFunction f) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ ∫⁻ ω, ⨆ t ∈ Set.Icc 0 T,
      ‖∑ j ∈ Finset.Ico n (lastIndex n t),
          (P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
        ∫ s in (0 : ℝ)..t, generator α Sig f (G n (lastIndex n s) ω)‖ₑ ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε', hε', hε'1⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | h1
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h1, ENNReal.ofReal_toReal_le⟩
  obtain ⟨n₀, -, hn₀⟩ := h.exists_generator_error_le hα hα1 hf hT hε'
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨X, hX, hXε, hle⟩ := hn₀ n hn
  have hle' : ∀ ω, ∀ t ∈ Set.Icc 0 T, ‖∑ j ∈ Finset.Ico n (lastIndex n t),
        (P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j]) ω -
      ∫ s in (0 : ℝ)..t, generator α Sig f (G n (lastIndex n s) ω)‖ ≤ X ω := fun ω t ht ↦
    hle ω _ (isBetween_lastIndex G n ω) t ht.1 ht.2
      (intervalIntegrable_generator_lastIndex f G n ω ht.1)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω ↦ (norm_nonneg _).trans (hle' ω 0 ⟨le_rfl, hT⟩)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hle' ω t ht)
    _ = ENNReal.ofReal (∫ ω, X ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ hX0)).symm
    _ ≤ ε := (ENNReal.ofReal_le_ofReal hXε).trans hε'1

/-- **Lemma 2.6** of the manuscript: let `φ` be a function of class `C²` with compact support and
let `T ≥ 0`. Then

`sup_{0 ≤ t ≤ T} |∑_{n ≤ j < m(n,t)} 𝔼[φ(G_{j+1}) - φ(G_j) | ℱ_j] - ∫_0^t ℒ φ(G_{m(n,s)}) ds| → 0`

in `L¹` as `n → ∞`. -/
theorem tendsto_generator [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U)
    (hα : 0 < α) (hα1 : α < 1) {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ ∫⁻ ω, ⨆ t ∈ Set.Icc 0 T,
      ‖∑ j ∈ Finset.Ico n (lastIndex n t),
          (P[fun ω ↦ φ (G n (j + 1) ω) - φ (G n j ω) | 𝓕 n j]) ω -
        ∫ s in (0 : ℝ)..t, generator α Sig φ (G n (lastIndex n s) ω)‖ₑ ∂P) atTop (𝓝 0) :=
  h.tendsto_generator_of_isTestFunction hα hα1 (isTestFunction_of_contDiff hφ hφc) hT

end DiffusionScheme

end RWSD
