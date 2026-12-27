module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Convergence
public import RWSD.Probability.InMeasure

/-! # Convergence of martingales that are bounded in `L²`

Let `ξ 1, ξ 2, …` be square integrable martingale differences with values in a finite-dimensional
Euclidean space, and let `M_n = ξ 1 + ⋯ + ξ n`. Suppose that `∑ k, 𝔼[‖ξ k‖²] < ∞`.

* `IsMartingaleDiff.exists_tendsto_integral_norm_sq`: `M_n` converges in `L²`, because the
  martingale differences are orthogonal and `L²` is complete.
* `IsMartingaleDiff.exists_limit`: `M_n` converges almost surely and in `L²`. The almost sure
  convergence is Doob's convergence theorem, applied to the coordinates of `M_n`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]

/-! ### The norm of `L²` -/

/-- The square of the distance in `L²` is a second moment. -/
theorem norm_toLp_sub_sq {V W : Ω → E} (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    ‖hV.toLp V - hW.toLp W‖ ^ 2 = ∫ ω, ‖V ω - W ω‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ ω, ‖(V - W) ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  change _ = ∫ ω, ‖(V - W) ω‖ ^ 2 ∂μ
  rw [← MemLp.toLp_sub, Lp.norm_toLp,
    (hV.sub hW).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- Let `Y m → T` in `L²`. If `𝔼[‖Y m - Y r‖²] ≤ a` for all `m ≥ r`, then
`𝔼[‖Y r - T‖²] ≤ a`. -/
theorem integral_norm_sq_sub_le_of_tendsto {Y : ℕ → Ω → E} {T : Ω → E}
    (hY : ∀ m, MemLp (Y m) 2 μ) (hT2 : MemLp T 2 μ)
    (hT : Tendsto (fun m ↦ ∫ ω, ‖Y m ω - T ω‖ ^ 2 ∂μ) atTop (𝓝 0)) {r : ℕ} {a : ℝ}
    (ha : ∀ m, r ≤ m → ∫ ω, ‖Y m ω - Y r ω‖ ^ 2 ∂μ ≤ a) :
    ∫ ω, ‖Y r ω - T ω‖ ^ 2 ∂μ ≤ a := by
  simp only [← norm_toLp_sub_sq (hY _) hT2] at hT
  have h1 : Tendsto (fun m ↦ (hY m).toLp (Y m)) atTop (𝓝 (hT2.toLp T)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hT.sqrt
  have h2 := ((h1.sub_const ((hY r).toLp (Y r))).norm).pow 2
  rw [← norm_toLp_sub_sq (hY r) hT2, norm_sub_rev]
  refine le_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop r] with m hm
  rw [norm_toLp_sub_sq (hY m) (hY r)]
  exact ha m hm

/-! ### Martingale differences -/

variable [InnerProductSpace ℝ E]

/-- The inner product of two square integrable random vectors is integrable. -/
theorem integrable_inner_of_memLp {V W : Ω → E} (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun ω ↦ ⟪V ω, W ω⟫) μ := by
  refine (hV.norm.integrable_mul hW.norm).mono
    (hV.aestronglyMeasurable.inner hW.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

/-- If `V` is `m`-measurable and `𝔼[D | m] = 0`, then `𝔼[⟪V, D⟫ | m] = 0`. -/
theorem condExp_inner_eq_zero [CompleteSpace E] [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {V D : Ω → E}
    (hVm : StronglyMeasurable[m] V) (hV : MemLp V 2 μ) (hD : MemLp D 2 μ) (h0 : μ[D | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪V ω, D ω⟫ | m] =ᵐ[μ] 0 := by
  have h1 : Integrable (fun ω ↦ innerSL ℝ (V ω) (D ω)) μ := integrable_inner_of_memLp hV hD
  have h2 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hVm h1
    (hD.integrable one_le_two)
  filter_upwards [h2, h0] with ω h3 h4
  refine h3.trans ?_
  rw [h4, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- If `V` is `m`-measurable and `𝔼[D | m] = 0`, then `𝔼[⟪V, D⟫] = 0`. -/
theorem integral_inner_eq_zero [CompleteSpace E] [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0)
    {V D : Ω → E} (hVm : StronglyMeasurable[m] V) (hV : MemLp V 2 μ) (hD : MemLp D 2 μ)
    (h0 : μ[D | m] =ᵐ[μ] 0) : ∫ ω, ⟪V ω, D ω⟫ ∂μ = 0 := by
  rw [← integral_condExp hm, integral_congr_ae (condExp_inner_eq_zero hVm hV hD h0)]
  simp

variable [MeasurableSpace E]

/-- Square integrable martingale differences: `ξ k` is `ℱ k`-measurable and
`𝔼[ξ (k+1) | ℱ k] = 0`. -/
structure IsMartingaleDiff (μ : Measure Ω) (ℱ : Filtration ℕ m0) (ξ : ℕ → Ω → E) : Prop where
  measurable : ∀ k, Measurable[ℱ k] (ξ k)
  memLp_two : ∀ k, MemLp (ξ k) 2 μ
  condExp_eq_zero : ∀ k, μ[ξ (k + 1) | ℱ k] =ᵐ[μ] 0

namespace IsMartingaleDiff

variable {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E}

theorem memLp_two_sum (h : IsMartingaleDiff μ ℱ ξ) (s : Finset ℕ) :
    MemLp (fun ω ↦ ∑ k ∈ s, ξ k ω) 2 μ :=
  memLp_finsetSum s fun k _ ↦ h.memLp_two k

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem measurable_sum (h : IsMartingaleDiff μ ℱ ξ) {s : Finset ℕ} {n : ℕ} (hs : ∀ k ∈ s, k ≤ n) :
    Measurable[ℱ n] fun ω ↦ ∑ k ∈ s, ξ k ω :=
  Finset.measurable_fun_sum s fun k hk ↦ (h.measurable k).mono (ℱ.mono (hs k hk)) le_rfl

/-- Martingale differences are orthogonal: `𝔼[‖ξ (m+1) + ⋯ + ξ n‖²] = ∑ 𝔼[‖ξ k‖²]`. -/
theorem integral_norm_sq_sum [IsFiniteMeasure μ] (h : IsMartingaleDiff μ ℱ ξ) (m n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), ξ k ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico (m + 1) (n + 1), ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
  rcases Nat.lt_or_ge n m with hnm | hmn
  · rw [Finset.Ico_eq_empty (by omega)]
    simp
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hmn' : m + 1 ≤ n + 1 := by omega
    set V : Ω → E := fun ω ↦ ∑ k ∈ Finset.Ico (m + 1) (n + 1), ξ k ω with hV
    have hV2 : MemLp V 2 μ := h.memLp_two_sum _
    have hVm : StronglyMeasurable[ℱ n] V :=
      (h.measurable_sum fun k hk ↦ by have := Finset.mem_Ico.1 hk; omega).stronglyMeasurable
    have hD := h.memLp_two (n + 1)
    have h0 := integral_inner_eq_zero (ℱ.le n) hVm hV2 hD (h.condExp_eq_zero n)
    rw [Finset.sum_Ico_succ_top hmn', ← ih]
    have e : ∀ ω, ‖∑ k ∈ Finset.Ico (m + 1) (n + 1 + 1), ξ k ω‖ ^ 2 =
        ‖V ω‖ ^ 2 + 2 * ⟪V ω, ξ (n + 1) ω⟫ + ‖ξ (n + 1) ω‖ ^ 2 := fun ω ↦ by
      rw [Finset.sum_Ico_succ_top hmn', norm_add_sq_real]
    have i1 : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV2.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun ω ↦ 2 * ⟪V ω, ξ (n + 1) ω⟫) μ :=
      (integrable_inner_of_memLp hV2 hD).const_mul 2
    have i3 : Integrable (fun ω ↦ ‖ξ (n + 1) ω‖ ^ 2) μ := hD.integrable_norm_pow two_ne_zero
    simp only [e]
    rw [integral_add (f := fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, ξ (n + 1) ω⟫) (i1.add i2) i3,
      integral_add i1 i2, integral_const_mul, h0, mul_zero, add_zero]

/-- The second moments of the increments of `M_n`: `𝔼[‖M_m - M_r‖²] ≤ ∑_{k > r} 𝔼[‖ξ k‖²]` for
`m ≥ r`. -/
theorem integral_norm_sq_sub_le [IsFiniteMeasure μ] (h : IsMartingaleDiff μ ℱ ξ)
    (hs : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) {r m : ℕ} (hrm : r ≤ m) :
    ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, ξ k ω - ∑ k ∈ Finset.Icc 1 r, ξ k ω‖ ^ 2 ∂μ ≤
      ∑' k, ∫ ω, ‖ξ (k + r + 1) ω‖ ^ 2 ∂μ := by
  have h1 : ∀ ω, ∑ k ∈ Finset.Icc 1 m, ξ k ω - ∑ k ∈ Finset.Icc 1 r, ξ k ω =
      ∑ k ∈ Finset.Ico (r + 1) (m + 1), ξ k ω := fun ω ↦ by
    have h2 := Finset.sum_Ico_consecutive (fun k ↦ ξ k ω) (Nat.le_add_left 1 r)
      (Nat.succ_le_succ hrm)
    have h3 : ∀ a, Finset.Icc 1 a = Finset.Ico 1 (a + 1) := fun a ↦ rfl
    rw [h3, h3, ← h2, add_sub_cancel_left]
  simp only [h1]
  rw [h.integral_norm_sq_sum, Finset.sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
    (((summable_nat_add_iff r).2 hs).sum_le_tsum (Finset.range (m + 1 - (r + 1)))
      fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  rw [show r + 1 + k = k + r + 1 by ring]

/-- If `∑ k, 𝔼[‖ξ k‖²] < ∞`, then `M_n = ξ 1 + ⋯ + ξ n` converges in `L²`: the martingale
differences are orthogonal, so that `(M_n)` is a Cauchy sequence, and `L²` is complete. -/
theorem exists_tendsto_integral_norm_sq [IsFiniteMeasure μ] (h : IsMartingaleDiff μ ℱ ξ)
    (hs : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) :
    ∃ T : Ω → E, MemLp T 2 μ ∧
      Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, ξ k ω - T ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hY := fun m ↦ h.memLp_two_sum (Finset.Icc 1 m)
  have hcau : CauchySeq fun m ↦ (hY m).toLp _ := by
    refine cauchySeq_of_le_tendsto_0' (fun r ↦ Real.sqrt (∑' k, ∫ ω, ‖ξ (k + r + 1) ω‖ ^ 2 ∂μ))
      (fun r m hrm ↦ ?_) ?_
    · rw [dist_comm, dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_toLp_sub_sq (hY m) (hY r)]
      exact h.integral_norm_sq_sub_le hs hrm
    · simpa only [Real.sqrt_zero] using
        (tendsto_sum_nat_add fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ).sqrt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨g, Lp.memLp g, ?_⟩
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hg).pow 2
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr fun m ↦ ?_
  have h2 := norm_toLp_sub_sq (hY m) (Lp.memLp g)
  rwa [Lp.toLp_coeFn] at h2

/-- The coordinates of martingale differences are martingale differences. -/
theorem inner_left [IsFiniteMeasure μ] (h : IsMartingaleDiff μ ℱ ξ) (v : E) :
    IsMartingaleDiff μ ℱ (fun k ω ↦ ⟪v, ξ k ω⟫) where
  measurable k := (innerSL ℝ v).continuous.measurable.comp (h.measurable k)
  memLp_two k := (innerSL ℝ v).comp_memLp' (h.memLp_two k)
  condExp_eq_zero k := by
    filter_upwards [(innerSL ℝ v).comp_condExp_comm (m := ℱ k)
      ((h.memLp_two (k + 1)).integrable one_le_two), h.condExp_eq_zero k] with ω h1 h2
    change (μ[⇑(innerSL ℝ v) ∘ ξ (k + 1) | ℱ k]) ω = 0
    rw [← h1, Function.comp_apply, h2, Pi.zero_apply, map_zero]

/-- The partial sums of real martingale differences form a martingale. -/
theorem martingale [IsFiniteMeasure μ] {ξ : ℕ → Ω → ℝ} (h : IsMartingaleDiff μ ℱ ξ) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun n ↦ (h.measurable_sum fun k hk ↦ (Finset.mem_Icc.1 hk).2).stronglyMeasurable)
    (fun n ↦ (h.memLp_two_sum _).integrable one_le_two) fun n ↦ ?_
  have e : ((fun ω ↦ ∑ k ∈ Finset.Icc 1 (n + 1), ξ k ω) - fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) =
      ξ (n + 1) := by
    funext ω
    rw [Pi.sub_apply, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_sub_cancel_left]
  rw [e]
  exact h.condExp_eq_zero n

/-- The bound in `L¹` of the partial sums. -/
theorem eLpNorm_one_sum_le [IsProbabilityMeasure μ] (h : IsMartingaleDiff μ ℱ ξ)
    (hs : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) (n : ℕ) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) 1 μ ≤
      (Real.toNNReal (1 + ∑' k, ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) : ℝ≥0∞) := by
  have h2 := h.memLp_two_sum (Finset.Icc 1 n)
  have h1 : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) μ := h2.integrable one_le_two
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm h1]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ ω, ‖∑ k ∈ Finset.Icc 1 n, ξ k ω‖ ∂μ
      ≤ ∫ ω, (1 + ‖∑ k ∈ Finset.Icc 1 n, ξ k ω‖ ^ 2) ∂μ := by
        refine integral_mono h1.norm ((integrable_const 1).add
          (h2.integrable_norm_pow two_ne_zero)) fun ω ↦ ?_
        simp only
        nlinarith [sq_nonneg (‖∑ k ∈ Finset.Icc 1 n, ξ k ω‖ - 1)]
    _ = 1 + ∑ k ∈ Finset.range n, ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ := by
        rw [integral_add (integrable_const 1) (h2.integrable_norm_pow two_ne_zero), integral_const,
          probReal_univ, one_smul]
        congr 1
        have h3 := h.integral_norm_sq_sum 0 n
        rw [zero_add] at h3
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) 0 n 1, zero_add,
          ← h3]
        rfl
    _ ≤ 1 + ∑' k, ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ := by
        gcongr
        exact hs.sum_le_tsum _ fun _ _ ↦ integral_nonneg fun _ ↦ by positivity

/-- A martingale `M_n = ξ 1 + ⋯ + ξ n` with `∑ k, 𝔼[‖ξ k‖²] < ∞` converges almost surely. -/
theorem ae_exists_tendsto [IsProbabilityMeasure μ] (h : IsMartingaleDiff μ ℱ ξ)
    (hs : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, ∃ w, Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) atTop (𝓝 w) := by
  set b := stdOrthonormalBasis ℝ E with hb
  have hi : ∀ i, ∀ᵐ ω ∂μ, ∃ w : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ⟪b i, ξ k ω⟫) atTop (𝓝 w) := fun i ↦ by
    have h1 := h.inner_left (b i)
    have h2 : Summable fun k ↦ ∫ ω, ‖⟪b i, ξ (k + 1) ω⟫‖ ^ 2 ∂μ := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity)
        (fun k ↦ ?_) hs
      refine integral_mono ((h1.memLp_two (k + 1)).integrable_norm_pow two_ne_zero)
        ((h.memLp_two (k + 1)).integrable_norm_pow two_ne_zero) fun ω ↦ ?_
      have h3 : ‖⟪b i, ξ (k + 1) ω⟫‖ ≤ ‖ξ (k + 1) ω‖ := by
        have h4 := abs_real_inner_le_norm (b i) (ξ (k + 1) ω)
        rwa [b.norm_eq_one, one_mul] at h4
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    exact h1.martingale.submartingale.exists_ae_tendsto_of_bdd (h1.eLpNorm_one_sum_le h2)
  filter_upwards [ae_all_iff.2 hi] with ω hω
  choose w hw using hω
  refine ⟨∑ i, w i • b i, ?_⟩
  have e : ∀ n, ∑ k ∈ Finset.Icc 1 n, ξ k ω =
      ∑ i, (∑ k ∈ Finset.Icc 1 n, ⟪b i, ξ k ω⟫) • b i := fun n ↦ by
    simp only [← inner_sum]
    exact (b.sum_repr' _).symm
  simp only [e]
  exact tendsto_finsetSum _ fun i _ ↦ (hw i).smul_const (b i)

/-- **`L²` martingale convergence.** Let `M_n = ξ 1 + ⋯ + ξ n` with `∑ k, 𝔼[‖ξ k‖²] < ∞`. There is a
square integrable random vector `W` such that `M_n → W` almost surely, and
`𝔼[‖W - M_n‖²] ≤ ∑ k > n, 𝔼[‖ξ k‖²]` for every `n`. -/
theorem exists_limit [IsProbabilityMeasure μ] (h : IsMartingaleDiff μ ℱ ξ)
    (hs : Summable fun k ↦ ∫ ω, ‖ξ (k + 1) ω‖ ^ 2 ∂μ) :
    ∃ W : Ω → E, Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) atTop (𝓝 (W ω))) ∧
      ∀ n, ∫ ω, ‖W ω - ∑ k ∈ Finset.Icc 1 n, ξ k ω‖ ^ 2 ∂μ ≤
        ∑' k, ∫ ω, ‖ξ (k + n + 1) ω‖ ^ 2 ∂μ := by
  have hmeas : ∀ n, Measurable fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω := fun n ↦
    (h.measurable_sum fun k hk ↦ (Finset.mem_Icc.1 hk).2).mono (ℱ.le n) le_rfl
  obtain ⟨W, hWm, hW⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ (hmeas n).aemeasurable) (h.ae_exists_tendsto hs)
  -- the limit in `L²` and the almost sure limit are equal
  have hY := fun n ↦ h.memLp_two_sum (Finset.Icc 1 n)
  obtain ⟨T, hT2, hT⟩ := h.exists_tendsto_integral_norm_sq hs
  have h1 : TendstoInMeasure μ (fun n ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) atTop W :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas n).aestronglyMeasurable) hW
  have h2 : TendstoInMeasure μ (fun n ω ↦ ∑ k ∈ Finset.Icc 1 n, ξ k ω) atTop T :=
    tendstoInMeasure_of_tendsto_integral_sq hY hT2 hT
  have hWT : W =ᵐ[μ] T := tendstoInMeasure_ae_unique h1 h2
  refine ⟨W, hWm, hT2.ae_eq hWT.symm, hW, fun n ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (integral_norm_sq_sub_le_of_tendsto hY hT2 hT (r := n)
    fun m hm ↦ h.integral_norm_sq_sub_le hs hm)
  refine integral_congr_ae ?_
  filter_upwards [hWT] with ω hω
  rw [hω, norm_sub_rev]

end IsMartingaleDiff

end RWSD
