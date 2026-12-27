module

public import RWSD.Noise
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Probability.Process.Adapted

/-! # Truncation of the noise

Let `f` be a square integrable random vector with `𝔼[f | m] = 0`, and let `R > 0`. We split
`f = f 1{‖f‖ ≤ R} + f 1{‖f‖ > R}` and recentre the first part. The truncated vector

`g = f 1{‖f‖ ≤ R} - 𝔼[f 1{‖f‖ ≤ R} | m]`

is bounded by `2 R`, satisfies `𝔼[g | m] = 0`, and its conditional second moment differs from the
one of `f` by at most `2 𝔼[‖f‖² 1{‖f‖ > R} | m]`.

For a sequence `(ε_k)` that is bounded in `L^p` for some `p > 2` and the levels `R = √k` the series
`∑_k 𝔼[‖ε_k‖² 1{‖ε_k‖ > √k} | ℱ_{k-1}] / k` converges almost surely, and almost surely
`‖ε_k‖ ≤ √k` for all large `k`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace RWSD.NonConvergence

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-! ### The two parts of a vector -/

/-- The part `f 1{‖f‖ ≤ R}` of the random vector `f` below the level `R`. -/
noncomputable def truncate (R : ℝ) (f : Ω → Vec d) : Ω → Vec d :=
  {ω | ‖f ω‖ ≤ R}.indicator f

/-- The part `f 1{‖f‖ > R}` of the random vector `f` above the level `R`. -/
noncomputable def excess (R : ℝ) (f : Ω → Vec d) : Ω → Vec d :=
  {ω | R < ‖f ω‖}.indicator f

/-- The truncated and recentred vector `f 1{‖f‖ ≤ R} - 𝔼[f 1{‖f‖ ≤ R} | m]`. -/
noncomputable def centredTruncation {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : MeasurableSpace Ω) (R : ℝ) (f : Ω → Vec d) : Ω → Vec d :=
  fun ω ↦ truncate R f ω - (μ[truncate R f | m]) ω

section Pointwise

variable {R : ℝ} {f : Ω → Vec d} {ω : Ω}

theorem truncate_of_le (h : ‖f ω‖ ≤ R) : truncate R f ω = f ω :=
  Set.indicator_of_mem (s := {ω | ‖f ω‖ ≤ R}) h f

theorem truncate_of_lt (h : R < ‖f ω‖) : truncate R f ω = 0 :=
  Set.indicator_of_notMem (s := {ω | ‖f ω‖ ≤ R}) (not_le.2 h) f

theorem excess_of_le (h : ‖f ω‖ ≤ R) : excess R f ω = 0 :=
  Set.indicator_of_notMem (s := {ω | R < ‖f ω‖}) (not_lt.2 h) f

theorem excess_of_lt (h : R < ‖f ω‖) : excess R f ω = f ω :=
  Set.indicator_of_mem (s := {ω | R < ‖f ω‖}) h f

theorem truncate_eq_sub (R : ℝ) (f : Ω → Vec d) : truncate R f = f - excess R f := by
  funext ω
  rcases le_or_gt ‖f ω‖ R with h | h
  · simp [truncate_of_le h, excess_of_le h]
  · simp [truncate_of_lt h, excess_of_lt h]

theorem norm_truncate_le (hR : 0 ≤ R) (f : Ω → Vec d) (ω : Ω) : ‖truncate R f ω‖ ≤ R := by
  rcases le_or_gt ‖f ω‖ R with h | h
  · rwa [truncate_of_le h]
  · rwa [truncate_of_lt h, norm_zero]

theorem norm_truncate_sq (R : ℝ) (f : Ω → Vec d) (ω : Ω) :
    ‖truncate R f ω‖ ^ 2 = ‖f ω‖ ^ 2 - ‖excess R f ω‖ ^ 2 := by
  rcases le_or_gt ‖f ω‖ R with h | h
  · simp [truncate_of_le h, excess_of_le h]
  · simp [truncate_of_lt h, excess_of_lt h]

theorem norm_excess_le (R : ℝ) (f : Ω → Vec d) (ω : Ω) : ‖excess R f ω‖ ≤ ‖f ω‖ := by
  rcases le_or_gt ‖f ω‖ R with h | h
  · simp [excess_of_le h]
  · rw [excess_of_lt h]

theorem mul_norm_excess_le (R : ℝ) (f : Ω → Vec d) (ω : Ω) :
    R * ‖excess R f ω‖ ≤ ‖excess R f ω‖ ^ 2 := by
  rcases le_or_gt ‖f ω‖ R with h | h
  · simp [excess_of_le h]
  · rw [excess_of_lt h, sq]
    gcongr

theorem norm_excess_sq (R : ℝ) (f : Ω → Vec d) (ω : Ω) :
    ‖excess R f ω‖ ^ 2 = {ω | R < ‖f ω‖}.indicator (fun ω ↦ ‖f ω‖ ^ 2) ω := by
  rcases le_or_gt ‖f ω‖ R with h | h
  · rw [excess_of_le h, Set.indicator_of_notMem (s := {ω | R < ‖f ω‖}) (not_lt.2 h)]
    simp
  · rw [excess_of_lt h, Set.indicator_of_mem (s := {ω | R < ‖f ω‖}) h]

theorem measurable_truncate (R : ℝ) (hf : Measurable f) : Measurable (truncate R f) :=
  hf.indicator (measurableSet_le hf.norm measurable_const)

theorem measurable_excess (R : ℝ) (hf : Measurable f) : Measurable (excess R f) :=
  hf.indicator (measurableSet_lt measurable_const hf.norm)

theorem memLp_excess (R : ℝ) (hfm : Measurable f) (hf : MemLp f 2 μ) : MemLp (excess R f) 2 μ :=
  hf.mono (measurable_excess R hfm).aestronglyMeasurable (Eventually.of_forall (norm_excess_le R f))

end Pointwise

/-! ### Conditional moments of the truncated vector -/

section CondExp

variable {R : ℝ} {f : Ω → Vec d}

theorem memLp_truncate [IsFiniteMeasure μ] (hR : 0 ≤ R) (hfm : Measurable f) (q : ℝ≥0∞) :
    MemLp (truncate R f) q μ :=
  MemLp.of_bound (measurable_truncate R hfm).aestronglyMeasurable R
    (Eventually.of_forall (norm_truncate_le hR f))

theorem norm_condExp_truncate_le (hR : 0 ≤ R) (f : Ω → Vec d) :
    ∀ᵐ ω ∂μ, ‖(μ[truncate R f | m]) ω‖ ≤ R :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall (norm_truncate_le hR f))

/-- The truncated vector is bounded by `2 R`. -/
theorem norm_centredTruncation_le (hR : 0 ≤ R) (f : Ω → Vec d) :
    ∀ᵐ ω ∂μ, ‖centredTruncation μ m R f ω‖ ≤ 2 * R := by
  filter_upwards [norm_condExp_truncate_le (m := m) (μ := μ) hR f] with ω hω
  calc ‖centredTruncation μ m R f ω‖
      ≤ ‖truncate R f ω‖ + ‖(μ[truncate R f | m]) ω‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (norm_truncate_le hR f ω) hω
    _ = 2 * R := by ring

variable [IsFiniteMeasure μ]

/-- The truncated vector is centred conditionally on `m`. -/
theorem condExp_centredTruncation (hm : m ≤ m0) (hR : 0 ≤ R) (hfm : Measurable f) :
    μ[centredTruncation μ m R f | m] =ᵐ[μ] 0 := by
  have h1 : Integrable (truncate R f) μ := (memLp_truncate hR hfm 1).integrable le_rfl
  have h2 : μ[μ[truncate R f | m] | m] = μ[truncate R f | m] :=
    condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condExp_sub h1 (integrable_condExp (m := m) (f := truncate R f)) m] with ω hω
  change (μ[truncate R f - μ[truncate R f | m] | m]) ω = 0
  rw [hω, Pi.sub_apply, h2, sub_self]

/-- If `𝔼[f | m] = 0`, then `R ‖𝔼[f 1{‖f‖ ≤ R} | m]‖ ≤ 𝔼[‖f‖² 1{‖f‖ > R} | m]`. -/
theorem mul_norm_condExp_truncate_le (hR : 0 ≤ R) (hfm : Measurable f) (hf : MemLp f 2 μ)
    (h0 : μ[f | m] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, R * ‖(μ[truncate R f | m]) ω‖ ≤ (μ[fun ω ↦ ‖excess R f ω‖ ^ 2 | m]) ω := by
  have he : MemLp (excess R f) 2 μ := memLp_excess R hfm hf
  have h1 : Integrable (excess R f) μ := he.integrable one_le_two
  have h2 : Integrable (R • fun ω ↦ ‖excess R f ω‖) μ := h1.norm.smul R
  have h3 : Integrable (fun ω ↦ ‖excess R f ω‖ ^ 2) μ := he.integrable_norm_pow two_ne_zero
  have h4 : R • (fun ω ↦ ‖excess R f ω‖) ≤ᵐ[μ] fun ω ↦ ‖excess R f ω‖ ^ 2 :=
    Eventually.of_forall (mul_norm_excess_le R f)
  rw [truncate_eq_sub]
  filter_upwards [condExp_sub (hf.integrable one_le_two) h1 m, h0, norm_condExp_le (m := m)
    (μ := μ) (excess R f), condExp_smul (μ := μ) R (fun ω ↦ ‖excess R f ω‖) m,
    condExp_mono (m := m) h2 h3 h4] with ω e1 e2 e3 e4 e5
  rw [e1, Pi.sub_apply, e2, Pi.zero_apply, zero_sub, norm_neg]
  rw [e4, Pi.smul_apply, smul_eq_mul] at e5
  exact (mul_le_mul_of_nonneg_left e3 hR).trans e5

/-- The conditional second moment of the truncated vector is
`𝔼[‖f‖² | m] - 𝔼[‖f‖² 1{‖f‖ > R} | m] - ‖𝔼[f 1{‖f‖ ≤ R} | m]‖²`. -/
theorem condExp_norm_centredTruncation_sq (hm : m ≤ m0) (hR : 0 ≤ R) (hfm : Measurable f)
    (hf : MemLp f 2 μ) :
    μ[fun ω ↦ ‖centredTruncation μ m R f ω‖ ^ 2 | m] =ᵐ[μ] fun ω ↦
      (μ[fun ω ↦ ‖f ω‖ ^ 2 | m]) ω - (μ[fun ω ↦ ‖excess R f ω‖ ^ 2 | m]) ω
        - ‖(μ[truncate R f | m]) ω‖ ^ 2 := by
  set M : Ω → Vec d := μ[truncate R f | m]
  have hMm : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  have hMb : ∀ᵐ ω ∂μ, ‖M ω‖ ≤ R := norm_condExp_truncate_le hR f
  have hM2 : MemLp M 2 μ := MemLp.of_bound (hMm.mono hm).aestronglyMeasurable R hMb
  have ht : MemLp (truncate R f) 2 μ := memLp_truncate hR hfm 2
  have i1 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω ↦ ‖excess R f ω‖ ^ 2) μ :=
    (memLp_excess R hfm hf).integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun ω ↦ ⟪M ω, truncate R f ω⟫) μ := by
    refine Integrable.of_bound ((hMm.mono hm).inner
      (measurable_truncate R hfm).stronglyMeasurable).aestronglyMeasurable (R * R) ?_
    filter_upwards [hMb] with ω hω
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hω (norm_truncate_le hR f ω) (norm_nonneg _) hR)
  have i4 : Integrable (fun ω ↦ ‖M ω‖ ^ 2) μ := hM2.integrable_norm_pow two_ne_zero
  have e : (fun ω ↦ ‖centredTruncation μ m R f ω‖ ^ 2) =
      ((fun ω ↦ ‖f ω‖ ^ 2) - fun ω ↦ ‖excess R f ω‖ ^ 2)
        - ((2 : ℝ) • (fun ω ↦ ⟪M ω, truncate R f ω⟫) - fun ω ↦ ‖M ω‖ ^ 2) := by
    funext ω
    change ‖truncate R f ω - M ω‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_truncate_sq, real_inner_comm]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have c4 : μ[fun ω ↦ ‖M ω‖ ^ 2 | m] = fun ω ↦ ‖M ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hMm.norm.pow 2) i4
  rw [e]
  filter_upwards [condExp_sub (i1.sub i2) ((i3.smul (2 : ℝ)).sub i4) m, condExp_sub i1 i2 m,
    condExp_sub (i3.smul (2 : ℝ)) i4 m,
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪M ω, truncate R f ω⟫) m,
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hMm i3
      (ht.integrable one_le_two)] with ω a1 a2 a3 a4 a5
  have a6 : (μ[fun ω ↦ ⟪M ω, truncate R f ω⟫ | m]) ω = ‖M ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact a5
  rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.sub_apply, a4, Pi.smul_apply, a6, c4, smul_eq_mul]
  ring

/-- Truncation does not increase the conditional second moment. -/
theorem condExp_norm_centredTruncation_sq_le (hm : m ≤ m0) (hR : 0 ≤ R) (hfm : Measurable f)
    (hf : MemLp f 2 μ) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖centredTruncation μ m R f ω‖ ^ 2 | m]) ω ≤
      (μ[fun ω ↦ ‖f ω‖ ^ 2 | m]) ω := by
  have h : 0 ≤ᵐ[μ] fun ω ↦ ‖excess R f ω‖ ^ 2 := Eventually.of_forall fun ω ↦ by positivity
  filter_upwards [condExp_norm_centredTruncation_sq hm hR hfm hf, condExp_nonneg (m := m) h]
    with ω h1 h2
  rw [Pi.zero_apply] at h2
  rw [h1]
  linarith [sq_nonneg ‖(μ[truncate R f | m]) ω‖]

/-- If `𝔼[f | m] = 0`, then the truncation decreases the conditional second moment by at most
`2 𝔼[‖f‖² 1{‖f‖ > R} | m]`. -/
theorem condExp_norm_sq_sub_le (hm : m ≤ m0) (hR : 0 ≤ R) (hfm : Measurable f) (hf : MemLp f 2 μ)
    (h0 : μ[f | m] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖f ω‖ ^ 2 | m]) ω
        - (μ[fun ω ↦ ‖centredTruncation μ m R f ω‖ ^ 2 | m]) ω ≤
      2 * (μ[fun ω ↦ ‖excess R f ω‖ ^ 2 | m]) ω := by
  filter_upwards [condExp_norm_centredTruncation_sq hm hR hfm hf,
    mul_norm_condExp_truncate_le hR hfm hf h0, norm_condExp_truncate_le (m := m) (μ := μ) hR f]
    with ω h1 h2 h3
  rw [h1]
  nlinarith [norm_nonneg ((μ[truncate R f | m]) ω)]

end CondExp

/-! ### Summability of the tails -/

/-- A series of random variables with summable means of the absolute values converges almost
surely. -/
theorem ae_summable_of_integral_abs_le {g : ℕ → Ω → ℝ} {u : ℕ → ℝ} (hg : ∀ k, Integrable (g k) μ)
    (hu : Summable u) (h : ∀ k, ∫ ω, |g k ω| ∂μ ≤ u k) : ∀ᵐ ω ∂μ, Summable fun k ↦ g k ω := by
  have h1 : ∑' k, eLpNorm (g k) 1 μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hu.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k ↦ ?_)
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hg k)]
    exact ENNReal.ofReal_le_ofReal (h k)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl
    (fun k ↦ (hg k).aestronglyMeasurable) h1] with ω hω using hω.of_norm

/-- The moment assumption `sup_{n ≥ 1} 𝔼[‖ε_n‖^p] < ∞`, where `p > 2`, in terms of integrals. -/
theorem exists_integral_rpow_le [IsFiniteMeasure μ] {ε : ℕ → Ω → Vec d} {p : ℝ}
    (hε : ∀ n, Measurable (ε n)) (hp : 2 < p) (h : (⨆ n ≥ 1, ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ) < ∞) :
    ∃ K : ℝ, ∀ n ≥ 1, MemLp (ε n) 2 μ ∧ Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ ∧
      ∫ ω, ‖ε n ω‖ ^ p ∂μ ≤ K := by
  have hp0 : 0 < p := by linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨(⨆ n ≥ 1, ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ).toReal, fun n hn ↦ ?_⟩
  have hle : ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ ≤ ⨆ n ≥ 1, ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ :=
    le_iSup₂_of_le (f := fun n (_ : n ≥ 1) ↦ ∫⁻ ω, ‖ε n ω‖ₑ ^ p ∂μ) n hn le_rfl
  have hmem : MemLp (ε n) (ENNReal.ofReal p) μ := by
    refine ⟨(hε n).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
      hpt]
    exact hle.trans_lt h
  have hint : Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ := by
    simpa only [hpt] using hmem.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
  refine ⟨hmem.mono_exponent ?_, hint, ?_⟩
  · rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ by positivity)
      hint.aestronglyMeasurable]
    refine ENNReal.toReal_mono h.ne ((lintegral_congr fun ω ↦ ?_).trans_le hle)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

section Tails

variable {ε : ℕ → Ω → Vec d} {p K : ℝ}

/-- The numbers `(k+1)^(-1) (√(k+1))^(2-p) K` are summable for `p > 2`. -/
private theorem summable_tail_bound (hp : 2 < p) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * (√((k : ℝ) + 1) ^ (2 - p) * K) := by
  have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(p / 2)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -(p / 2) < -1 by linarith))
    simpa using this
  refine (h1.mul_right K).congr fun k ↦ ?_
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2.le, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add h2]
  congr 2
  ring

private theorem integral_norm_excess_sq_le (hp : 2 < p)
    (h : ∀ n ≥ 1, Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ ∧ ∫ ω, ‖ε n ω‖ ^ p ∂μ ≤ K) (k : ℕ) :
    ∫ ω, ‖excess (√((k : ℝ) + 1)) (ε (k + 1)) ω‖ ^ 2 ∂μ ≤ √((k : ℝ) + 1) ^ (2 - p) * K := by
  simp_rw [norm_excess_sq]
  exact integral_indicator_sq_le hp (h (k + 1) (by omega)).1 (h (k + 1) (by omega)).2
    (by positivity)

/-- The conditional tail `τ_{k+1} = 𝔼[‖ε_{k+1}‖² 1{‖ε_{k+1}‖ > √(k+1)} | ℱ_k]`. -/
noncomputable def condTail (μ : Measure Ω) (ℱ : Filtration ℕ m0) (ε : ℕ → Ω → Vec d) (k : ℕ) :
    Ω → ℝ :=
  μ[fun ω ↦ ‖excess (√((k : ℝ) + 1)) (ε (k + 1)) ω‖ ^ 2 | ℱ k]

theorem condTail_nonneg {ℱ : Filtration ℕ m0} (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ condTail μ ℱ ε k ω :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ by positivity)

/-- The series `∑_k τ_k / k` converges almost surely. -/
theorem ae_summable_condTail [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} (hp : 2 < p)
    (h : ∀ n ≥ 1, Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ ∧ ∫ ω, ‖ε n ω‖ ^ p ∂μ ≤ K) :
    ∀ᵐ ω ∂μ, Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * condTail μ ℱ ε k ω := by
  refine ae_summable_of_integral_abs_le (fun k ↦ integrable_condExp.const_mul _)
    (summable_tail_bound (K := K) hp) fun k ↦ ?_
  have h1 : (fun ω ↦ |((k : ℝ) + 1)⁻¹ * condTail μ ℱ ε k ω|) =ᵐ[μ]
      fun ω ↦ ((k : ℝ) + 1)⁻¹ * condTail μ ℱ ε k ω := by
    filter_upwards [condTail_nonneg (ε := ε) (ℱ := ℱ) k] with ω hω
    exact abs_of_nonneg (by positivity)
  rw [integral_congr_ae h1, integral_const_mul, condTail, integral_condExp (ℱ.le k)]
  gcongr
  exact integral_norm_excess_sq_le hp h k

/-- Almost surely `‖ε_k‖ ≤ √k` for all large `k`. Since
`ℙ(‖ε_k‖ > √k) ≤ k⁻¹ 𝔼[‖ε_k‖² 1{‖ε_k‖ > √k}]`, this follows from the Borel-Cantelli lemma. -/
theorem ae_eventually_norm_le_sqrt [IsFiniteMeasure μ] (hε : ∀ n, Measurable (ε n))
    (hε2 : ∀ n ≥ 1, MemLp (ε n) 2 μ) (hp : 2 < p)
    (h : ∀ n ≥ 1, Integrable (fun ω ↦ ‖ε n ω‖ ^ p) μ ∧ ∫ ω, ‖ε n ω‖ ^ p ∂μ ≤ K) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ‖ε (k + 1) ω‖ ≤ √((k : ℝ) + 1) := by
  have h1 : ∀ k : ℕ, μ {ω | √((k : ℝ) + 1) < ‖ε (k + 1) ω‖} ≤
      ENNReal.ofReal (((k : ℝ) + 1)⁻¹ * (√((k : ℝ) + 1) ^ (2 - p) * K)) := fun k ↦ by
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω ↦ sq_nonneg ‖excess (√((k : ℝ) + 1)) (ε (k + 1)) ω‖)
      ((memLp_excess _ (hε _) (hε2 _ (by omega))).integrable_norm_pow two_ne_zero) ((k : ℝ) + 1)
    have h3 : {ω | √((k : ℝ) + 1) < ‖ε (k + 1) ω‖} ⊆
        {ω | (k : ℝ) + 1 ≤ ‖excess (√((k : ℝ) + 1)) (ε (k + 1)) ω‖ ^ 2} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, excess_of_lt hω]
      calc (k : ℝ) + 1 = √((k : ℝ) + 1) ^ 2 := (Real.sq_sqrt hk0.le).symm
        _ ≤ ‖ε (k + 1) ω‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt hω) 2
    refine (measure_mono h3).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_inv_mul_iff₀ hk0]
    exact h2.trans (integral_norm_excess_sq_le hp h k)
  have h2 : ∑' k : ℕ, μ {ω | √((k : ℝ) + 1) < ‖ε (k + 1) ω‖} ≠ ∞ :=
    ne_top_of_le_ne_top (summable_tail_bound (K := K) hp).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum h1)
  filter_upwards [ae_eventually_notMem h2] with ω hω
  filter_upwards [hω] with k hk
  exact not_lt.1 hk

end Tails

/-! ### The truncated noise -/

section Noise

/-- The truncated noise `ε̂_{k+1}`: the vector `ε_{k+1}` is truncated at the level `√(k+1)` and
recentred conditionally on `ℱ_k`. -/
noncomputable def truncatedNoise (μ : Measure Ω) (ℱ : Filtration ℕ m0) (ε : ℕ → Ω → Vec d)
    (k : ℕ) : Ω → Vec d :=
  centredTruncation μ (ℱ k) (√((k : ℝ) + 1)) (ε (k + 1))

variable {ℱ : Filtration ℕ m0} {ε : ℕ → Ω → Vec d}

theorem measurable_truncatedNoise (hε : Adapted ℱ ε) (k : ℕ) :
    Measurable[ℱ (k + 1)] (truncatedNoise μ ℱ ε k) :=
  (measurable_truncate _ (hε (k + 1))).sub
    (stronglyMeasurable_condExp.measurable.mono (ℱ.mono k.le_succ) le_rfl)

theorem norm_truncatedNoise_le (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖truncatedNoise μ ℱ ε k ω‖ ≤ 2 * √((k : ℝ) + 1) :=
  norm_centredTruncation_le (Real.sqrt_nonneg _) _

variable [IsFiniteMeasure μ]

theorem condExp_truncatedNoise (hε : Adapted ℱ ε) (k : ℕ) :
    μ[truncatedNoise μ ℱ ε k | ℱ k] =ᵐ[μ] 0 :=
  condExp_centredTruncation (ℱ.le k) (Real.sqrt_nonneg _) hε.measurable

/-- The conditional second moment of `ε̂_{k+1}` is at most the one of `ε_{k+1}`, and the difference
is at most `2 τ_{k+1}`. -/
theorem condExp_norm_truncatedNoise_sq (hε : Adapted ℱ ε) {k : ℕ} (hε2 : MemLp (ε (k + 1)) 2 μ)
    (hcond : μ[ε (k + 1) | ℱ k] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖truncatedNoise μ ℱ ε k ω‖ ^ 2 | ℱ k]) ω ≤
        (μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω ∧
      (μ[fun ω ↦ ‖ε (k + 1) ω‖ ^ 2 | ℱ k]) ω - 2 * condTail μ ℱ ε k ω ≤
        (μ[fun ω ↦ ‖truncatedNoise μ ℱ ε k ω‖ ^ 2 | ℱ k]) ω := by
  filter_upwards [condExp_norm_centredTruncation_sq_le (ℱ.le k) (Real.sqrt_nonneg ((k : ℝ) + 1))
      hε.measurable hε2,
    condExp_norm_sq_sub_le (ℱ.le k) (Real.sqrt_nonneg ((k : ℝ) + 1)) hε.measurable hε2 hcond]
    with ω h1 h2
  refine ⟨h1, ?_⟩
  change _ - 2 * (μ[fun ω ↦ ‖excess (√((k : ℝ) + 1)) (ε (k + 1)) ω‖ ^ 2 | ℱ k]) ω ≤
    (μ[fun ω ↦ ‖centredTruncation μ (ℱ k) (√((k : ℝ) + 1)) (ε (k + 1)) ω‖ ^ 2 | ℱ k]) ω
  linarith

/-- On the event `‖ε_{k+1}‖ ≤ √(k+1)` we have `‖ε_{k+1} - ε̂_{k+1}‖ ≤ τ_{k+1} / √(k+1)`. -/
theorem sqrt_mul_norm_sub_truncatedNoise_le (hε : Adapted ℱ ε) {k : ℕ}
    (hε2 : MemLp (ε (k + 1)) 2 μ) (hcond : μ[ε (k + 1) | ℱ k] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, ‖ε (k + 1) ω‖ ≤ √((k : ℝ) + 1) →
      √((k : ℝ) + 1) * ‖ε (k + 1) ω - truncatedNoise μ ℱ ε k ω‖ ≤ condTail μ ℱ ε k ω := by
  filter_upwards [mul_norm_condExp_truncate_le (Real.sqrt_nonneg ((k : ℝ) + 1)) hε.measurable hε2
    hcond] with ω h1 h2
  rwa [truncatedNoise, centredTruncation, truncate_of_le h2, sub_sub_cancel]

end Noise

end RWSD.NonConvergence
