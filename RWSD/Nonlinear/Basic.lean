module

public import RWSD.Noise
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The walk with the nonlinear drift

We consider the walk of Theorem 1.1 of the manuscript, whose conditional drift is `H(S_n) / n^β` with
`H(s) = ‖s‖^(α-1) s`. This file contains the elementary properties of `H`, the martingale differences
`U_{n+1} = X_{n+1} - H(S_n) / n^β`, and the conditional second moments. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} {X : ℕ → Ω → Vec d}

/-! ### The vector field `H` -/

@[simp]
theorem driftField_zero (α : ℝ) : driftField α (0 : Vec d) = 0 := by
  simp [driftField]

/-- `‖H(s)‖ = ‖s‖^α`. -/
theorem norm_driftField {α : ℝ} (hα : 0 < α) (s : Vec d) : ‖driftField α s‖ = ‖s‖ ^ α := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [driftField_zero, norm_zero, Real.zero_rpow hα.ne']
  · have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [driftField, norm_smul, Real.norm_of_nonneg (by positivity)]
    nth_rw 2 [← Real.rpow_one ‖s‖]
    rw [← Real.rpow_add h0, sub_add_cancel]

/-- `⟪s, H(s)⟫ = ‖s‖^(α+1)`. -/
theorem inner_driftField {α : ℝ} (hα : 0 < α) (s : Vec d) :
    ⟪s, driftField α s⟫ = ‖s‖ ^ (α + 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [inner_zero_left, norm_zero, Real.zero_rpow (by linarith)]
  · have h0 : 0 < ‖s‖ := norm_pos_iff.2 hs
    rw [driftField, inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_two,
      ← Real.rpow_add h0]
    congr 1
    ring

theorem measurable_driftField (α : ℝ) : Measurable (driftField (d := d) α) :=
  (measurable_norm.pow_const _).smul measurable_id

/-- The field `H` is continuous, because `‖H(s)‖ = ‖s‖^α → 0` as `s → 0`. -/
theorem continuous_driftField {α : ℝ} (hα : 0 < α) : Continuous (driftField (d := d) α) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [ContinuousAt, driftField_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_driftField hα]
    have h := (continuous_norm (E := Vec d)).continuousAt (x := 0) |>.rpow_const
      (p := α) (Or.inr hα.le)
    rw [ContinuousAt, norm_zero, Real.zero_rpow hα.ne'] at h
    exact h
  · exact ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.2 hs))).smul
      continuousAt_id

/-- `‖H(s)‖ ≤ 1 + ‖s‖` for `0 < α ≤ 1`. -/
theorem norm_driftField_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (s : Vec d) :
    ‖driftField α s‖ ≤ 1 + ‖s‖ := by
  rw [norm_driftField hα]
  rcases le_total ‖s‖ 1 with h | h
  · linarith [Real.rpow_le_one (norm_nonneg s) h hα.le, norm_nonneg s]
  · calc ‖s‖ ^ α ≤ ‖s‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hα1
      _ ≤ 1 + ‖s‖ := by rw [Real.rpow_one]; linarith

/-! ### The conditional drift -/

/-- The conditional drift `H(S_n) / n^β`; it vanishes for `n = 0`, because `S_0 = 0`. -/
@[expose] noncomputable def nonlinearDrift (α β : ℝ) (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : Vec d :=
  ((n : ℝ) ^ β)⁻¹ • driftField α (walk X n ω)

variable {hX : ∀ n, Measurable (X n)} {α β : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

theorem NonlinearAssumption.isDrift [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    IsDrift μ X hX (nonlinearDrift α β X) := by
  refine IsDrift.of_one_le hm.integral_eq_zero (fun n ↦ ?_) ?_ h.condExp_eq
  · exact Measurable.const_smul (M := ℝ)
      ((measurable_driftField α).comp (measurable_walk_history hX le_rfl)) _
  · funext ω
    simp [nonlinearDrift]

theorem norm_nonlinearDrift (hα : 0 < α) (n : ℕ) (ω : Ω) :
    ‖nonlinearDrift α β X n ω‖ = ((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ α := by
  rw [nonlinearDrift, norm_smul, norm_driftField hα, Real.norm_of_nonneg (by positivity)]

/-! ### Second moments -/

/-- The inner product of two square integrable random vectors is integrable. -/
theorem integrable_inner_of_memLp_two {V W : Ω → Vec d} (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    Integrable (fun ω ↦ ⟪V ω, W ω⟫) μ := by
  refine (hV.norm.integrable_mul hW.norm).mono
    (hV.aestronglyMeasurable.inner hW.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

/-- The walk is square integrable. -/
theorem MomentAssumption.memLp_two_walk [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : MemLp (walk X n) 2 μ := by
  have h : walk X n = fun ω ↦ ∑ k ∈ Finset.Icc 1 n, X k ω := rfl
  rw [h]
  exact memLp_finsetSum _ fun k hk ↦ hm.memLp_two hX (Finset.mem_Icc.1 hk).1

/-- `‖x‖² = ∑ i, x_i x_i`. -/
theorem norm_sq_eq_sum_mul (x : Vec d) : ‖x‖ ^ 2 = ∑ i, x i * x i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- The conditional second moment of a random vector is the sum of those of its coordinates. -/
theorem condExp_norm_sq [IsProbabilityMeasure μ] {V : Ω → Vec d} (hV : MemLp V 2 μ)
    (m : MeasurableSpace Ω) : μ[fun ω ↦ ‖V ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ∑ i, (μ[fun ω ↦ V ω i * V ω i | m]) ω := by
  have h1 : (fun ω ↦ ‖V ω‖ ^ 2) = ∑ i, fun ω ↦ V ω i * V ω i := by
    funext ω
    rw [Finset.sum_apply]
    exact norm_sq_eq_sum_mul _
  have h2 : ∀ i, MemLp (fun ω ↦ V ω i) 2 μ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hV
  rw [h1]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := fun i ω ↦ V ω i * V ω i)
    (fun i _ ↦ (h2 i).integrable_mul (h2 i)) m] with ω h3
  rw [h3, Finset.sum_apply]

/-- `𝔼[‖X_{n+1}‖² | ℱ_n] = tr Sig`. -/
theorem NonlinearAssumption.condExp_norm_sq [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) {n : ℕ} (hn : 1 ≤ n) :
    μ[fun ω ↦ ‖X (n + 1) ω‖ ^ 2 | history X hX n] =ᵐ[μ] fun _ ↦ Sig.trace := by
  filter_upwards [RWSD.condExp_norm_sq (hm.memLp_two hX n.succ_pos) (history X hX n),
    ae_all_iff.2 fun i ↦ h.condExp_mul_eq n hn i i] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-- The conditional covariance matrix of the noise is `Sig - n^(-2β) H(S_n) H(S_n)ᵀ`. -/
theorem NonlinearAssumption.condExp_noise_mul [IsProbabilityMeasure μ]
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) {n : ℕ}
    (hn : 1 ≤ n) (i j : Fin d) :
    μ[fun ω ↦ noise X (nonlinearDrift α β X) (n + 1) ω i *
        noise X (nonlinearDrift α β X) (n + 1) ω j | history X hX n] =ᵐ[μ]
      fun ω ↦ Sig i j - nonlinearDrift α β X n ω i * nonlinearDrift α β X n ω j := by
  filter_upwards [(h.isDrift hm).condExp_noise_mul hm n i j, h.condExp_mul_eq n hn i j]
    with ω h1 h2
  rw [h1, h2]

/-- `𝔼[‖U_{n+1}‖² | ℱ_n] = tr Sig - ‖D_n‖²`. -/
theorem NonlinearAssumption.condExp_norm_noise_sq [IsProbabilityMeasure μ]
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) {n : ℕ}
    (hn : 1 ≤ n) :
    μ[fun ω ↦ ‖noise X (nonlinearDrift α β X) (n + 1) ω‖ ^ 2 | history X hX n] =ᵐ[μ]
      fun ω ↦ Sig.trace - ‖nonlinearDrift α β X n ω‖ ^ 2 := by
  filter_upwards [RWSD.condExp_norm_sq ((h.isDrift hm).memLp_two_noise hm (n + 1))
    (history X hX n), ae_all_iff.2 fun i ↦ h.condExp_noise_mul hm hn i i] with ω h1 h2
  rw [h1, Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_sub_distrib, norm_sq_eq_sum_mul]
  rfl

/-- `𝔼[‖S_{n+1}‖² | ℱ_n] = ‖S_n‖² + 2 ⟪S_n, D_n⟫ + 𝔼[‖X_{n+1}‖² | ℱ_n]`. -/
theorem IsDrift.condExp_norm_walk_sq [IsProbabilityMeasure μ] {D : ℕ → Ω → Vec d}
    (hD : IsDrift μ X hX D) (hm : MomentAssumption μ X) (n : ℕ) :
    μ[fun ω ↦ ‖walk X (n + 1) ω‖ ^ 2 | history X hX n] =ᵐ[μ] fun ω ↦
      ‖walk X n ω‖ ^ 2 + 2 * ⟪walk X n ω, D n ω⟫ +
        (μ[fun ω ↦ ‖X (n + 1) ω‖ ^ 2 | history X hX n]) ω := by
  have hS := hm.memLp_two_walk hX n
  have hX2 := hm.memLp_two hX n.succ_pos
  have hSm : StronglyMeasurable[history X hX n] (walk X n) :=
    (measurable_walk_history hX le_rfl).stronglyMeasurable
  have e : (fun ω ↦ ‖walk X (n + 1) ω‖ ^ 2) =
      ((fun ω ↦ ‖walk X n ω‖ ^ 2) + (2 : ℝ) • fun ω ↦ innerSL ℝ (walk X n ω) (X (n + 1) ω)) +
        fun ω ↦ ‖X (n + 1) ω‖ ^ 2 := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [walk_succ, norm_add_sq_real]
  have i1 : Integrable (fun ω ↦ ‖walk X n ω‖ ^ 2) μ := hS.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ω ↦ innerSL ℝ (walk X n ω) (X (n + 1) ω)) μ := by
    simp only [innerSL_apply_apply]
    exact integrable_inner_of_memLp_two hS hX2
  have i3 : Integrable (fun ω ↦ ‖X (n + 1) ω‖ ^ 2) μ := hX2.integrable_norm_pow two_ne_zero
  have c1 : μ[fun ω ↦ ‖walk X n ω‖ ^ 2 | history X hX n] = fun ω ↦ ‖walk X n ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable ((history X hX).le n) (hSm.norm.pow 2) i1
  have c2 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hSm i2
    (hX2.integrable one_le_two)
  rw [e]
  filter_upwards [condExp_add (i1.add (i2.smul (2 : ℝ))) i3 (history X hX n),
    condExp_add i1 (i2.smul (2 : ℝ)) (history X hX n),
    condExp_smul (2 : ℝ) (fun ω ↦ innerSL ℝ (walk X n ω) (X (n + 1) ω)) (history X hX n),
    c2, hD.condExp_eq n] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, c1, innerSL_apply_apply,
    smul_eq_mul]

/-- For the nonlinear drift, `𝔼[‖S_{n+1}‖² | ℱ_n] = ‖S_n‖² + 2 ‖S_n‖^(α+1) / n^β + tr Sig`. -/
theorem NonlinearAssumption.condExp_norm_walk_sq [IsProbabilityMeasure μ] (hα : 0 < α)
    (hm : MomentAssumption μ X) (h : NonlinearAssumption μ (history X hX) X α β Sig) {n : ℕ}
    (hn : 1 ≤ n) :
    μ[fun ω ↦ ‖walk X (n + 1) ω‖ ^ 2 | history X hX n] =ᵐ[μ] fun ω ↦
      ‖walk X n ω‖ ^ 2 + 2 * (((n : ℝ) ^ β)⁻¹ * ‖walk X n ω‖ ^ (α + 1)) + Sig.trace := by
  filter_upwards [(h.isDrift hm).condExp_norm_walk_sq hm n, h.condExp_norm_sq hm hn]
    with ω h1 h2
  rw [h1, h2, nonlinearDrift, inner_smul_right, inner_driftField hα]

end RWSD
