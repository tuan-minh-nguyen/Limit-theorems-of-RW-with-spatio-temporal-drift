module

public import RWSD.Probability.MartingaleL2
public import RWSD.SDE.EulerConvergence
public import RWSD.SDE.EulerMoments
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ConditionalExpectation

/-! # Dynkin's formula for the squared norm

Let `(X, B)` be a weak solution of `dX_t = b(X_t) dt + Sig^(1/2) dB_t`, where the drift `b` is
continuous and `‖b(x)‖ ≤ 1 + 2 ‖x‖`, and let `X_0` be square integrable. For `V(x) = ‖x‖²` the
generator of the equation gives `ℒ V(x) = 2 ⟪x, b(x)⟫ + tr(Sig)`. We prove Dynkin's formula

`𝔼[e^(ct) V(X_t)] = 𝔼[V(X_0)] + ∫_0^t e^(cs) 𝔼[ℒ V(X_s) + c V(X_s)] ds`

for every real number `c`; see `IsWeakSolution.exp_mul_integral_norm_sq`. This is the first line of
equation (119) of the manuscript. There the process is stopped when it leaves a ball, and the radius
of the ball tends to infinity afterwards. Here we show first that the second moments are bounded on
bounded time intervals; then the formula holds without stopping.

Since the noise is additive, no stochastic integral is needed. Let `N_t = Sig^(1/2) B_t`. Then
`Y_t = X_t - N_t = X_0 + ∫_0^t b(X_s) ds` is continuously differentiable in `t`, so that
`e^(ct) ‖Y_t‖²` and `e^(ct) Y_t` are integrals over `[0, t]`, and `𝔼⟪V_s, N_t⟫ = 𝔼⟪V_s, N_s⟫` if
`V_s` depends only on the past at the time `s ≤ t`.

For the drift `F(x) = -x/2 + ‖x‖^(α-1) x` the inequality `ℒ V ≤ -c₀ V + d₀`, which is the estimate
after equation (13), yields the geometric drift condition, equation (120): see
`IsWeakSolution.integral_norm_sq_le`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X B : ℝ≥0 → Ω → Vec d} {b : Vec d → Vec d} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### The noise -/

section Noise

theorem IsBrownianMotion.measurable' (hB : IsBrownianMotion P ℱ B) (t : ℝ≥0) : Measurable (B t) :=
  (hB.measurable t).mono (ℱ.le t) le_rfl

variable (hB : IsBrownianMotion P ℱ B) (hSig : Sig.PosSemidef)

include hB hSig

/-- `𝔼[‖N_t - N_s‖²] = (t - s) tr(Sig)` for the noise `N_t = Sig^(1/2) B_t`. -/
theorem IsBrownianMotion.memLp_two_noise {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω)) 2 P ∧
      ∫ ω, ‖mulVec (sqrtMatrix Sig) (B t ω - B s ω)‖ ^ 2 ∂P = (t - s) * Sig.trace := by
  have hr : (0 : ℝ) ≤ t - s := sub_nonneg.2 (by exact_mod_cast hst)
  have hm : Measurable fun ω ↦ B t ω - B s ω := (hB.measurable' t).sub (hB.measurable' s)
  have hσ : Measurable (mulVec (sqrtMatrix Sig)) := measurable_mulVec _
  have h1 : P.map (fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω)) =
      (multivariateGaussian 0 Sig).map fun w : Vec d ↦ √((t : ℝ) - s) • w := by
    rw [← map_mulVec_sqrtMatrix_smul_one Sig hr, ← hB.map_sub s t hst, Measure.map_map hσ hm]
    rfl
  have h2 : MemLp (fun w : Vec d ↦ √((t : ℝ) - s) • w) 2 (multivariateGaussian 0 Sig) :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : Vec d) Sig)).const_smul √((t : ℝ) - s)
  have hms : Measurable fun w : Vec d ↦ √((t : ℝ) - s) • w := by fun_prop
  refine ⟨?_, ?_⟩
  · have h3 : MemLp id 2 (P.map fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω)) := by
      rw [h1, memLp_map_measure_iff aestronglyMeasurable_id hms.aemeasurable]
      exact h2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hσ.comp hm).aemeasurable).1 h3
  · have h3 : ∫ ω, ‖mulVec (sqrtMatrix Sig) (B t ω - B s ω)‖ ^ 2 ∂P =
        ∫ x, ‖x‖ ^ 2 ∂(P.map fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω)) :=
      (integral_map (f := fun x : Vec d ↦ ‖x‖ ^ 2) (hσ.comp hm).aemeasurable (by fun_prop)).symm
    rw [h3, h1, integral_map hms.aemeasurable (by fun_prop)]
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
    rw [integral_const_mul, integral_norm_sq_multivariateGaussian hSig]

/-- The increments of the noise are orthogonal to the past. -/
theorem IsBrownianMotion.integral_inner_noise [IsProbabilityMeasure P] {s t : ℝ≥0} (hst : s ≤ t)
    {V : Ω → Vec d} (hV : Measurable[ℱ s] V) (hV2 : MemLp V 2 P) :
    ∫ ω, ⟪V ω, mulVec (sqrtMatrix Sig) (B t ω - B s ω)⟫ ∂P = 0 := by
  obtain ⟨h1, -⟩ := hB.memLp_two_noise hSig hst
  have hm : Measurable fun ω ↦ B t ω - B s ω := (hB.measurable' t).sub (hB.measurable' s)
  have hσ : Measurable (mulVec (sqrtMatrix Sig)) := measurable_mulVec _
  refine integral_inner_eq_zero (ℱ.le s) hV.stronglyMeasurable hV2 h1 ?_
  -- the increment is independent of the past, and its mean is zero
  have h2 : Indep (MeasurableSpace.comap (fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω))
      inferInstance) (ℱ s) P := by
    refine indep_of_indep_of_le_left (hB.indep_sub s t hst) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨mulVec (sqrtMatrix Sig) ⁻¹' u, hσ hu, rfl⟩
  have h3 := condExp_indep_eq (hσ.comp hm).comap_le (ℱ.le s)
    (comap_measurable (fun ω ↦ mulVec (sqrtMatrix Sig) (B t ω - B s ω))).stronglyMeasurable h2
  have h4 : ∫ ω, mulVec (sqrtMatrix Sig) (B t ω - B s ω) ∂P = 0 := by
    have hi : Integrable (fun ω ↦ B t ω - B s ω) P := by
      have h5 : Integrable id (P.map fun ω ↦ B t ω - B s ω) := by
        rw [hB.map_sub s t hst]
        exact IsGaussian.integrable_id
      exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).1 h5
    have h5 : ∫ ω, (B t ω - B s ω) ∂P = 0 := by
      have h6 : ∫ ω, (B t ω - B s ω) ∂P = ∫ x, x ∂(P.map fun ω ↦ B t ω - B s ω) :=
        (integral_map hm.aemeasurable aestronglyMeasurable_id).symm
      rw [h6, hB.map_sub s t hst, integral_id_multivariateGaussian]
    have h6 := (mulVecCLM (sqrtMatrix Sig)).integral_comp_comm hi
    refine h6.trans ?_
    rw [h5, map_zero]
  filter_upwards [h3] with ω hω
  refine hω.trans ?_
  rw [h4, Pi.zero_apply]

end Noise

/-! ### Integrals over time -/

/-- If `f` is jointly measurable and `𝔼|f(s, ·)| ≤ M` for all `s ∈ [0, T]`, then `f` is integrable
on `[0, T] × Ω`. -/
theorem integrable_uncurry_of_integral_abs_le [IsProbabilityMeasure P] {f : ℝ → Ω → ℝ} {T M : ℝ}
    (hT : 0 ≤ T) (hf : Measurable (Function.uncurry f)) (hi : ∀ s ∈ Set.Icc 0 T, Integrable (f s) P)
    (hM : ∀ s ∈ Set.Icc 0 T, ∫ ω, |f s ω| ∂P ≤ M) :
    Integrable (Function.uncurry f) ((volume.restrict (Set.uIoc 0 T)).prod P) := by
  have hmem : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 T)), s ∈ Set.Icc 0 T := by
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
    rw [Set.uIoc_of_le hT] at hs
    exact ⟨hs.1.le, hs.2⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le hT, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨hmem.mono fun s hs ↦ hi s hs, ?_⟩
  refine Integrable.of_bound (C := M) ?_ (hmem.mono fun s hs ↦ ?_)
  · exact (hf.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hM s hs

/-- `(∫_0^T g)² ≤ T ∫_0^T g²`. -/
theorem sq_intervalIntegral_le_mul {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    (∫ u in (0 : ℝ)..T, g u) ^ 2 ≤ T * ∫ u in (0 : ℝ)..T, g u ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  set c : ℝ := (∫ u in (0 : ℝ)..T, g u) / T with hc
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..T, (g u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun u _ ↦ sq_nonneg _
  have i1 : IntervalIntegrable (fun u ↦ g u ^ 2) volume 0 T := (hg.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u ↦ 2 * c * g u) volume 0 T :=
    (hg.const_mul _).intervalIntegrable _ _
  have h2 : ∫ u in (0 : ℝ)..T, (g u - c) ^ 2 =
      (∫ u in (0 : ℝ)..T, g u ^ 2) - 2 * c * (∫ u in (0 : ℝ)..T, g u) + T * c ^ 2 := by
    have h3 (u : ℝ) : (g u - c) ^ 2 = g u ^ 2 - 2 * c * g u + c ^ 2 := by ring
    simp_rw [h3]
    rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul]
    simp
  have h3 : ∫ u in (0 : ℝ)..T, g u = c * T := by rw [hc, div_mul_cancel₀ _ hT.ne']
  rw [h2, h3] at h1
  rw [h3]
  nlinarith

/-- A linear integral inequality. Let `x` and `a ≥ 0` be continuous functions with
`x(t) ≤ a(t) + ∫_0^t (1 + 2 x(s)) ds` for all `t ≥ 0`. Then
`x(t) ≤ a(t) + e^(2t) ∫_0^t (1 + 2 a(s)) ds` for all `t ≥ 0`. -/
theorem le_add_exp_mul_integral {x a : ℝ → ℝ} (hx : Continuous x) (ha : Continuous a)
    (ha0 : ∀ s, 0 ≤ a s) (h : ∀ t, 0 ≤ t → x t ≤ a t + ∫ s in (0 : ℝ)..t, (1 + 2 * x s)) {t : ℝ}
    (ht : 0 ≤ t) : x t ≤ a t + Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, (1 + 2 * a s) := by
  have hc : Continuous fun s ↦ 1 + 2 * x s := by fun_prop
  set u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (1 + 2 * x s) with hu
  have hu' : ∀ t, HasDerivAt u (1 + 2 * x t) t := fun t ↦
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu' t).continuousAt
  -- the derivative of `e^(-2t) u(t)` is at most `1 + 2 a(t)`
  have h1 : ∀ s, HasDerivAt (fun s ↦ Real.exp (-(2 * s)) * u s)
      (Real.exp (-(2 * s)) * (1 + 2 * x s - 2 * u s)) s := fun s ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * s))) (Real.exp (-(2 * s)) * -(2 * 1)) s :=
      (((hasDerivAt_id' s).const_mul 2).neg).exp
    refine (h2.mul (hu' s)).congr_deriv ?_
    ring
  have h2 : Continuous fun s ↦ Real.exp (-(2 * s)) * (1 + 2 * x s - 2 * u s) := by fun_prop
  have h3 : Real.exp (-(2 * t)) * u t ≤ ∫ s in (0 : ℝ)..t, (1 + 2 * a s) := by
    have h4 : Real.exp (-(2 * t)) * u t = ∫ s in (0 : ℝ)..t,
        Real.exp (-(2 * s)) * (1 + 2 * x s - 2 * u s) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h1 s)
        (h2.intervalIntegrable _ _)]
      simp [hu]
    rw [h4]
    refine intervalIntegral.integral_mono_on ht (h2.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s ↦ 1 + 2 * a s).intervalIntegrable _ _) fun s hs ↦ ?_
    have h5 : x s ≤ a s + u s := h s hs.1
    have h6 : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    have h7 : 0 ≤ 1 + 2 * a s := by linarith [ha0 s]
    calc Real.exp (-(2 * s)) * (1 + 2 * x s - 2 * u s)
        ≤ Real.exp (-(2 * s)) * (1 + 2 * a s) := by
          gcongr
          linarith
      _ ≤ 1 + 2 * a s := mul_le_of_le_one_left h7 h6
  have h4 : u t ≤ Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, (1 + 2 * a s) := by
    calc u t = Real.exp (2 * t) * (Real.exp (-(2 * t)) * u t) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ _ := by gcongr
  linarith [h t ht]

/-! ### Continuous versions -/

/-- The processes `x` and `n` satisfy `x_t = x_0 + ∫_0^t b(x_s) ds + n_t` for `t ≥ 0`, all their
paths are continuous, `𝔼‖n_t‖² = t τ`, and the increments of `n` are orthogonal to the past. -/
private structure IsRegularSolution (P : Measure Ω) (b : Vec d → Vec d) (τ : ℝ)
    (x n : ℝ → Ω → Vec d) : Prop where
  continuous : ∀ ω, Continuous fun t ↦ x t ω
  continuous_noise : ∀ ω, Continuous fun t ↦ n t ω
  measurable : ∀ t, Measurable (x t)
  measurable_noise : ∀ t, Measurable (n t)
  ae_eq : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → x t ω = x 0 ω + (∫ s in (0 : ℝ)..t, b (x s ω)) + n t ω
  memLp_noise : ∀ t, 0 ≤ t → MemLp (n t) 2 P
  integral_noise : ∀ t, 0 ≤ t → ∫ ω, ‖n t ω‖ ^ 2 ∂P = t * τ
  integral_inner_noise : ∀ s t, 0 ≤ s → s ≤ t → ∀ f : Vec d × Vec d → Vec d, Measurable f →
    MemLp (fun ω ↦ f (x s ω, n s ω)) 2 P →
      ∫ ω, ⟪f (x s ω, n s ω), n t ω⟫ ∂P = ∫ ω, ⟪f (x s ω, n s ω), n s ω⟫ ∂P

/-- A weak solution and its noise have versions with continuous paths. -/
private theorem IsWeakSolution.exists_isRegularSolution [IsProbabilityMeasure P]
    (h : IsWeakSolution P ℱ b (sqrtMatrix Sig) X B) (hSig : Sig.PosSemidef) :
    ∃ x n : ℝ → Ω → Vec d, IsRegularSolution P b Sig.trace x n ∧ ∀ t : ℝ≥0, x t =ᵐ[P] X t := by
  have hσ : Continuous (mulVec (sqrtMatrix Sig)) := continuous_mulVec _
  have h1 : ∀ᵐ ω ∂P, (Continuous fun t ↦ X t ω) ∧ (Continuous fun t ↦ B t ω) ∧
      ∀ t : ℝ≥0, X t ω = X 0 ω + (∫ s in (0 : ℝ)..t, b (X s.toNNReal ω)) +
        mulVec (sqrtMatrix Sig) (B t ω) := by
    filter_upwards [h.ae_continuous, h.brownian.ae_continuous, h.ae_eq] with ω h2 h3 h4
    exact ⟨h2, h3, h4⟩
  obtain ⟨A, hA, hAm, hAω⟩ := h1.exists_measurable_mem
  have hXm (t : ℝ≥0) : Measurable (X t) := (h.measurable t).mono (ℱ.le t) le_rfl
  set x : ℝ → Ω → Vec d := fun t ↦ A.indicator fun ω ↦ X t.toNNReal ω with hx
  set n : ℝ → Ω → Vec d := fun t ↦
    A.indicator fun ω ↦ mulVec (sqrtMatrix Sig) (B t.toNNReal ω) with hn
  have hxA (t : ℝ) {ω : Ω} (hω : ω ∈ A) : x t ω = X t.toNNReal ω := Set.indicator_of_mem hω _
  have hnA (t : ℝ) {ω : Ω} (hω : ω ∈ A) : n t ω = mulVec (sqrtMatrix Sig) (B t.toNNReal ω) :=
    Set.indicator_of_mem hω _
  have hxX (t : ℝ) : x t =ᵐ[P] X t.toNNReal := by filter_upwards [hA] with ω hω using hxA t hω
  have hnN (t : ℝ) : n t =ᵐ[P] fun ω ↦ mulVec (sqrtMatrix Sig) (B t.toNNReal ω) := by
    filter_upwards [hA] with ω hω using hnA t hω
  -- the noise is the increment of the noise from the time `0`
  have hn0 (t : ℝ) : n t =ᵐ[P]
      fun ω ↦ mulVec (sqrtMatrix Sig) (B t.toNNReal ω - B (0 : ℝ≥0) ω) := by
    filter_upwards [hnN t, h.brownian.ae_zero] with ω h2 h3
    rw [h2, h3, sub_zero]
  have hn2 (t : ℝ) (ht : 0 ≤ t) : MemLp (n t) 2 P ∧ ∫ ω, ‖n t ω‖ ^ 2 ∂P = t * Sig.trace := by
    obtain ⟨h2, h3⟩ := h.brownian.memLp_two_noise hSig (zero_le : 0 ≤ t.toNNReal)
    refine ⟨(memLp_congr_ae (hn0 t)).2 h2, ?_⟩
    rw [Real.coe_toNNReal _ ht, NNReal.coe_zero, sub_zero] at h3
    rw [← h3]
    refine integral_congr_ae ?_
    filter_upwards [hn0 t] with ω hω
    rw [hω]
  refine ⟨x, n, ⟨fun ω ↦ ?_, fun ω ↦ ?_, fun t ↦ (hXm _).indicator hAm,
    fun t ↦ (hσ.measurable.comp (h.brownian.measurable' _)).indicator hAm, ?_,
    fun t ht ↦ (hn2 t ht).1, fun t ht ↦ (hn2 t ht).2, fun s t hs hst f hf hf2 ↦ ?_⟩, fun t ↦ ?_⟩
  · by_cases hω : ω ∈ A
    · simp only [hxA _ hω]
      exact (hAω ω hω).1.comp continuous_real_toNNReal
    · simp only [hx, Set.indicator_of_notMem hω]
      exact continuous_const
  · by_cases hω : ω ∈ A
    · simp only [hnA _ hω]
      exact hσ.comp ((hAω ω hω).2.1.comp continuous_real_toNNReal)
    · simp only [hn, Set.indicator_of_notMem hω]
      exact continuous_const
  · filter_upwards [hA] with ω hω t ht
    have h2 := (hAω ω hω).2.2 t.toNNReal
    rw [Real.coe_toNNReal _ ht] at h2
    simp only [hxA _ hω, hnA _ hω, Real.toNNReal_zero]
    exact h2
  · -- the increments of the noise are orthogonal to the past
    set V : Ω → Vec d := fun ω ↦
      f (X s.toNNReal ω, mulVec (sqrtMatrix Sig) (B s.toNNReal ω)) with hV
    have h2 : (fun ω ↦ f (x s ω, n s ω)) =ᵐ[P] V := by
      filter_upwards [hxX s, hnN s] with ω h3 h4
      rw [h3, h4]
    have h3 : Measurable[ℱ s.toNNReal] V :=
      hf.comp ((h.measurable _).prodMk (hσ.measurable.comp (h.brownian.measurable _)))
    have h4 := h.brownian.integral_inner_noise hSig (Real.toNNReal_le_toNNReal hst) h3
      ((memLp_congr_ae h2).1 hf2)
    have h5 : ∫ ω, (⟪f (x s ω, n s ω), n t ω⟫ - ⟪f (x s ω, n s ω), n s ω⟫) ∂P = 0 := by
      rw [← h4]
      refine integral_congr_ae ?_
      filter_upwards [h2, hnN t, hnN s] with ω h5 h6 h7
      rw [h5, h6, h7, ← inner_sub_right, ← mulVec_sub]
    rwa [integral_sub (integrable_inner_of_memLp hf2 (hn2 t (hs.trans hst)).1)
      (integrable_inner_of_memLp hf2 (hn2 s hs).1), sub_eq_zero] at h5
  · have h2 := hxX t
    rwa [Real.toNNReal_coe] at h2

/-! ### The second moments on bounded time intervals -/

section Regular

variable [IsProbabilityMeasure P] {τ : ℝ} {x n : ℝ → Ω → Vec d}

/-- A jointly measurable function `f` with `|f(s, ·)| ≤ g(s, ·)` and `𝔼 g(s, ·) ≤ M` for
`s ∈ [0, T]` is integrable on `[0, T] × Ω`, and the integrals can be interchanged. -/
private theorem integral_intervalIntegral_eq {f g : ℝ → Ω → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hf : Measurable (Function.uncurry f)) (hg : ∀ s ∈ Set.Icc 0 T, Integrable (g s) P)
    (hM : ∀ s ∈ Set.Icc 0 T, ∫ ω, g s ω ∂P ≤ M) (hfg : ∀ s ∈ Set.Icc 0 T, ∀ ω, |f s ω| ≤ g s ω) :
    (∀ s ∈ Set.Icc 0 T, Integrable (f s) P) ∧ Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, f s ω) P ∧
      IntervalIntegrable (fun s ↦ ∫ ω, f s ω ∂P) volume 0 T ∧
      ∫ ω, (∫ s in (0 : ℝ)..T, f s ω) ∂P = ∫ s in (0 : ℝ)..T, ∫ ω, f s ω ∂P := by
  have h1 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Integrable (f s) P :=
    (hg s hs).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ (hfg s hs))
  have h2 := integrable_uncurry_of_integral_abs_le hT hf h1 fun s hs ↦
    (integral_mono (h1 s hs).abs (hg s hs) (hfg s hs)).trans (hM s hs)
  refine ⟨h1, ?_, ?_, (intervalIntegral_integral_swap h2).symm⟩
  · simp_rw [intervalIntegral.integral_of_le hT]
    rw [Set.uIoc_of_le hT] at h2
    exact h2.integral_prod_right
  · rw [intervalIntegrable_iff, IntegrableOn]
    exact h2.integral_prod_left

omit [IsProbabilityMeasure P] in
private theorem IsRegularSolution.nonneg (h : IsRegularSolution P b τ x n) : 0 ≤ τ := by
  have h1 := h.integral_noise 1 zero_le_one
  rw [one_mul] at h1
  rw [← h1]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **The second moments are bounded on bounded time intervals**, if the drift has at most linear
growth. -/
private theorem IsRegularSolution.exists_integral_norm_sq_le (h : IsRegularSolution P b τ x n)
    (hb1 : ∀ y, ‖b y‖ ≤ 1 + 2 * ‖y‖) (h0 : MemLp (x 0) 2 P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, MemLp (x t) 2 P ∧ ∫ ω, ‖x t ω‖ ^ 2 ∂P ≤ C := by
  have hτ : 0 ≤ τ := h.nonneg
  -- the function `a(t) = ‖x_0‖ + ‖n_t‖`
  set a : ℝ → Ω → ℝ := fun t ω ↦ ‖x 0 ω‖ + ‖n t ω‖ with ha
  have ha0 (t : ℝ) (ω : Ω) : 0 ≤ a t ω := by positivity
  have hac (ω : Ω) : Continuous fun t ↦ a t ω := continuous_const.add (h.continuous_noise ω).norm
  have ham (t : ℝ) : Measurable (a t) := (h.measurable 0).norm.add (h.measurable_noise t).norm
  have h0i : Integrable (fun ω ↦ ‖x 0 ω‖ ^ 2) P := h0.integrable_norm_pow'
  have hni (t : ℝ) (ht : 0 ≤ t) : Integrable (fun ω ↦ ‖n t ω‖ ^ 2) P :=
    (h.memLp_noise t ht).integrable_norm_pow'
  set M : ℝ := 2 * ∫ ω, ‖x 0 ω‖ ^ 2 ∂P + 2 * (T * τ) with hM
  have ha2 (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Integrable (fun ω ↦ a t ω ^ 2) P ∧ ∫ ω, a t ω ^ 2 ∂P ≤ M := by
    have h1 (ω : Ω) : a t ω ^ 2 ≤ 2 * ‖x 0 ω‖ ^ 2 + 2 * ‖n t ω‖ ^ 2 := by
      simp only [ha]
      nlinarith [sq_nonneg (‖x 0 ω‖ - ‖n t ω‖)]
    have h2 : Integrable (fun ω ↦ 2 * ‖x 0 ω‖ ^ 2 + 2 * ‖n t ω‖ ^ 2) P :=
      (h0i.const_mul 2).add ((hni t ht.1).const_mul 2)
    have h3 : Integrable (fun ω ↦ a t ω ^ 2) P :=
      h2.mono' ((ham t).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h1 ω)
    refine ⟨h3, (integral_mono h3 h2 h1).trans ?_⟩
    rw [integral_add (h0i.const_mul 2) ((hni t ht.1).const_mul 2), integral_const_mul,
      integral_const_mul, h.integral_noise t ht.1, hM]
    gcongr
    exact ht.2
  -- the integral of `(1 + 2 a)²` over `[0, T]`
  set g : ℝ → Ω → ℝ := fun t ω ↦ (1 + 2 * a t ω) ^ 2 with hg
  have hgc (ω : Ω) : Continuous fun t ↦ g t ω := by
    have := hac ω
    fun_prop
  have hgm : Measurable (Function.uncurry g) :=
    measurable_uncurry_of_continuous_of_measurable hgc fun t ↦ by
      have := ham t
      fun_prop
  have hgi (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Integrable (fun ω ↦ 2 + 8 * a t ω ^ 2) P ∧ ∫ ω, (2 + 8 * a t ω ^ 2) ∂P ≤ 2 + 8 * M := by
    obtain ⟨h1, h2⟩ := ha2 t ht
    refine ⟨(integrable_const _).add (h1.const_mul 8), ?_⟩
    rw [integral_add (integrable_const _) (h1.const_mul 8), integral_const_mul]
    simpa using h2
  obtain ⟨-, hJi, hgI, hJ⟩ := integral_intervalIntegral_eq (P := P) (f := g)
    (g := fun t ω ↦ 2 + 8 * a t ω ^ 2) (M := 2 + 8 * M) hT hgm (fun t ht ↦ (hgi t ht).1)
    (fun t ht ↦ (hgi t ht).2) fun t _ ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      simp only [hg]
      nlinarith [sq_nonneg (1 - 2 * a t ω)]
  have hJ1 : ∫ ω, (∫ s in (0 : ℝ)..T, g s ω) ∂P ≤ T * (2 + 8 * M) := by
    rw [hJ]
    have h1 : ∫ s in (0 : ℝ)..T, ∫ ω, g s ω ∂P ≤ ∫ _ in (0 : ℝ)..T, (2 + 8 * M) := by
      refine intervalIntegral.integral_mono_on hT hgI (by simp) fun s hs ↦ ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (hgi s hs).1
        (ae_of_all _ fun ω ↦ ?_)).trans (hgi s hs).2
      simp only [hg]
      nlinarith [sq_nonneg (1 - 2 * a s ω)]
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  -- the pathwise estimate
  have hpath : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, ‖x t ω‖ ^ 2 ≤
      2 * a t ω ^ 2 + 2 * (Real.exp (2 * T) ^ 2 * (T * ∫ s in (0 : ℝ)..T, g s ω)) := by
    filter_upwards [h.ae_eq] with ω hω t ht
    have hxc : Continuous fun t ↦ ‖x t ω‖ := (h.continuous ω).norm
    have h1 : ‖x t ω‖ ≤ a t ω + Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, (1 + 2 * a s ω) := by
      refine le_add_exp_mul_integral (x := fun t ↦ ‖x t ω‖) hxc (hac ω) (fun s ↦ ha0 s ω)
        (fun t ht ↦ ?_) ht.1
      have h2 : ‖∫ s in (0 : ℝ)..t, b (x s ω)‖ ≤ ∫ s in (0 : ℝ)..t, (1 + 2 * ‖x s ω‖) :=
        intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s _ ↦ hb1 _)
          ((by fun_prop : Continuous fun s ↦ 1 + 2 * ‖x s ω‖).intervalIntegrable _ _)
      rw [hω t ht]
      calc ‖x 0 ω + (∫ s in (0 : ℝ)..t, b (x s ω)) + n t ω‖
          ≤ ‖x 0 ω‖ + ‖∫ s in (0 : ℝ)..t, b (x s ω)‖ + ‖n t ω‖ := norm_add₃_le
        _ ≤ a t ω + ∫ s in (0 : ℝ)..t, (1 + 2 * ‖x s ω‖) := by
            simp only [ha]
            linarith
    have hac' : Continuous fun s ↦ 1 + 2 * a s ω := by
      have := hac ω
      fun_prop
    have h2 : ∫ s in (0 : ℝ)..t, (1 + 2 * a s ω) ≤ ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω) :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun s ↦ by have := ha0 s ω; simp only [Pi.zero_apply]; positivity)
        (hac'.intervalIntegrable _ _)
    have h3 : 0 ≤ ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω) :=
      intervalIntegral.integral_nonneg hT fun s _ ↦ by have := ha0 s ω; positivity
    have h4 : (∫ s in (0 : ℝ)..T, (1 + 2 * a s ω)) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, g s ω :=
      sq_intervalIntegral_le_mul hac' hT
    have h5 : ‖x t ω‖ ≤ a t ω + Real.exp (2 * T) * ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω) := by
      refine h1.trans (add_le_add le_rfl ?_)
      calc Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, (1 + 2 * a s ω)
          ≤ Real.exp (2 * t) * ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω) := by gcongr
        _ ≤ Real.exp (2 * T) * ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω) := by
            gcongr
            exact ht.2
    calc ‖x t ω‖ ^ 2
        ≤ (a t ω + Real.exp (2 * T) * ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω)) ^ 2 := by gcongr
      _ ≤ 2 * a t ω ^ 2 + 2 * (Real.exp (2 * T) * ∫ s in (0 : ℝ)..T, (1 + 2 * a s ω)) ^ 2 :=
          add_sq_le.trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [mul_pow]
          gcongr
  refine ⟨2 * M + 2 * (Real.exp (2 * T) ^ 2 * (T * (T * (2 + 8 * M)))), fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := ha2 t ht
  have h3 : Integrable (fun ω ↦ 2 * a t ω ^ 2 +
      2 * (Real.exp (2 * T) ^ 2 * (T * ∫ s in (0 : ℝ)..T, g s ω))) P :=
    (h1.const_mul 2).add (((hJi.const_mul T).const_mul _).const_mul 2)
  have h4 : ∀ᵐ ω ∂P, ‖x t ω‖ ^ 2 ≤
      2 * a t ω ^ 2 + 2 * (Real.exp (2 * T) ^ 2 * (T * ∫ s in (0 : ℝ)..T, g s ω)) := by
    filter_upwards [hpath] with ω hω using hω t ht
  have h5 : Integrable (fun ω ↦ ‖x t ω‖ ^ 2) P :=
    h3.mono' ((h.measurable t).norm.pow_const 2).aestronglyMeasurable (by
      filter_upwards [h4] with ω hω
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm (h.measurable t).aestronglyMeasurable).2 h5,
    (integral_mono_ae h5 h3 h4).trans ?_⟩
  rw [integral_add (h1.const_mul 2) (((hJi.const_mul T).const_mul _).const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  gcongr

/-! ### Dynkin's formula -/

/-- Let `x` be a continuous function with `x_t = x_0 + ∫_0^t b(x_s) ds + n_t` for `t ≥ 0`, and let
`y = x - n`. Then `e^(cT) ‖y_T‖²` and `e^(cT) y_T` are integrals over `[0, T]`. -/
private theorem exp_mul_norm_sq_eq (hb : Continuous b) {x n : ℝ → Vec d} (hx : Continuous x)
    (heq : ∀ t, 0 ≤ t → x t = x 0 + (∫ s in (0 : ℝ)..t, b (x s)) + n t)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (c * T) * ‖x T - n T‖ ^ 2 = ‖x 0‖ ^ 2 + ∫ s in (0 : ℝ)..T,
        Real.exp (c * s) * (c * ‖x s - n s‖ ^ 2 + 2 * ⟪x s - n s, b (x s)⟫) ∧
      ∀ v : Vec d, Real.exp (c * T) * ⟪x T - n T, v⟫ = ⟪x 0, v⟫ + ∫ s in (0 : ℝ)..T,
        Real.exp (c * s) * ⟪c • (x s - n s) + b (x s), v⟫ := by
  have hbx : Continuous fun s ↦ b (x s) := hb.comp hx
  set y : ℝ → Vec d := fun t ↦ x 0 + ∫ s in (0 : ℝ)..t, b (x s) with hy
  have hyt (t : ℝ) (ht : 0 ≤ t) : x t - n t = y t := by rw [heq t ht, add_sub_cancel_right]
  have hy' (t : ℝ) : HasDerivAt y (b (x t)) t :=
    ((hbx.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (x 0)
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy' t).continuousAt
  have hy0 : y 0 = x 0 := by simp [hy]
  have he (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id' s).const_mul c).exp
  refine ⟨?_, fun v ↦ ?_⟩
  · have h1 (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s) * ‖y s‖ ^ 2)
        (Real.exp (c * s) * (c * ‖y s‖ ^ 2 + 2 * ⟪y s, b (x s)⟫)) s := by
      refine ((he s).mul (hy' s).norm_sq).congr_deriv ?_
      ring
    have h2 : Continuous fun s ↦ Real.exp (c * s) * (c * ‖y s‖ ^ 2 + 2 * ⟪y s, b (x s)⟫) := by
      fun_prop
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun s _ ↦ h1 s) (h2.intervalIntegrable _ _)
    have h4 : ∫ s in (0 : ℝ)..T,
        Real.exp (c * s) * (c * ‖x s - n s‖ ^ 2 + 2 * ⟪x s - n s, b (x s)⟫) =
        ∫ s in (0 : ℝ)..T, Real.exp (c * s) * (c * ‖y s‖ ^ 2 + 2 * ⟪y s, b (x s)⟫) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT] at hs
      simp only [hyt s hs.1]
    rw [h4, h3, hyt T hT, hy0]
    simp
  · have h1 (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s) * ⟪y s, v⟫)
        (Real.exp (c * s) * ⟪c • y s + b (x s), v⟫) s := by
      have h2 : HasDerivAt (fun s ↦ ⟪y s, v⟫) ⟪b (x s), v⟫ s := by
        simpa using (hy' s).inner ℝ (hasDerivAt_const s v)
      refine ((he s).mul h2).congr_deriv ?_
      rw [inner_add_left (c • y s), real_inner_smul_left]
      ring
    have h2 : Continuous fun s ↦ Real.exp (c * s) * ⟪c • y s + b (x s), v⟫ := by fun_prop
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun s _ ↦ h1 s) (h2.intervalIntegrable _ _)
    have h4 : ∫ s in (0 : ℝ)..T, Real.exp (c * s) * ⟪c • (x s - n s) + b (x s), v⟫ =
        ∫ s in (0 : ℝ)..T, Real.exp (c * s) * ⟪c • y s + b (x s), v⟫ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT] at hs
      simp only [hyt s hs.1]
    rw [h4, h3, hyt T hT, hy0]
    simp

/-- **Dynkin's formula** for the function `‖x‖²` and the processes `x` and `n`. -/
private theorem IsRegularSolution.exp_mul_integral_norm_sq (h : IsRegularSolution P b τ x n)
    (hb : Continuous b) (hb1 : ∀ y, ‖b y‖ ≤ 1 + 2 * ‖y‖) (h0 : MemLp (x 0) 2 P) (c : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦
        Real.exp (c * s) * ∫ ω, (2 * ⟪x s ω, b (x s ω)⟫ + τ + c * ‖x s ω‖ ^ 2) ∂P) volume 0 T ∧
      Real.exp (c * T) * ∫ ω, ‖x T ω‖ ^ 2 ∂P = ∫ ω, ‖x 0 ω‖ ^ 2 ∂P + ∫ s in (0 : ℝ)..T,
        Real.exp (c * s) * ∫ ω, (2 * ⟪x s ω, b (x s ω)⟫ + τ + c * ‖x s ω‖ ^ 2) ∂P := by
  have hτ : 0 ≤ τ := h.nonneg
  obtain ⟨C, hC⟩ := h.exists_integral_norm_sq_le hb1 h0 hT
  have hT' : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hxm : Measurable (Function.uncurry x) :=
    measurable_uncurry_of_continuous_of_measurable h.continuous h.measurable
  have hnm : Measurable (Function.uncurry n) :=
    measurable_uncurry_of_continuous_of_measurable h.continuous_noise h.measurable_noise
  have hnTm : Measurable fun q : ℝ × Ω ↦ n T q.2 := (h.measurable_noise T).comp measurable_snd
  have hem : Measurable fun q : ℝ × Ω ↦ Real.exp (c * q.1) := by fun_prop
  -- square integrability
  have hy2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : MemLp (fun ω ↦ x s ω - n s ω) 2 P :=
    (hC s hs).1.sub (h.memLp_noise s hs.1)
  have hb2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) : MemLp (fun ω ↦ b (x s ω)) 2 P := by
    refine ((memLp_const (1 : ℝ)).add ((hC s hs).1.norm.const_mul 2)).mono'
      (hb.measurable.comp (h.measurable s)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simpa using hb1 (x s ω)
  have hV2 (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      MemLp (fun ω ↦ c • (x s ω - n s ω) + b (x s ω)) 2 P :=
    ((hy2 s hs).const_smul c).add (hb2 s hs)
  -- the dominating function
  set g : ℝ → Ω → ℝ := fun s ω ↦ 1 + ‖x s ω‖ ^ 2 + ‖n s ω‖ ^ 2 + ‖n T ω‖ ^ 2 with hg
  have hxi (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Integrable (fun ω ↦ ‖x s ω‖ ^ 2) P :=
    (hC s hs).1.integrable_norm_pow'
  have hni (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Integrable (fun ω ↦ ‖n s ω‖ ^ 2) P :=
    (h.memLp_noise s hs.1).integrable_norm_pow'
  have hgi (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Integrable (g s) P :=
    (((integrable_const _).add (hxi s hs)).add (hni s hs)).add (hni T hT')
  have hgM (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ∫ ω, g s ω ∂P ≤ 1 + C + T * τ + T * τ := by
    simp only [hg]
    rw [integral_add (f := fun ω ↦ 1 + ‖x s ω‖ ^ 2 + ‖n s ω‖ ^ 2)
        (((integrable_const _).add (hxi s hs)).add (hni s hs)) (hni T hT'),
      integral_add (f := fun ω ↦ 1 + ‖x s ω‖ ^ 2) ((integrable_const _).add (hxi s hs)) (hni s hs),
      integral_add (integrable_const _) (hxi s hs), h.integral_noise s hs.1,
      h.integral_noise T hT]
    have h1 := (hC s hs).2
    have h2 : s * τ ≤ T * τ := mul_le_mul_of_nonneg_right hs.2 hτ
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  set K : ℝ := Real.exp (|c| * T) * (2 * |c| + 10) with hK
  have hK0 : 0 ≤ K := by positivity
  have hexp (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Real.exp (c * s) ≤ Real.exp (|c| * T) := by
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) hs.1).trans ?_)
    exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg c)
  have hbd (s : ℝ) (hs : s ∈ Set.Icc 0 T) (ω : Ω) {r : ℝ} (hr : |r| ≤ (2 * |c| + 10) * g s ω) :
      |Real.exp (c * s) * r| ≤ K * g s ω := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hK, mul_assoc]
    exact mul_le_mul (hexp s hs) hr (abs_nonneg _) (Real.exp_pos _).le
  have hy3 (s : ℝ) (ω : Ω) : ‖x s ω - n s ω‖ ^ 2 ≤ 2 * ‖x s ω‖ ^ 2 + 2 * ‖n s ω‖ ^ 2 := by
    have h1 := norm_sub_le (x s ω) (n s ω)
    nlinarith [sq_nonneg (‖x s ω‖ - ‖n s ω‖), norm_nonneg (x s ω - n s ω), norm_nonneg (x s ω),
      norm_nonneg (n s ω)]
  have hb3 (s : ℝ) (ω : Ω) : ‖b (x s ω)‖ ^ 2 ≤ 2 + 8 * ‖x s ω‖ ^ 2 := by
    calc ‖b (x s ω)‖ ^ 2 ≤ (1 + 2 * ‖x s ω‖) ^ 2 := by gcongr; exact hb1 _
      _ ≤ 2 + 8 * ‖x s ω‖ ^ 2 := by linarith [sq_nonneg (1 - 2 * ‖x s ω‖)]
  -- the two integrands
  set f₁ : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (c * s) *
    (c * ‖x s ω - n s ω‖ ^ 2 + 2 * ⟪x s ω - n s ω, b (x s ω)⟫) with hf₁
  set f₂ : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (c * s) *
    ⟪c • (x s ω - n s ω) + b (x s ω), n T ω⟫ with hf₂
  have hm₁ : Measurable (Function.uncurry f₁) :=
    hem.mul ((((hxm.sub hnm).norm.pow_const 2).const_mul c).add
      ((Measurable.inner (𝕜 := ℝ) (hxm.sub hnm) (hb.measurable.comp hxm)).const_mul 2))
  have hm₂ : Measurable (Function.uncurry f₂) :=
    hem.mul (Measurable.inner (𝕜 := ℝ)
      (((hxm.sub hnm).const_smul c).add (hb.measurable.comp hxm)) hnTm)
  have hd₁ (s : ℝ) (hs : s ∈ Set.Icc 0 T) (ω : Ω) : |f₁ s ω| ≤ K * g s ω := by
    refine hbd s hs ω ?_
    have h1 := abs_real_inner_le_norm (x s ω - n s ω) (b (x s ω))
    have h2 := hy3 s ω
    have h3 := hb3 s ω
    calc |c * ‖x s ω - n s ω‖ ^ 2 + 2 * ⟪x s ω - n s ω, b (x s ω)⟫|
        ≤ |c| * ‖x s ω - n s ω‖ ^ 2 + 2 * |⟪x s ω - n s ω, b (x s ω)⟫| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x s ω - n s ω‖), abs_two]
      _ ≤ |c| * (2 * ‖x s ω‖ ^ 2 + 2 * ‖n s ω‖ ^ 2) +
            ((2 * ‖x s ω‖ ^ 2 + 2 * ‖n s ω‖ ^ 2) + (2 + 8 * ‖x s ω‖ ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (‖x s ω - n s ω‖ - ‖b (x s ω)‖)]
      _ ≤ (2 * |c| + 10) * g s ω := by
          simp only [hg]
          nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) (sq_nonneg ‖n T ω‖),
            sq_nonneg ‖n s ω‖, sq_nonneg ‖n T ω‖, sq_nonneg ‖x s ω‖]
  have hd₂ (s : ℝ) (hs : s ∈ Set.Icc 0 T) (ω : Ω) : |f₂ s ω| ≤ K * g s ω := by
    refine hbd s hs ω ?_
    have h2 := hy3 s ω
    have h3 := hb3 s ω
    calc |⟪c • (x s ω - n s ω) + b (x s ω), n T ω⟫|
        ≤ |c| * (‖x s ω - n s ω‖ * ‖n T ω‖) + ‖b (x s ω)‖ * ‖n T ω‖ := by
          rw [inner_add_left, real_inner_smul_left]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
      _ ≤ |c| * ((2 * ‖x s ω‖ ^ 2 + 2 * ‖n s ω‖ ^ 2) + ‖n T ω‖ ^ 2) +
            ((2 + 8 * ‖x s ω‖ ^ 2) + ‖n T ω‖ ^ 2) := by
          gcongr
          · nlinarith [sq_nonneg (‖x s ω - n s ω‖ - ‖n T ω‖), sq_nonneg ‖x s ω - n s ω‖,
              sq_nonneg ‖n T ω‖]
          · nlinarith [sq_nonneg (‖b (x s ω)‖ - ‖n T ω‖), sq_nonneg ‖b (x s ω)‖,
              sq_nonneg ‖n T ω‖]
      _ ≤ (2 * |c| + 10) * g s ω := by
          simp only [hg]
          nlinarith [abs_nonneg c, mul_nonneg (abs_nonneg c) (sq_nonneg ‖n T ω‖),
            sq_nonneg ‖n s ω‖, sq_nonneg ‖n T ω‖, sq_nonneg ‖x s ω‖]
  have hgK (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ∫ ω, K * g s ω ∂P ≤ K * (1 + C + T * τ + T * τ) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgM s hs) hK0
  obtain ⟨i₁, j₁, k₁, e₁⟩ := integral_intervalIntegral_eq (P := P) (f := f₁)
    (g := fun s ω ↦ K * g s ω) hT hm₁ (fun s hs ↦ (hgi s hs).const_mul K) hgK hd₁
  obtain ⟨i₂, j₂, k₂, e₂⟩ := integral_intervalIntegral_eq (P := P) (f := f₂)
    (g := fun s ω ↦ K * g s ω) hT hm₂ (fun s hs ↦ (hgi s hs).const_mul K) hgK hd₂
  -- the increments of the noise are orthogonal to the past
  have horth (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ∫ ω, f₂ s ω ∂P =
      ∫ ω, Real.exp (c * s) * ⟪c • (x s ω - n s ω) + b (x s ω), n s ω⟫ ∂P := by
    simp only [hf₂]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact h.integral_inner_noise s T hs.1 hs.2 (fun q ↦ c • (q.1 - q.2) + b q.1)
      (((measurable_fst.sub measurable_snd).const_smul c).add (hb.measurable.comp measurable_fst))
      (hV2 s hs)
  have horth0 : ∫ ω, ⟪x 0 ω, n T ω⟫ ∂P = 0 := by
    rw [h.integral_inner_noise 0 T le_rfl hT (fun q ↦ q.1) measurable_fst h0]
    have h1 : ∀ᵐ ω ∂P, ⟪x 0 ω, n 0 ω⟫ = 0 := by
      filter_upwards [h.ae_eq] with ω hω
      have h2 := hω 0 le_rfl
      rw [intervalIntegral.integral_same, add_zero, left_eq_add] at h2
      rw [h2, inner_zero_right]
    rw [integral_congr_ae h1, integral_zero]
  -- the expectations of the pathwise identities
  have hpath : ∀ᵐ ω ∂P, Real.exp (c * T) * ‖x T ω - n T ω‖ ^ 2 =
        ‖x 0 ω‖ ^ 2 + ∫ s in (0 : ℝ)..T, f₁ s ω ∧
      Real.exp (c * T) * ⟪x T ω - n T ω, n T ω⟫ =
        ⟪x 0 ω, n T ω⟫ + ∫ s in (0 : ℝ)..T, f₂ s ω := by
    filter_upwards [h.ae_eq] with ω hω
    obtain ⟨h1, h2⟩ := exp_mul_norm_sq_eq hb (x := fun t ↦ x t ω) (n := fun t ↦ n t ω)
      (h.continuous ω) hω c hT
    exact ⟨h1, h2 (n T ω)⟩
  have h1 : ∫ ω, Real.exp (c * T) * ‖x T ω - n T ω‖ ^ 2 ∂P =
      ∫ ω, ‖x 0 ω‖ ^ 2 ∂P + ∫ s in (0 : ℝ)..T, ∫ ω, f₁ s ω ∂P := by
    rw [integral_congr_ae (hpath.mono fun ω hω ↦ hω.1),
      integral_add h0.integrable_norm_pow' j₁, e₁]
  have h2 : ∫ ω, Real.exp (c * T) * ⟪x T ω - n T ω, n T ω⟫ ∂P =
      ∫ s in (0 : ℝ)..T, ∫ ω, f₂ s ω ∂P := by
    rw [integral_congr_ae (hpath.mono fun ω hω ↦ hω.2),
      integral_add (integrable_inner_of_memLp h0 (h.memLp_noise T hT)) j₂, e₂, horth0, zero_add]
  have h3 : Real.exp (c * T) * (T * τ) =
      ∫ s in (0 : ℝ)..T, Real.exp (c * s) * (c * (s * τ) + τ) := by
    have h4 (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (c * s) * (s * τ))
        (Real.exp (c * s) * (c * (s * τ) + τ)) s := by
      have h5 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * s) * c) s := by
        simpa using ((hasDerivAt_id' s).const_mul c).exp
      refine (h5.mul ((hasDerivAt_id' s).mul_const τ)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h4 s)
      ((by fun_prop : Continuous fun s ↦ Real.exp (c * s) * (c * (s * τ) + τ)).intervalIntegrable
        _ _)]
    simp
  have k₃ : IntervalIntegrable (fun s ↦ Real.exp (c * s) * (c * (s * τ) + τ)) volume 0 T :=
    (by fun_prop : Continuous fun s ↦ Real.exp (c * s) * (c * (s * τ) + τ)).intervalIntegrable _ _
  -- the decomposition `‖x_T‖² = ‖x_T - n_T‖² + 2 ⟪x_T - n_T, n_T⟫ + ‖n_T‖²`
  have h4 : Real.exp (c * T) * ∫ ω, ‖x T ω‖ ^ 2 ∂P =
      ∫ ω, Real.exp (c * T) * ‖x T ω - n T ω‖ ^ 2 ∂P +
        2 * ∫ ω, Real.exp (c * T) * ⟪x T ω - n T ω, n T ω⟫ ∂P + Real.exp (c * T) * (T * τ) := by
    have h5 : ∫ ω, ‖x T ω‖ ^ 2 ∂P = ∫ ω, ‖x T ω - n T ω‖ ^ 2 ∂P +
        2 * ∫ ω, ⟪x T ω - n T ω, n T ω⟫ ∂P + ∫ ω, ‖n T ω‖ ^ 2 ∂P := by
      have h6 : Integrable (fun ω ↦ ‖x T ω - n T ω‖ ^ 2) P := (hy2 T hT').integrable_norm_pow'
      have h7 : Integrable (fun ω ↦ 2 * ⟪x T ω - n T ω, n T ω⟫) P :=
        (integrable_inner_of_memLp (hy2 T hT') (h.memLp_noise T hT)).const_mul 2
      rw [← integral_const_mul, ← integral_add h6 h7, ← integral_add
        (f := fun ω ↦ ‖x T ω - n T ω‖ ^ 2 + 2 * ⟪x T ω - n T ω, n T ω⟫) (h6.add h7) (hni T hT')]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have h8 := norm_add_sq_real (x T ω - n T ω) (n T ω)
      rwa [sub_add_cancel] at h8
    rw [integral_const_mul, integral_const_mul, h5, h.integral_noise T hT]
    ring
  -- the sum of the three integrands at the time `s`
  have hsum (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ∫ ω, f₁ s ω ∂P +
      (2 * ∫ ω, f₂ s ω ∂P + Real.exp (c * s) * (c * (s * τ) + τ)) =
      Real.exp (c * s) * ∫ ω, (2 * ⟪x s ω, b (x s ω)⟫ + τ + c * ‖x s ω‖ ^ 2) ∂P := by
    have i₃ : Integrable
        (fun ω ↦ 2 * (Real.exp (c * s) * ⟪c • (x s ω - n s ω) + b (x s ω), n s ω⟫)) P :=
      ((integrable_inner_of_memLp (hV2 s hs) (h.memLp_noise s hs.1)).const_mul _).const_mul 2
    have i₄ : Integrable (fun ω ↦ Real.exp (c * s) * (c * ‖n s ω‖ ^ 2 + τ)) P :=
      (((hni s hs).const_mul c).add (integrable_const τ)).const_mul _
    have h5 : Real.exp (c * s) * (c * (s * τ) + τ) =
        ∫ ω, Real.exp (c * s) * (c * ‖n s ω‖ ^ 2 + τ) ∂P := by
      rw [integral_const_mul, integral_add ((hni s hs).const_mul c) (integrable_const τ),
        integral_const_mul, h.integral_noise s hs.1]
      simp
    rw [horth s hs, h5, ← integral_const_mul 2, ← integral_add i₃ i₄, ← integral_add
      (g := fun ω ↦ 2 * (Real.exp (c * s) * ⟪c • (x s ω - n s ω) + b (x s ω), n s ω⟫) +
        Real.exp (c * s) * (c * ‖n s ω‖ ^ 2 + τ)) (i₁ s hs) (i₃.add i₄), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hf₁]
    have h6 := norm_add_sq_real (x s ω - n s ω) (n s ω)
    rw [sub_add_cancel] at h6
    have h7 : ⟪x s ω, b (x s ω)⟫ = ⟪x s ω - n s ω, b (x s ω)⟫ + ⟪b (x s ω), n s ω⟫ := by
      rw [inner_sub_left, real_inner_comm (n s ω) (b (x s ω)), sub_add_cancel]
    rw [h6, h7, inner_add_left, real_inner_smul_left]
    ring
  have k₄ := k₁.add ((k₂.const_mul 2).add k₃)
  refine ⟨k₄.congr_ae ?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ hsum s ?_
    rw [Set.uIoc_of_le hT] at hs
    exact ⟨hs.1.le, hs.2⟩
  · rw [h4, h1, h2, h3, ← intervalIntegral.integral_const_mul, add_assoc, add_assoc,
      ← intervalIntegral.integral_add (k₂.const_mul 2) k₃,
      ← intervalIntegral.integral_add k₁ ((k₂.const_mul 2).add k₃)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ hsum s ?_
    rwa [Set.uIcc_of_le hT] at hs

end Regular

/-- **Dynkin's formula** for the function `V(x) = ‖x‖²`. Let `(X, B)` be a weak solution of
`dX_t = b(X_t) dt + Sig^(1/2) dB_t`, where the drift `b` is continuous with `‖b(y)‖ ≤ 1 + 2 ‖y‖`,
and let `X_0` be square integrable. With `ℒ V(y) = 2 ⟪y, b(y)⟫ + tr(Sig)` we have `e^(ct) 𝔼[V(X_t)]
= 𝔼[V(X_0)] + ∫_0^t e^(cs) 𝔼[ℒ V(X_s) + c V(X_s)] ds` for all `t ≥ 0`, and the integrand on the
right-hand side is integrable over `[0, t]`. -/
theorem IsWeakSolution.exp_mul_integral_norm_sq [IsProbabilityMeasure P]
    (h : IsWeakSolution P ℱ b (sqrtMatrix Sig) X B) (hSig : Sig.PosSemidef) (hb : Continuous b)
    (hb1 : ∀ y, ‖b y‖ ≤ 1 + 2 * ‖y‖) (h0 : MemLp (X 0) 2 P) (c : ℝ) (t : ℝ≥0) :
    MemLp (X t) 2 P ∧
      IntervalIntegrable (fun s : ℝ ↦ Real.exp (c * s) * ∫ ω, (2 * ⟪X s.toNNReal ω,
        b (X s.toNNReal ω)⟫ + Sig.trace + c * ‖X s.toNNReal ω‖ ^ 2) ∂P) volume 0 t ∧
      Real.exp (c * t) * ∫ ω, ‖X t ω‖ ^ 2 ∂P = ∫ ω, ‖X 0 ω‖ ^ 2 ∂P + ∫ s in (0 : ℝ)..t,
        Real.exp (c * s) * ∫ ω, (2 * ⟪X s.toNNReal ω, b (X s.toNNReal ω)⟫ + Sig.trace +
          c * ‖X s.toNNReal ω‖ ^ 2) ∂P := by
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  obtain ⟨x, n, hx, hxX⟩ := h.exists_isRegularSolution hSig
  have h1 : MemLp (x 0) 2 P := (memLp_congr_ae (hxX 0)).2 h0
  have h2 (f : Vec d → ℝ) (s : ℝ≥0) : ∫ ω, f (x s ω) ∂P = ∫ ω, f (X s ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hxX s] with ω hω
    rw [hω]
  obtain ⟨C, hC⟩ := hx.exists_integral_norm_sq_le hb1 h1 ht
  obtain ⟨h3, h4⟩ := hx.exp_mul_integral_norm_sq hb hb1 h1 c ht
  have h5 (s : ℝ) (hs : s ∈ Set.Icc 0 (t : ℝ)) : Real.exp (c * s) *
      ∫ ω, (2 * ⟪x s ω, b (x s ω)⟫ + Sig.trace + c * ‖x s ω‖ ^ 2) ∂P =
      Real.exp (c * s) * ∫ ω, (2 * ⟪X s.toNNReal ω, b (X s.toNNReal ω)⟫ + Sig.trace +
        c * ‖X s.toNNReal ω‖ ^ 2) ∂P := by
    have h6 := h2 (fun y ↦ 2 * ⟪y, b y⟫ + Sig.trace + c * ‖y‖ ^ 2) s.toNNReal
    rw [Real.coe_toNNReal _ hs.1] at h6
    rw [h6]
  refine ⟨(memLp_congr_ae (hxX t)).1 (hC t ⟨ht, le_rfl⟩).1, h3.congr_ae ?_, ?_⟩
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ h5 s ?_
    rw [Set.uIoc_of_le ht] at hs
    exact ⟨hs.1.le, hs.2⟩
  · have h6 := h2 (fun y ↦ ‖y‖ ^ 2) 0
    have h7 := h2 (fun y ↦ ‖y‖ ^ 2) t
    rw [NNReal.coe_zero] at h6
    rw [h6, h7] at h4
    rw [h4]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ h5 s ?_
    rwa [Set.uIcc_of_le ht] at hs

/-! ### The drift condition -/

section Drift

variable {α : ℝ}

/-- The weighted Young inequality, equation (13) of the manuscript:
`r^(α+1) ≤ (α+1)/4 r² + C_α` with `C_α = (1-α)/2 · 2^((1+α)/(1-α))`. -/
theorem rpow_add_one_le_mul_sq_add (hα : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 0 ≤ r) :
    r ^ (α + 1) ≤ (α + 1) / 4 * r ^ 2 + (1 - α) / 2 * 2 ^ ((1 + α) / (1 - α)) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (α + 1) / 2) (w₂ := (1 - α) / 2)
    (p₁ := r ^ 2 / 2) (p₂ := 2 ^ ((1 + α) / (1 - α))) (by linarith) (by linarith) (by positivity)
    (by positivity) (by ring)
  have h3 : (r ^ 2 / 2) ^ ((α + 1) / 2) = r ^ (α + 1) / 2 ^ ((α + 1) / 2) := by
    rw [Real.div_rpow (sq_nonneg r) zero_le_two, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
    congr 2
    push_cast
    ring
  have h4 : ((2 : ℝ) ^ ((1 + α) / (1 - α))) ^ ((1 - α) / 2) = 2 ^ ((α + 1) / 2) := by
    rw [← Real.rpow_mul zero_le_two]
    congr 1
    field_simp
    ring
  rw [h3, h4, div_mul_cancel₀ _ (by positivity)] at h2
  linarith

/-- The Lyapunov estimate after equation (13) of the manuscript: `ℒ V(x) ≤ -(1-α)/2 ‖x‖² + d₀` for
`V(x) = ‖x‖²` and the drift `F(x) = -x/2 + ‖x‖^(α-1) x`, where `d₀ = 2 C_α + tr(Sig)`. -/
theorem two_mul_inner_limitDrift_add_trace_le (hα : 0 < α) (hα1 : α < 1)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    2 * ⟪x, limitDrift α x⟫ + Sig.trace ≤ -((1 - α) / 2) * ‖x‖ ^ 2 +
      (2 * ((1 - α) / 2 * 2 ^ ((1 + α) / (1 - α))) + Sig.trace) := by
  have h1 := rpow_add_one_le_mul_sq_add hα hα1 (norm_nonneg x)
  rw [inner_limitDrift hα]
  linarith

/-- **The geometric drift condition**, equation (120) of the manuscript. Let `(X, B)` be a weak
solution of `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with a square integrable `X_0`. With
`c₀ = (1-α)/2` and `d₀ = 2 C_α + tr(Sig)` we have
`𝔼‖X_t‖² ≤ e^(-c₀ t) 𝔼‖X_0‖² + d₀/c₀ (1 - e^(-c₀ t))` for all `t ≥ 0`. -/
theorem IsWeakSolution.integral_norm_sq_le [IsProbabilityMeasure P] (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosSemidef) (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    (h0 : MemLp (X 0) 2 P) (t : ℝ≥0) {c₀ d₀ : ℝ} (hc₀ : c₀ = (1 - α) / 2)
    (hd₀ : d₀ = 2 * ((1 - α) / 2 * 2 ^ ((1 + α) / (1 - α))) + Sig.trace) :
    MemLp (X t) 2 P ∧ ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ Real.exp (-(c₀ * t)) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂P +
      d₀ / c₀ * (1 - Real.exp (-(c₀ * t))) := by
  have hc : 0 < c₀ := by linarith
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  have hb := euler_aux_continuous_limitDrift (d := d) hα
  have hdyn (s : ℝ≥0) := h.exp_mul_integral_norm_sq hSig hb (norm_limitDrift_le hα hα1.le) h0 c₀ s
  obtain ⟨h1, h2, h3⟩ := hdyn t
  refine ⟨h1, ?_⟩
  -- the integrand is at most `e^(c₀ s) d₀`
  have h4 (s : ℝ≥0) : ∫ ω, (2 * ⟪X s ω, limitDrift α (X s ω)⟫ + Sig.trace +
      c₀ * ‖X s ω‖ ^ 2) ∂P ≤ d₀ := by
    have h5 (ω : Ω) : 2 * ⟪X s ω, limitDrift α (X s ω)⟫ + Sig.trace + c₀ * ‖X s ω‖ ^ 2 ≤ d₀ := by
      have h6 := two_mul_inner_limitDrift_add_trace_le hα hα1 Sig (X s ω)
      rw [hc₀, hd₀]
      linarith
    have h6 : MemLp (X s) 2 P := (hdyn s).1
    have h7 : MemLp (fun ω ↦ limitDrift α (X s ω)) 2 P := by
      refine ((memLp_const (1 : ℝ)).add (h6.norm.const_mul 2)).mono'
        (hb.comp_aestronglyMeasurable h6.1) (ae_of_all _ fun ω ↦ ?_)
      simpa using norm_limitDrift_le hα hα1.le (X s ω)
    have h8 := integral_mono (((((integrable_inner_of_memLp h6 h7).const_mul 2).add
      (integrable_const Sig.trace)).add (h6.integrable_norm_pow'.const_mul c₀)))
      (integrable_const (μ := P) d₀) h5
    simpa using h8
  have h5 : ∫ s in (0 : ℝ)..t, Real.exp (c₀ * s) * ∫ ω, (2 * ⟪X s.toNNReal ω,
      limitDrift α (X s.toNNReal ω)⟫ + Sig.trace + c₀ * ‖X s.toNNReal ω‖ ^ 2) ∂P ≤
      d₀ / c₀ * (Real.exp (c₀ * t) - 1) := by
    have h6 : ∫ s in (0 : ℝ)..t, Real.exp (c₀ * s) * d₀ = d₀ / c₀ * (Real.exp (c₀ * t) - 1) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left _ hc.ne',
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      ring
    rw [← h6]
    refine intervalIntegral.integral_mono_on ht h2
      ((by fun_prop : Continuous fun s ↦ Real.exp (c₀ * s) * d₀).intervalIntegrable _ _)
        fun s _ ↦ ?_
    gcongr
    exact h4 _
  have h6 : Real.exp (-(c₀ * t)) * Real.exp (c₀ * t) = 1 := by rw [← Real.exp_add]; simp
  calc ∫ ω, ‖X t ω‖ ^ 2 ∂P
      = Real.exp (-(c₀ * t)) * (Real.exp (c₀ * t) * ∫ ω, ‖X t ω‖ ^ 2 ∂P) := by
        rw [← mul_assoc, h6, one_mul]
    _ ≤ Real.exp (-(c₀ * t)) * (∫ ω, ‖X 0 ω‖ ^ 2 ∂P + d₀ / c₀ * (Real.exp (c₀ * t) - 1)) := by
        rw [h3]
        gcongr
    _ = Real.exp (-(c₀ * t)) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂P +
          d₀ / c₀ * (1 - Real.exp (-(c₀ * t))) := by
        linear_combination d₀ / c₀ * h6

end Drift

end RWSD
