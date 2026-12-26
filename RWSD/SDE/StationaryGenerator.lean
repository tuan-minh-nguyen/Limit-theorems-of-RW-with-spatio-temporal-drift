module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The stationary equation for a scalar process with additive noise

Let `ξ` be a continuous real-valued process such that `ξ_u` has the same law `ρ` for all `u`.
Suppose that `ξ_h = ξ_0 + D_h + N_h` for `h ≥ 0` with the integrated drift
`D_h = ∫_0^h F(ξ_u) du` and a noise `N_h` that is independent of `ξ_0` and has the law `N(0, h v)`.
If `∫ F² dρ < ∞`, then

`∫ (F ψ + (v/2) ψ') dρ = 0`

for every continuously differentiable function `ψ` with compact support; see
`integral_drift_mul_add_eq_zero`.

For the proof let `φ` be a primitive of `ψ`. We have `𝔼[φ(ξ_h)] = 𝔼[φ(ξ_0)]` for all `h`, and as
`h → 0`

* `𝔼[φ(ξ_0 + N_h) - φ(ξ_0)] / h → (v/2) ∫ φ'' dρ` by Taylor's formula and dominated convergence, see
  `tendsto_integral_gaussian_increment`;
* `𝔼[φ(ξ_h) - φ(ξ_h - D_h)] / h → ∫ F φ' dρ`, because the quotient converges for every path and its
  second moment is at most a multiple of `∫ F² dρ`, see `tendsto_integral_drift_increment`.

Since `ξ_h - D_h = ξ_0 + N_h`, the sum of the two quotients is zero for every `h > 0`. -/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RWSD

variable {φ ψ ψ' : ℝ → ℝ}

/-! ### Taylor's formula -/

/-- If `|φ''| ≤ K`, then `|φ(y + u) - φ(y) - u φ'(y)| ≤ K u²`. -/
private theorem abs_taylor_le {K : ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hK : ∀ x, |ψ' x| ≤ K) (y u : ℝ) :
    |φ (y + u) - φ y - u * ψ y| ≤ K * u ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have h1 (a b : ℝ) : |ψ b - ψ a| ≤ K * |b - a| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hψ x).hasDerivWithinAt) (fun x _ ↦ hK x) (Set.mem_univ a) (Set.mem_univ b)
  have h2 := (convex_uIcc y (y + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v ↦ φ v - v * ψ y) (f' := fun v ↦ ψ v - 1 * ψ y) (C := K * |u|)
    (fun x _ ↦ ((hφ x).sub ((hasDerivAt_id' x).mul_const _)).hasDerivWithinAt)
    (fun x hx ↦ by
      have h3 := Set.abs_sub_left_of_mem_uIcc hx
      rw [add_sub_cancel_left] at h3
      rw [one_mul]
      exact (h1 y x).trans (mul_le_mul_of_nonneg_left h3 hK0))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self,
    ← sq] at h2
  convert h2 using 2
  ring

/-- `(φ(y + t w) - φ(y) - t w φ'(y)) / t² → w² φ''(y) / 2` as `t → 0`. -/
private theorem tendsto_taylor (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (y w : ℝ) {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ (φ (y + t n * w) - φ y - t n * w * ψ y) / t n ^ 2) atTop
      (𝓝 (w ^ 2 / 2 * ψ' y)) := by
  have h1 : (fun x ↦ ψ x - ψ y - (x - y) * ψ' y) =o[𝓝[Set.univ] y] fun x ↦ (x - y) ^ 1 := by
    simpa using (hψ y).isLittleO
  have h2 := convex_univ.isLittleO_pow_succ_real (Set.mem_univ y)
    (f := fun x ↦ φ x - (x - y) * ψ y - (x - y) ^ 2 / 2 * ψ' y) (fun x _ ↦ by
      have h3 := (((hφ x).sub (((hasDerivAt_id' x).sub_const y).mul_const (ψ y))).sub
        (((((hasDerivAt_id' x).sub_const y).pow 2).div_const 2).mul_const (ψ' y)))
      refine (h3.congr_deriv ?_).hasDerivWithinAt
      simp) h1
  have h3 : Tendsto (fun n ↦ y + t n * w) atTop (𝓝 y) := by
    simpa using (ht.mul_const w).const_add y
  rw [nhdsWithin_univ] at h2
  have h4 : (fun n ↦ φ (y + t n * w) - φ y - t n * w * ψ y - t n ^ 2 * (w ^ 2 / 2 * ψ' y))
      =o[atTop] fun n ↦ t n ^ 2 := by
    have h5 := h2.comp_tendsto h3
    have h6 : (fun n ↦ (t n * w) ^ 2) =O[atTop] fun n ↦ t n ^ 2 := by
      simp_rw [mul_pow, mul_comm _ (w ^ 2)]
      exact (isBigO_refl _ _).const_mul_left _
    refine IsLittleO.trans_isBigO (h5.congr (fun n ↦ ?_) fun n ↦ ?_) h6
    · simp only [Function.comp_apply]
      ring
    · simp only [Function.comp_apply]
      ring
  have h7 := h4.tendsto_div_nhds_zero.add_const (w ^ 2 / 2 * ψ' y)
  rw [zero_add] at h7
  refine h7.congr fun n ↦ ?_
  have := (ht0 n).ne'
  field_simp
  ring

/-! ### The contribution of the noise -/

private theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = v := by
  rw [← variance_of_integral_eq_zero (X := fun z ↦ z) (by fun_prop) (by simp),
    variance_fun_id_gaussianReal]

/-- Let `Y` have the law `ρ`, and let `Z` be independent of `Y` with the law `N(0, v)`. If `φ`, `φ'`
and `φ''` are bounded, then `(𝔼[φ(Y + t Z)] - 𝔼[φ(Y)]) / t² → (v/2) 𝔼[φ''(Y)]` as `t → 0`. -/
theorem tendsto_integral_gaussian_increment {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (v : ℝ≥0)
    {K : ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : Continuous ψ') (hφK : ∀ x, |φ x| ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hψ'K : ∀ x, |ψ' x| ≤ K)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((∫ p, φ (p.1 + t n * p.2) ∂(ρ.prod (gaussianReal 0 v))) - ∫ x, φ x ∂ρ) /
      t n ^ 2) atTop (𝓝 (v / 2 * ∫ x, ψ' x ∂ρ)) := by
  have hφm : Measurable φ := (continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt).measurable
  have hψm : Measurable ψ := (continuous_iff_continuousAt.2 fun x ↦ (hψ x).continuousAt).measurable
  have hψ'm : Measurable ψ' := hψ'.measurable
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hz1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hψi : Integrable ψ ρ := Integrable.of_bound hψm.aestronglyMeasurable K (ae_of_all _ hψK)
  have h1 (n : ℕ) : ((∫ p, φ (p.1 + t n * p.2) ∂(ρ.prod (gaussianReal 0 v))) - ∫ x, φ x ∂ρ) /
      t n ^ 2 = ∫ p, (φ (p.1 + t n * p.2) - φ p.1 - t n * p.2 * ψ p.1) / t n ^ 2
        ∂(ρ.prod (gaussianReal 0 v)) := by
    have h2 : Integrable (fun p : ℝ × ℝ ↦ φ (p.1 + t n * p.2)) (ρ.prod (gaussianReal 0 v)) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) K
        (ae_of_all _ fun p ↦ hφK _)
    have h3 : Integrable (fun p : ℝ × ℝ ↦ φ p.1) (ρ.prod (gaussianReal 0 v)) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) K
        (ae_of_all _ fun p ↦ hφK _)
    have h4 : Integrable (fun p : ℝ × ℝ ↦ φ (p.1 + t n * p.2) - φ p.1)
        (ρ.prod (gaussianReal 0 v)) := h2.sub h3
    have h5 : Integrable (fun p : ℝ × ℝ ↦ t n * p.2 * ψ p.1) (ρ.prod (gaussianReal 0 v)) := by
      refine ((hψi.mul_prod hz1).const_mul (t n)).congr (ae_of_all _ fun p ↦ ?_)
      ring
    have h6 : ∫ p, t n * p.2 * ψ p.1 ∂(ρ.prod (gaussianReal 0 v)) = 0 := by
      have h7 := integral_prod_mul (μ := ρ) (ν := gaussianReal 0 v) ψ fun z ↦ z
      rw [integral_id_gaussianReal, mul_zero] at h7
      calc ∫ p, t n * p.2 * ψ p.1 ∂(ρ.prod (gaussianReal 0 v))
          = ∫ p, t n * (ψ p.1 * p.2) ∂(ρ.prod (gaussianReal 0 v)) := by
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            ring
        _ = 0 := by rw [integral_const_mul, h7, mul_zero]
    have h8 : ∫ p, φ p.1 ∂(ρ.prod (gaussianReal 0 v)) = ∫ x, φ x ∂ρ := by
      simpa using integral_fun_fst (μ := ρ) (ν := gaussianReal 0 v) φ
    rw [integral_div, integral_sub h4 h5, integral_sub h2 h3, h6, h8, sub_zero]
  have h9 : ∫ p, p.2 ^ 2 / 2 * ψ' p.1 ∂(ρ.prod (gaussianReal 0 v)) = v / 2 * ∫ x, ψ' x ∂ρ := by
    have h10 := integral_prod_mul (μ := ρ) (ν := gaussianReal 0 v) ψ' fun z ↦ z ^ 2 / 2
    rw [integral_div, integral_sq_gaussianReal] at h10
    rw [mul_comm, ← h10]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    ring
  simp_rw [h1]
  rw [← h9]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ K * p.2 ^ 2)
    (fun n ↦ Measurable.aestronglyMeasurable (by fun_prop)) ((hz2.comp_snd ρ).const_mul K)
    (fun n ↦ ae_of_all _ fun p ↦ ?_)
    (ae_of_all _ fun p ↦ tendsto_taylor hφ hψ p.1 p.2 ht0 ht)
  have h11 := abs_taylor_le hφ hψ hψ'K p.1 (t n * p.2)
  have h12 : 0 < t n ^ 2 := pow_pos (ht0 n) 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h12, div_le_iff₀ h12]
  refine h11.trans (le_of_eq ?_)
  ring

/-! ### The contribution of the drift -/

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `Z_n → Y` almost surely and the second moments of `Z_n` are bounded, then
`𝔼[Z_n] → 𝔼[Y]`. -/
private theorem tendsto_integral_of_integral_sq_le [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {C : ℝ} (hZ : ∀ n, MemLp (Z n) 2 P) (hY : MemLp Y 2 P) (hC : ∀ n, ∫ ω, Z n ω ^ 2 ∂P ≤ C)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n ↦ ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  set C' : ℝ := 2 * C + 2 * ∫ ω, Y ω ^ 2 ∂P with hC'
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC 0)
  have hY0 : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub (n : ℕ) : MemLp (fun ω ↦ Z n ω - Y ω) 2 P := (hZ n).sub hY
  have hint (n : ℕ) : Integrable (fun ω ↦ |Z n ω - Y ω|) P :=
    ((hsub n).integrable one_le_two).abs
  have hmin (n : ℕ) (M : ℝ) : Integrable (fun ω ↦ min |Z n ω - Y ω| M) P :=
    (hint n).inf (integrable_const M)
  have hsq (n : ℕ) : ∫ ω, (Z n ω - Y ω) ^ 2 ∂P ≤ C' := by
    have h1 : ∫ ω, (Z n ω - Y ω) ^ 2 ∂P ≤ ∫ ω, (2 * Z n ω ^ 2 + 2 * Y ω ^ 2) ∂P :=
      integral_mono (hsub n).integrable_sq
        (((hZ n).integrable_sq.const_mul 2).add (hY.integrable_sq.const_mul 2))
        fun ω ↦ by nlinarith [sq_nonneg (Z n ω + Y ω)]
    rw [integral_add ((hZ n).integrable_sq.const_mul 2) (hY.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    linarith [hC n]
  -- the truncated differences converge by dominated convergence
  have hlim (M : ℝ) (hM : 0 ≤ M) :
      Tendsto (fun n ↦ ∫ ω, min |Z n ω - Y ω| M ∂P) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω ↦ min |Z n ω - Y ω| M) (f := fun _ ↦ 0) (fun _ ↦ M)
      (fun n ↦ (hmin n M).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hM)]
        exact min_le_right _ _) (by
      filter_upwards [h] with ω hω
      have h2 : Tendsto (fun n ↦ |Z n ω - Y ω|) atTop (𝓝 0) := by
        simpa using (hω.sub_const (Y ω)).abs
      simpa [hM] using h2.min (tendsto_const_nhds (x := M)))
    simpa using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 2 * (C' + 1) / ε with hM
  have hM0 : 0 < M := by positivity
  have hCM : C' / M < ε / 2 := by
    rw [hM, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hlim M hM0.le)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := (le_abs_self _).trans_lt h1
  -- the remaining part is controlled by the second moments
  have h3 : ∫ ω, |Z n ω - Y ω| ∂P ≤
      ∫ ω, (min |Z n ω - Y ω| M + (Z n ω - Y ω) ^ 2 / M) ∂P := by
    refine integral_mono (hint n) ((hmin n M).add ((hsub n).integrable_sq.div_const M)) fun ω ↦ ?_
    rcases le_total |Z n ω - Y ω| M with h4 | h4
    · simp only [min_eq_left h4]
      have : 0 ≤ (Z n ω - Y ω) ^ 2 / M := by positivity
      linarith
    · have h5 : |Z n ω - Y ω| ≤ (Z n ω - Y ω) ^ 2 / M := by
        rw [le_div_iff₀ hM0, ← sq_abs, sq]
        gcongr
      simp only [min_eq_right h4]
      linarith
  rw [integral_add (hmin n M) ((hsub n).integrable_sq.div_const M), integral_div] at h3
  have h6 : (∫ ω, (Z n ω - Y ω) ^ 2 ∂P) / M ≤ C' / M := by
    gcongr
    exact hsq n
  rw [Real.dist_eq, ← integral_sub ((hZ n).integrable one_le_two) (hY.integrable one_le_two)]
  calc |∫ ω, (Z n ω - Y ω) ∂P| ≤ ∫ ω, |Z n ω - Y ω| ∂P := abs_integral_le_integral_abs
    _ < ε := by linarith

/-- The Cauchy-Schwarz inequality `(∫_0^h g)² ≤ h ∫_0^h g²`. -/
private theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (h0 : 0 < h) :
    (∫ u in (0 : ℝ)..h, g u) ^ 2 ≤ h * ∫ u in (0 : ℝ)..h, g u ^ 2 := by
  set c : ℝ := (∫ u in (0 : ℝ)..h, g u) / h with hc
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..h, (g u - c) ^ 2 :=
    intervalIntegral.integral_nonneg h0.le fun u _ ↦ sq_nonneg _
  have h2 : ∫ u in (0 : ℝ)..h, (g u - c) ^ 2 =
      (∫ u in (0 : ℝ)..h, g u ^ 2) - 2 * c * (∫ u in (0 : ℝ)..h, g u) + h * c ^ 2 := by
    have h3 (u : ℝ) : (g u - c) ^ 2 = g u ^ 2 - 2 * c * g u + c ^ 2 := by ring
    simp_rw [h3]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h4 : ∫ u in (0 : ℝ)..h, g u = h * c := by
    rw [hc]
    field_simp
  rw [h2, h4] at h1
  rw [h4]
  nlinarith

variable [IsProbabilityMeasure P] {ξ : ℝ → Ω → ℝ} {ρ : Measure ℝ} {F : ℝ → ℝ}

/-- Let `ξ` be a continuous process such that `ξ_u` has the law `ρ` for all `u`. Then
`𝔼[(∫_0^h F(ξ_u) du)²] ≤ h² ∫ F² dρ`. -/
private theorem integral_drift_sq_le (hF : Continuous F) (hF2 : Integrable (fun x ↦ F x ^ 2) ρ)
    (hξ : ∀ ω, Continuous fun u ↦ ξ u ω) (hξm : ∀ u, Measurable (ξ u))
    (hlaw : ∀ u, P.map (ξ u) = ρ) {h : ℝ} (h0 : 0 < h) :
    MemLp (fun ω ↦ ∫ u in (0 : ℝ)..h, F (ξ u ω)) 2 P ∧
      ∫ ω, (∫ u in (0 : ℝ)..h, F (ξ u ω)) ^ 2 ∂P ≤ h ^ 2 * ∫ x, F x ^ 2 ∂ρ := by
  have hm : Measurable (Function.uncurry fun u ω ↦ F (ξ u ω)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ hF.comp (hξ ω))
      fun u ↦ hF.measurable.comp (hξm u)
  have hDm : AEStronglyMeasurable (fun ω ↦ ∫ u in (0 : ℝ)..h, F (ξ u ω)) P := by
    simp_rw [intervalIntegral.integral_of_le h0.le]
    exact (hm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Set.Ioc 0 h))).aestronglyMeasurable
  have h1 (u : ℝ) : Integrable (fun ω ↦ F (ξ u ω) ^ 2) P := by
    have h2 : Integrable (fun x ↦ F x ^ 2) (P.map (ξ u)) := by rwa [hlaw u]
    exact h2.comp_measurable (hξm u)
  have h3 (u : ℝ) : ∫ ω, F (ξ u ω) ^ 2 ∂P = ∫ x, F x ^ 2 ∂ρ := by
    rw [← hlaw u]
    exact (integral_map (hξm u).aemeasurable
      ((hF.pow 2).aestronglyMeasurable (μ := P.map (ξ u)))).symm
  have h4 : Integrable (fun p : ℝ × Ω ↦ F (ξ p.1 p.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 h)).prod P) := by
    have hm2 : Measurable fun p : ℝ × Ω ↦ F (ξ p.1 p.2) ^ 2 := hm.pow_const 2
    refine (integrable_prod_iff hm2.aestronglyMeasurable).2 ⟨ae_of_all _ h1, ?_⟩
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, h3]
    exact integrable_const _
  have h5 : Integrable (fun ω ↦ ∫ u in Set.Ioc 0 h, F (ξ u ω) ^ 2) P := h4.integral_prod_right
  have h6 (ω : Ω) : (∫ u in (0 : ℝ)..h, F (ξ u ω)) ^ 2 ≤
      h * ∫ u in Set.Ioc 0 h, F (ξ u ω) ^ 2 := by
    rw [← intervalIntegral.integral_of_le h0.le]
    exact sq_intervalIntegral_le (hF.comp (hξ ω)) h0
  have h7 : Integrable (fun ω ↦ (∫ u in (0 : ℝ)..h, F (ξ u ω)) ^ 2) P :=
    (h5.const_mul h).mono' (hDm.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h6 ω)
  refine ⟨(memLp_two_iff_integrable_sq hDm).2 h7, ?_⟩
  calc ∫ ω, (∫ u in (0 : ℝ)..h, F (ξ u ω)) ^ 2 ∂P
      ≤ ∫ ω, h * (∫ u in Set.Ioc 0 h, F (ξ u ω) ^ 2) ∂P := integral_mono h7 (h5.const_mul h) h6
    _ = h * ∫ u in Set.Ioc 0 h, (∫ ω, F (ξ u ω) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_integral_swap (f := fun ω u ↦ F (ξ u ω) ^ 2) h4.swap]
    _ = h ^ 2 * ∫ x, F x ^ 2 ∂ρ := by
        simp_rw [h3]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h0.le]
        ring

/-- Let `x` be a continuous path and `D(h) = ∫_0^h F(x_u) du`. Then
`(φ(x_h) - φ(x_h - D(h))) / h → F(x_0) φ'(x_0)` as `h → 0`. -/
private theorem tendsto_drift_increment {K : ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hK : ∀ x, |ψ' x| ≤ K) {x F : ℝ → ℝ} (hx : Continuous x)
    (hF : Continuous F) {h : ℕ → ℝ} (h0 : ∀ n, 0 < h n) (h1 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (φ (x (h n)) - φ (x (h n) - ∫ u in (0 : ℝ)..h n, F (x u))) / h n) atTop
      (𝓝 (F (x 0) * ψ (x 0))) := by
  set D : ℕ → ℝ := fun n ↦ ∫ u in (0 : ℝ)..h n, F (x u) with hD
  have h2 : Tendsto (fun n ↦ D n / h n) atTop (𝓝 (F (x 0))) := by
    have h3 := ((hF.comp hx).integral_hasStrictDerivAt 0 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at h3
    have h4 : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n ↦ (h0 n).ne'⟩
    refine (h3.comp h4).congr fun n ↦ ?_
    simp [hD, div_eq_inv_mul]
  have h5 : Tendsto (fun n ↦ ψ (x (h n))) atTop (𝓝 (ψ (x 0))) :=
    ((hψ (x 0)).continuousAt.tendsto.comp (hx.tendsto 0)).comp h1
  have h6 : Tendsto (fun n ↦ K * ((D n / h n) ^ 2 * h n)) atTop (𝓝 0) := by
    simpa using ((h2.pow 2).mul h1).const_mul K
  have h7 : Tendsto (fun n ↦ (φ (x (h n)) - φ (x (h n) - D n)) / h n -
      D n / h n * ψ (x (h n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) h6
    have h8 := abs_taylor_le hφ hψ hK (x (h n)) (-D n)
    rw [← sub_eq_add_neg, neg_sq, abs_sub_comm] at h8
    have h9 : (φ (x (h n)) - φ (x (h n) - D n)) / h n - D n / h n * ψ (x (h n)) =
        (-D n * ψ (x (h n)) - (φ (x (h n) - D n) - φ (x (h n)))) / h n := by ring
    rw [h9, Real.norm_eq_abs, abs_div, abs_of_pos (h0 n), div_le_iff₀ (h0 n)]
    refine h8.trans (le_of_eq ?_)
    have := (h0 n).ne'
    field_simp
  simpa using h7.add (h2.mul h5)

/-- Let `ξ` be a continuous process such that `ξ_u` has the law `ρ` for all `u`, and let
`D_h = ∫_0^h F(ξ_u) du`. Then `𝔼[φ(ξ_h) - φ(ξ_h - D_h)] / h → ∫ F φ' dρ` as `h → 0`. -/
theorem tendsto_integral_drift_increment {K : ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψK : ∀ x, |ψ x| ≤ K) (hψ'K : ∀ x, |ψ' x| ≤ K)
    (hF : Continuous F) (hF2 : Integrable (fun x ↦ F x ^ 2) ρ)
    (hξ : ∀ ω, Continuous fun u ↦ ξ u ω) (hξm : ∀ u, Measurable (ξ u))
    (hlaw : ∀ u, P.map (ξ u) = ρ) {h : ℕ → ℝ} (h0 : ∀ n, 0 < h n) (h1 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (φ (ξ (h n) ω) - φ (ξ (h n) ω - ∫ u in (0 : ℝ)..h n, F (ξ u ω))) / h n ∂P)
      atTop (𝓝 (∫ x, F x * ψ x ∂ρ)) := by
  have hφm : Measurable φ := (continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt).measurable
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦ (hψ x).continuousAt
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hψK 0)
  have hlip (a b : ℝ) : |φ b - φ a| ≤ K * |b - a| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hφ x).hasDerivWithinAt) (fun x _ ↦ hψK x) (Set.mem_univ a) (Set.mem_univ b)
  have hlim : ∫ x, F x * ψ x ∂ρ = ∫ ω, F (ξ 0 ω) * ψ (ξ 0 ω) ∂P := by
    rw [← hlaw 0]
    exact integral_map (hξm 0).aemeasurable (hF.mul hψc).aestronglyMeasurable
  have hF0 : MemLp (fun ω ↦ F (ξ 0 ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq (hF.measurable.comp (hξm 0)).aestronglyMeasurable).2 ?_
    rw [← hlaw 0] at hF2
    exact hF2.comp_measurable (hξm 0)
  rw [hlim]
  have hZm (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ (φ (ξ (h n) ω) - φ (ξ (h n) ω - ∫ u in (0 : ℝ)..h n, F (ξ u ω))) / h n) P := by
    have h2 := (integral_drift_sq_le hF hF2 hξ hξm hlaw (h0 n)).1.aestronglyMeasurable.aemeasurable
    have h3 := (hξm (h n)).aemeasurable (μ := P)
    exact (((hφm.comp_aemeasurable h3).sub (hφm.comp_aemeasurable (h3.sub h2))).div_const
      (h n)).aestronglyMeasurable
  have hle (n : ℕ) (ω : Ω) :
      |(φ (ξ (h n) ω) - φ (ξ (h n) ω - ∫ u in (0 : ℝ)..h n, F (ξ u ω))) / h n| ≤
        K / h n * |∫ u in (0 : ℝ)..h n, F (ξ u ω)| := by
    have h2 := hlip (ξ (h n) ω - ∫ u in (0 : ℝ)..h n, F (ξ u ω)) (ξ (h n) ω)
    rw [sub_sub_cancel] at h2
    rw [abs_div, abs_of_pos (h0 n), div_mul_eq_mul_div]
    have := h0 n
    gcongr
  have hZ (n : ℕ) : MemLp
      (fun ω ↦ (φ (ξ (h n) ω) - φ (ξ (h n) ω - ∫ u in (0 : ℝ)..h n, F (ξ u ω))) / h n) 2 P :=
    (integral_drift_sq_le hF hF2 hξ hξm hlaw (h0 n)).1.of_le_mul (c := K / h n) (hZm n)
      (ae_of_all _ (hle n))
  refine tendsto_integral_of_integral_sq_le (C := K ^ 2 * ∫ x, F x ^ 2 ∂ρ) hZ ?_ (fun n ↦ ?_)
    (ae_of_all _ fun ω ↦ tendsto_drift_increment hφ hψ hψ'K (hξ ω) hF h0 h1)
  · refine hF0.of_le_mul (c := K) ((hF.mul hψc).measurable.comp (hξm 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψK _) (norm_nonneg _)
  · have h2 := integral_drift_sq_le hF hF2 hξ hξm hlaw (h0 n)
    have hn := h0 n
    calc _ ≤ ∫ ω, (K / h n) ^ 2 * (∫ u in (0 : ℝ)..h n, F (ξ u ω)) ^ 2 ∂P := by
          refine integral_mono (hZ n).integrable_sq (h2.1.integrable_sq.const_mul _) fun ω ↦ ?_
          simp only
          rw [← sq_abs, ← sq_abs (∫ u in (0 : ℝ)..h n, F (ξ u ω)), ← mul_pow]
          gcongr
          exact hle n ω
      _ ≤ (K / h n) ^ 2 * (h n ^ 2 * ∫ x, F x ^ 2 ∂ρ) := by
          rw [integral_const_mul]
          gcongr
          exact h2.2
      _ = K ^ 2 * ∫ x, F x ^ 2 ∂ρ := by
          field_simp

/-! ### The stationary equation for a scalar process -/

/-- A continuously differentiable function `ψ` with compact support has a bounded primitive, and `ψ`
and `ψ'` are bounded. -/
private theorem exists_primitive (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : Continuous ψ')
    (hc : HasCompactSupport ψ) :
    ∃ (φ : ℝ → ℝ) (K : ℝ), (∀ x, HasDerivAt φ (ψ x) x) ∧ (∀ x, |φ x| ≤ K) ∧ (∀ x, |ψ x| ≤ K) ∧
      ∀ x, |ψ' x| ≤ K := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦ (hψ x).continuousAt
  have hc' : HasCompactSupport ψ' := by
    rw [show ψ' = deriv ψ from funext fun x ↦ (hψ x).deriv.symm]
    exact hc.deriv
  have hint : Integrable ψ := hψc.integrable_of_hasCompactSupport hc
  obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuous hψc
  obtain ⟨K₂, hK₂⟩ := hc'.exists_bound_of_continuous hψ'
  refine ⟨fun x ↦ ∫ u in (0 : ℝ)..x, ψ u, max (∫ u, |ψ u|) (max K₁ K₂),
    fun x ↦ (hψc.integral_hasStrictDerivAt 0 x).hasDerivAt, fun x ↦ le_max_of_le_left ?_,
    fun x ↦ le_max_of_le_right (le_max_of_le_left (hK₁ x)),
    fun x ↦ le_max_of_le_right (le_max_of_le_right (hK₂ x))⟩
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
    (setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _))

/-- If `Y` has the law `ρ` and `N` is independent of `Y` with the law `N(0, t² v)`, then
`𝔼[φ(Y + N)] = 𝔼[φ(Y + t Z)]`, where `Z` is independent of `Y` and has the law `N(0, v)`. -/
private theorem integral_add_noise {Y N : Ω → ℝ} (hY : Measurable Y) (hN : Measurable N)
    (hYρ : P.map Y = ρ) (v : ℝ≥0) (t : ℝ≥0) (hNv : P.map N = gaussianReal 0 (t ^ 2 * v))
    (hind : IndepFun Y N P) (hφ : Continuous φ) :
    ∫ ω, φ (Y ω + N ω) ∂P = ∫ p, φ (p.1 + t * p.2) ∂(ρ.prod (gaussianReal 0 v)) := by
  have hρ : IsProbabilityMeasure ρ :=
    hYρ ▸ Measure.isProbabilityMeasure_map (μ := P) hY.aemeasurable
  have hc : Continuous fun p : ℝ × ℝ ↦ φ (p.1 + p.2) := by fun_prop
  have h1 : gaussianReal 0 (t ^ 2 * v) = (gaussianReal 0 v).map fun z ↦ (t : ℝ) * z := by
    rw [gaussianReal_map_const_mul, mul_zero]
    rfl
  have h2 : P.map (fun ω ↦ (Y ω, N ω)) =
      (ρ.prod (gaussianReal 0 v)).map (Prod.map id fun z ↦ (t : ℝ) * z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hN.aemeasurable).1 hind, hYρ, hNv,
      h1, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  calc ∫ ω, φ (Y ω + N ω) ∂P = ∫ p, φ (p.1 + p.2) ∂(P.map fun ω ↦ (Y ω, N ω)) :=
        (integral_map (hY.prodMk hN).aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := by
        rw [h2, integral_map (Measurable.aemeasurable (by fun_prop)) hc.aestronglyMeasurable]
        rfl

/-- **The stationary equation.** Let `ξ` be a continuous process such that `ξ_u` has the law `ρ` for
all `u`. Suppose that `ξ_h = ξ_0 + ∫_0^h F(ξ_u) du + N_h` for `h ≥ 0`, where `N_h` is independent of
`ξ_0` and has the law `N(0, h v)`. If `∫ F² dρ < ∞`, then `∫ (F ψ + (v/2) ψ') dρ = 0` for every
continuously differentiable function `ψ` with compact support. -/
theorem integral_drift_mul_add_eq_zero (hF : Continuous F) (hF2 : Integrable (fun x ↦ F x ^ 2) ρ)
    (hξ : ∀ ω, Continuous fun u ↦ ξ u ω) (hξm : ∀ u, Measurable (ξ u))
    (hlaw : ∀ u, P.map (ξ u) = ρ) {N : ℝ≥0 → Ω → ℝ} (hNm : ∀ h, Measurable (N h)) {v : ℝ≥0}
    (hN : ∀ h, P.map (N h) = gaussianReal 0 (h * v)) (hind : ∀ h, IndepFun (ξ 0) (N h) P)
    (heq : ∀ h : ℝ≥0, ∀ᵐ ω ∂P, ξ h ω = ξ 0 ω + (∫ u in (0 : ℝ)..h, F (ξ u ω)) + N h ω)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : Continuous ψ') (hc : HasCompactSupport ψ) :
    ∫ x, (F x * ψ x + v / 2 * ψ' x) ∂ρ = 0 := by
  have hρ : IsProbabilityMeasure ρ :=
    hlaw 0 ▸ Measure.isProbabilityMeasure_map (μ := P) (hξm 0).aemeasurable
  obtain ⟨φ, K, hφ, hφK, hψK, hψ'K⟩ := exists_primitive hψ hψ' hc
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦ (hψ x).continuousAt
  -- the times `h = t²` with `t = 1/(n+1)`
  set t : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1) with ht
  have ht0 (n : ℕ) : 0 < (t n : ℝ) := by
    simp only [ht]
    positivity
  have ht1 : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝 0) := by
    simpa [ht] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := tendsto_integral_drift_increment (P := P) hφ hψ hψK hψ'K hF hF2 hξ hξm hlaw
    (h := fun n ↦ (t n : ℝ) ^ 2) (fun n ↦ pow_pos (ht0 n) 2) (by simpa using ht1.pow 2)
  have h2 := tendsto_integral_gaussian_increment (ρ := ρ) v hφ hψ hψ' hφK hψK hψ'K ht0 ht1
  -- the two quotients cancel, because `ξ` is stationary
  have h3 (n : ℕ) : (∫ ω, (φ (ξ ((t n : ℝ) ^ 2) ω) - φ (ξ ((t n : ℝ) ^ 2) ω -
      ∫ u in (0 : ℝ)..(t n : ℝ) ^ 2, F (ξ u ω))) / (t n : ℝ) ^ 2 ∂P) +
      ((∫ p, φ (p.1 + t n * p.2) ∂(ρ.prod (gaussianReal 0 v))) - ∫ x, φ x ∂ρ) / (t n : ℝ) ^ 2 =
        0 := by
    have h4 : ∫ ω, φ (ξ ((t n : ℝ) ^ 2) ω) ∂P = ∫ x, φ x ∂ρ := by
      rw [← hlaw ((t n : ℝ) ^ 2)]
      exact (integral_map (hξm _).aemeasurable hφc.aestronglyMeasurable).symm
    have h5 : (fun ω ↦ φ (ξ ((t n : ℝ) ^ 2) ω - ∫ u in (0 : ℝ)..(t n : ℝ) ^ 2, F (ξ u ω))) =ᵐ[P]
        fun ω ↦ φ (ξ 0 ω + N (t n ^ 2) ω) := by
      filter_upwards [heq (t n ^ 2)] with ω hω
      rw [NNReal.coe_pow] at hω
      rw [hω]
      congr 1
      ring
    have h6 : Integrable (fun ω ↦ φ (ξ ((t n : ℝ) ^ 2) ω)) P :=
      Integrable.of_bound (hφc.measurable.comp (hξm _)).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ hφK _)
    have h7 : Integrable (fun ω ↦ φ (ξ 0 ω + N (t n ^ 2) ω)) P :=
      Integrable.of_bound (hφc.measurable.comp ((hξm 0).add (hNm _))).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ hφK _)
    rw [integral_div, integral_sub h6 (h7.congr h5.symm), h4, integral_congr_ae h5,
      integral_add_noise (hξm 0) (hNm _) (hlaw 0) v (t n) (hN _) (hind _) hφc]
    ring
  have h8 : ∫ x, F x * ψ x ∂ρ + v / 2 * ∫ x, ψ' x ∂ρ = 0 := by
    refine tendsto_nhds_unique (h1.add h2) ?_
    simp_rw [h3]
    exact tendsto_const_nhds
  have hF1 : Integrable F ρ :=
    ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hF2).integrable one_le_two
  have h9 : Integrable (fun x ↦ F x * ψ x) ρ :=
    hF1.mul_bdd hψc.aestronglyMeasurable (ae_of_all _ hψK)
  have h10 : Integrable (fun x ↦ (v : ℝ) / 2 * ψ' x) ρ :=
    (Integrable.of_bound hψ'.aestronglyMeasurable K (ae_of_all _ hψ'K)).const_mul _
  rw [integral_add h9 h10, integral_const_mul, h8]

end Process

end RWSD
