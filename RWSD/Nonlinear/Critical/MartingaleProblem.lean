module

public import RWSD.Nonlinear.Critical.CanonicalProcess
public import RWSD.Nonlinear.Critical.Generator
public import RWSD.Nonlinear.Critical.Tightness
public import Mathlib.Probability.Martingale.Basic

/-! # The martingale problem for the weak limits

This file contains the first part of the proof of Lemma 3.7 of the manuscript: if the laws of the
interpolated paths converge weakly to a probability measure `Q` on the path space along a sequence
of rows, then `Q` solves the martingale problem for the operator `ℒ`. This means that for every test
function `f` the process

`f(Y_t) - f(Y_0) - ∫_0^t ℒ f(Y_u) du`

is a martingale under `Q`, where `Y` is the canonical process. The increments of this process are
continuous functions on the path space with bounded second moments, so that the expectations
converge, and by Lemma 3.6 the corresponding expectations for the interpolated paths tend to
zero. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### The increments of the martingales -/

/-- The increment `f(w(t)) - f(w(s)) - ∫_s^t ℒ f(w(u)) du`. -/
noncomputable def martingaleIncrement (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (f : Vec d → ℂ)
    (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) : ℂ :=
  f (w t) - f (w s) - ∫ u in (s : ℝ)..t, generator α Sig f (w u.toNNReal)

/-- A probability measure `Q` on the path space solves the martingale problem for `ℒ` if for every
test function `f` the process `f(Y_t) - f(Y_0) - ∫_0^t ℒ f(Y_u) du` is a martingale, where `Y` is
the canonical process with its filtration. -/
def IsMartingaleSolution (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (Q : Measure C(ℝ≥0, Vec d)) :
    Prop :=
  ∀ f : Vec d → ℂ, IsTestFunction f →
    Martingale (fun t w ↦ martingaleIncrement α Sig f 0 t w) (pathFiltration d) Q

theorem continuous_eval_toNNReal :
    Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ p.1 p.2.toNNReal :=
  continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)

theorem intervalIntegrable_generator {f : Vec d → ℂ} (hf : IsTestFunction f) (hα : 0 < α)
    (w : C(ℝ≥0, Vec d)) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ generator α Sig f (w u.toNNReal)) volume a b :=
  ((hf.continuous_generator Sig hα).comp
    (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _

theorem continuous_martingaleIncrement {f : Vec d → ℂ} (hf : IsTestFunction f) (hα : 0 < α)
    (s t : ℝ≥0) : Continuous (martingaleIncrement α Sig f s t) := by
  have h1 : ∀ r : ℝ≥0, Continuous fun w : C(ℝ≥0, Vec d) ↦ f (w r) := fun r ↦
    hf.contDiff.continuous.comp (continuous_eval_const r)
  refine ((h1 t).sub (h1 s)).sub ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (w : C(ℝ≥0, Vec d)) (u : ℝ) ↦ generator α Sig f (w u.toNNReal))
    ((hf.continuous_generator Sig hα).comp continuous_eval_toNNReal) _ _

/-- The increments are additive. -/
theorem martingaleIncrement_add {f : Vec d → ℂ} (hf : IsTestFunction f) (hα : 0 < α)
    (r s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) :
    martingaleIncrement α Sig f r s w + martingaleIncrement α Sig f s t w =
      martingaleIncrement α Sig f r t w := by
  simp only [martingaleIncrement]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_generator hf hα w r s) (intervalIntegrable_generator hf hα w s t)]
  ring

/-! ### Second moments -/

/-- The inequality of Cauchy and Schwarz: `(∫_a^b g)² ≤ (b - a) ∫_a^b g²`. -/
private theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, g u) ^ 2 ≤ (b - a) * ∫ u in a..b, g u ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  set I := ∫ u in a..b, g u with hI
  have hL : 0 < b - a := sub_pos.2 hab'
  have h1 : 0 ≤ ∫ u in a..b, (g u - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun u _ ↦ sq_nonneg _
  have h2 : ∫ u in a..b, (g u - I / (b - a)) ^ 2 =
      (∫ u in a..b, g u ^ 2) - I ^ 2 / (b - a) := by
    have e1 : ∀ u, (g u - I / (b - a)) ^ 2 =
        g u ^ 2 - 2 * (I / (b - a)) * g u + (I / (b - a)) ^ 2 := fun u ↦ by ring
    have c1 : Continuous fun u ↦ g u ^ 2 := hg.pow 2
    have c2 : Continuous fun u ↦ 2 * (I / (b - a)) * g u := continuous_const.mul hg
    have c3 : Continuous fun u ↦ g u ^ 2 - 2 * (I / (b - a)) * g u := c1.sub c2
    simp_rw [e1]
    rw [intervalIntegral.integral_add (c3.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, ← hI]
    field_simp
    ring
  rw [h2, sub_nonneg, div_le_iff₀ hL] at h1
  linarith

/-- If `𝔼(1 + ‖Y_u‖)² ≤ K` for all `u`, then `𝔼 ∫_s^t (1 + ‖Y_u‖)² du ≤ (t - s) K`. -/
theorem lintegral_intervalIntegral_sq_le {μ : Measure C(ℝ≥0, Vec d)} [IsProbabilityMeasure μ]
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂μ ≤ ENNReal.ofReal K) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫⁻ w, ENNReal.ofReal (∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2) ∂μ ≤
      ENNReal.ofReal ((t - s) * K) := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hc : Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ (1 + ‖p.1 p.2.toNNReal‖) ^ 2 :=
    (continuous_const.add continuous_eval_toNNReal.norm).pow 2
  have h1 : ∀ w : C(ℝ≥0, Vec d), ENNReal.ofReal (∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2) =
      ∫⁻ u in Set.Ioc (s : ℝ) t, ENNReal.ofReal ((1 + ‖w u.toNNReal‖) ^ 2) := by
    intro w
    have h2 : Continuous fun u : ℝ ↦ (1 + ‖w u.toNNReal‖) ^ 2 :=
      (continuous_const.add (w.continuous.comp continuous_real_toNNReal).norm).pow 2
    have h3 : IntegrableOn (fun u : ℝ ↦ (1 + ‖w u.toNNReal‖) ^ 2) (Set.Ioc s t) volume :=
      (h2.intervalIntegrable _ _).1
    rw [intervalIntegral.integral_of_le hst']
    exact ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun _ ↦ sq_nonneg _)
  simp_rw [h1]
  rw [lintegral_lintegral_swap
    (f := fun (w : C(ℝ≥0, Vec d)) (u : ℝ) ↦ ENNReal.ofReal ((1 + ‖w u.toNNReal‖) ^ 2))
    hc.measurable.ennreal_ofReal.aemeasurable]
  calc ∫⁻ u in Set.Ioc (s : ℝ) t, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u.toNNReal‖) ^ 2) ∂μ
      ≤ ∫⁻ _ in Set.Ioc (s : ℝ) t, ENNReal.ofReal K := lintegral_mono fun u ↦ hK _
    _ = ENNReal.ofReal ((t - s) * K) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hK0, mul_comm]

/-- If `𝔼(1 + ‖Y_u‖)² ≤ K` for all `u`, then the increments of the martingales before a time `T`
have bounded second moments. -/
theorem exists_lintegral_martingaleIncrement_sq_le {f : Vec d → ℂ} (hf : IsTestFunction f)
    (hα : 0 < α) (hα1 : α < 1) {K : ℝ} (hK0 : 0 ≤ K) (T : ℝ≥0) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ μ : Measure C(ℝ≥0, Vec d), IsProbabilityMeasure μ →
      (∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂μ ≤ ENNReal.ofReal K) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫⁻ w, ENNReal.ofReal (‖martingaleIncrement α Sig f s t w‖ ^ 2) ∂μ ≤ ENNReal.ofReal K' := by
  obtain ⟨C, hC0, hC, -, -⟩ := hf.exists_bound
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.exists_norm_generator_le Sig hα hα1
  refine ⟨8 * C ^ 2 + 2 * C₁ ^ 2 * T * (T * K), by positivity, fun μ hμ hK s t hst htT ↦ ?_⟩
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst'
  have htT' : (t : ℝ) - s ≤ T := by
    have h1 : (t : ℝ) ≤ T := by exact_mod_cast htT
    linarith [s.coe_nonneg]
  have h1 : ∀ w : C(ℝ≥0, Vec d), ‖martingaleIncrement α Sig f s t w‖ ^ 2 ≤
      8 * C ^ 2 + 2 * C₁ ^ 2 * (t - s) * ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2 := by
    intro w
    have hcw : Continuous fun u : ℝ ↦ 1 + ‖w u.toNNReal‖ :=
      continuous_const.add (w.continuous.comp continuous_real_toNNReal).norm
    have h2 : ‖∫ u in (s : ℝ)..t, generator α Sig f (w u.toNNReal)‖ ≤
        C₁ * ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.norm_integral_le_of_norm_le hst' (ae_of_all _ fun u _ ↦ hC₁ _)
        ((continuous_const.mul hcw).intervalIntegrable _ _)
    have h3 : ‖martingaleIncrement α Sig f s t w‖ ≤
        2 * C + C₁ * ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) h2)
      linarith [hC (w t), hC (w s)]
    have h4 := sq_intervalIntegral_le hcw hst'
    set I := ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) with hI
    calc ‖martingaleIncrement α Sig f s t w‖ ^ 2 ≤ (2 * C + C₁ * I) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ 8 * C ^ 2 + 2 * C₁ ^ 2 * I ^ 2 := by linarith [sq_nonneg (2 * C - C₁ * I)]
      _ ≤ 8 * C ^ 2 + 2 * C₁ ^ 2 *
            ((t - s) * ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2) := by gcongr
      _ = _ := by ring
  have hI0 : ∀ w : C(ℝ≥0, Vec d), 0 ≤ ∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2 := fun w ↦
    intervalIntegral.integral_nonneg hst' fun u _ ↦ sq_nonneg _
  calc ∫⁻ w, ENNReal.ofReal (‖martingaleIncrement α Sig f s t w‖ ^ 2) ∂μ
      ≤ ∫⁻ w, (ENNReal.ofReal (8 * C ^ 2) + ENNReal.ofReal (2 * C₁ ^ 2 * (t - s)) *
          ENNReal.ofReal (∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2)) ∂μ := by
        refine lintegral_mono fun w ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (hI0 w))]
        exact ENNReal.ofReal_le_ofReal (h1 w)
    _ = ENNReal.ofReal (8 * C ^ 2) + ENNReal.ofReal (2 * C₁ ^ 2 * (t - s)) *
          ∫⁻ w, ENNReal.ofReal (∫ u in (s : ℝ)..t, (1 + ‖w u.toNNReal‖) ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (8 * C ^ 2) + ENNReal.ofReal (2 * C₁ ^ 2 * (t - s)) *
          ENNReal.ofReal ((t - s) * K) := by
        gcongr
        exact lintegral_intervalIntegral_sq_le hK0 hK hst
    _ = ENNReal.ofReal (8 * C ^ 2 + 2 * C₁ ^ 2 * (t - s) * ((t - s) * K)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

/-! ### The estimate for the interpolated paths -/

namespace DiffusionScheme

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℕ → Filtration ℕ m0}
  {G U : ℕ → ℕ → Ω → Vec d}

/-- `𝔼(1 + ‖W(u)‖)² ≤ K` for the interpolated paths of all rows and all times `u`. -/
theorem exists_lintegral_path_sq_le [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ u : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖path G n ω u‖) ^ 2) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_one_add_norm_sq_le
  refine ⟨K + K, by positivity, fun n hn u ↦ ?_⟩
  set j := lastIndex n u with hj
  have hnj : n ≤ j := le_lastIndex n u.2
  have i1 := h.integrable_one_add_norm_sq hn hnj
  have i2 := h.integrable_one_add_norm_sq hn (hnj.trans j.le_succ)
  have h1 : ∀ ω, (1 + ‖path G n ω u‖) ^ 2 ≤
      (1 + ‖G n j ω‖) ^ 2 + (1 + ‖G n (j + 1) ω‖) ^ 2 := by
    intro ω
    set θ := stepWeight n j u with hθ
    have h2 : path G n ω u = (1 - θ) • G n j ω + θ • G n (j + 1) ω := by
      rw [path_apply_lastIndex, sub_smul, one_smul, smul_sub]
      abel
    have hθ0 : 0 ≤ θ := stepWeight_nonneg _ _ _
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 (stepWeight_le_one _ _ _)
    have h3 : ‖path G n ω u‖ ≤ (1 - θ) * ‖G n j ω‖ + θ * ‖G n (j + 1) ω‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]
    rcases le_total ‖G n j ω‖ ‖G n (j + 1) ω‖ with h4 | h4
    · have h5 : ‖path G n ω u‖ ≤ ‖G n (j + 1) ω‖ := by nlinarith
      have h6 : (1 + ‖path G n ω u‖) ^ 2 ≤ (1 + ‖G n (j + 1) ω‖) ^ 2 := by gcongr
      linarith [sq_nonneg (1 + ‖G n j ω‖)]
    · have h5 : ‖path G n ω u‖ ≤ ‖G n j ω‖ := by nlinarith
      have h6 : (1 + ‖path G n ω u‖) ^ 2 ≤ (1 + ‖G n j ω‖) ^ 2 := by gcongr
      linarith [sq_nonneg (1 + ‖G n (j + 1) ω‖)]
  calc ∫⁻ ω, ENNReal.ofReal ((1 + ‖path G n ω u‖) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((1 + ‖G n j ω‖) ^ 2 + (1 + ‖G n (j + 1) ω‖) ^ 2) ∂P :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h1 ω)
    _ = ENNReal.ofReal (∫ ω, ((1 + ‖G n j ω‖) ^ 2 + (1 + ‖G n (j + 1) ω‖) ^ 2) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (i1.add i2)
          (ae_of_all _ fun ω ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal (K + K) := by
        rw [integral_add i1 i2]
        exact ENNReal.ofReal_le_ofReal (add_le_add (hK n hn j hnj)
          (hK n hn (j + 1) (hnj.trans j.le_succ)))

/-- `𝔼‖G_{j+1} - G_j‖ ≤ ε` for all large indices. -/
theorem exists_integral_norm_increment_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ j ≥ n, ∫ ω, ‖G n (j + 1) ω - G n j ω‖ ∂P ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := h.exists_integral_increment_sq_le hα hα1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (K / ε ^ 2)
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn j hj ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have i1 := (h.memLp_two_increment hn1 hj).integrable_norm_pow two_ne_zero
  have h1 : K * ((j : ℝ) + 1)⁻¹ ≤ ε ^ 2 := by
    have h2 : (n₀ : ℝ) ≤ j := by exact_mod_cast ((le_max_left _ _).trans hn).trans hj
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn₀
    nlinarith [sq_nonneg ε]
  calc ∫ ω, ‖G n (j + 1) ω - G n j ω‖ ∂P
      ≤ ∫ ω, (ε / 2 + (2 * ε)⁻¹ * ‖G n (j + 1) ω - G n j ω‖ ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_const _).add (i1.const_mul _)) (ae_of_all _ fun ω ↦ ?_)
        set x := ‖G n (j + 1) ω - G n j ω‖ with hx
        have h2 : 0 ≤ (2 * ε)⁻¹ * (x - ε) ^ 2 := by positivity
        have h3 : (2 * ε)⁻¹ * (x - ε) ^ 2 = ε / 2 + (2 * ε)⁻¹ * x ^ 2 - x := by
          field_simp
          ring
        simp only
        linarith
    _ = ε / 2 + (2 * ε)⁻¹ * ∫ ω, ‖G n (j + 1) ω - G n j ω‖ ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul]
        simp
    _ ≤ ε / 2 + (2 * ε)⁻¹ * ε ^ 2 := by
        gcongr
        exact (hK n hn1 j hj).trans h1
    _ = ε := by
        field_simp
        ring

/-- Let `Ψ` be a bounded random variable that is determined by the past at the time `j`. Then
`𝔼[Ψ (Y - 𝔼[Y | ℱ_j])] = 0`. -/
private theorem integral_smul_sub_condExp [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) {Ψ : Ω → ℝ} (hΨ : Measurable[m] Ψ) {B : ℝ} (hB : ∀ ω, |Ψ ω| ≤ B) {Y : Ω → ℂ}
    (hY : Integrable Y P) :
    Integrable (fun ω ↦ Ψ ω • (Y ω - (P[Y | m]) ω)) P ∧
      ∫ ω, Ψ ω • (Y ω - (P[Y | m]) ω) ∂P = 0 := by
  have hΨm : AEStronglyMeasurable[m0] Ψ P := (hΨ.mono hm le_rfl).aestronglyMeasurable
  have i1 : Integrable (fun ω ↦ Ψ ω • Y ω) P := hY.bdd_smul B hΨm (ae_of_all _ hB)
  have i2 : Integrable (fun ω ↦ Ψ ω • (P[Y | m]) ω) P :=
    integrable_condExp.bdd_smul B hΨm (ae_of_all _ hB)
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := P)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hΨ.stronglyMeasurable i1 hY
  simp_rw [smul_sub]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, sub_eq_zero, ← integral_condExp hm]
  exact integral_congr_ae h1

/-- Let `f` be a test function and let `s ≤ t`. Let `W` be the interpolated path of the row `n`, and
let `Ψ` be a random variable that is bounded by `B` and determined by the past at the time
`m(n, s) + 1`; for instance, a bounded function of the path up to the time `s`. Then the
expectations of `Ψ (f(W(t)) - f(W(s)) - ∫_s^t ℒ f(W(u)) du)` tend to zero as `n → ∞`, uniformly in
`Ψ`. -/
theorem exists_norm_integral_martingaleIncrement_le [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {f : Vec d → ℂ}
    (hf : IsTestFunction f) {s t : ℝ≥0} (hst : s ≤ t) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ Ψ : Ω → ℝ, Measurable[𝓕 n (lastIndex n s + 1)] Ψ →
      (∀ ω, |Ψ ω| ≤ B) →
      ‖∫ ω, Ψ ω • martingaleIncrement α Sig f s t (path G n ω) ∂P‖ ≤ ε := by
  obtain ⟨C, hC0, -, hC1, -⟩ := hf.exists_bound
  set ε₁ := ε / ((B + 1) * (4 * C + 2)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨n₁, hn₁, H₁⟩ := h.exists_generator_error_le hα hα1 hf t.2 hε₁0
  obtain ⟨n₂, hn₂, H₂⟩ := h.exists_integral_norm_increment_le hα hα1 hε₁0
  refine ⟨max n₁ n₂, hn₁.trans (le_max_left _ _), fun n hn Ψ hΨ hΨB ↦ ?_⟩
  have hn1 : 1 ≤ n := (hn₁.trans (le_max_left _ _)).trans hn
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  set a := lastIndex n s with ha
  set b := lastIndex n t with hb
  have hna : n ≤ a := le_lastIndex n s.2
  have hab : a ≤ b := lastIndex_mono n s.2 hst'
  obtain ⟨X, hX, hXε, hle⟩ := H₁ n ((le_max_left _ _).trans hn)
  set p : ℕ → Ω → ℂ := fun j ↦ P[fun ω ↦ f (G n (j + 1) ω) - f (G n j ω) | 𝓕 n j] with hp
  set D : ℕ → Ω → ℂ := fun j ω ↦ (f (G n (j + 1) ω) - f (G n j ω)) - p j ω with hD
  have hY : ∀ j ≥ n, Integrable (fun ω ↦ f (G n (j + 1) ω) - f (G n j ω)) P := fun j hj ↦
    h.integrable_comp_sub hf hj (hj.trans j.le_succ)
  -- the martingale part
  have hDΨ : ∀ j ∈ Finset.Ico (a + 1) (b + 1), Integrable (fun ω ↦ Ψ ω • D j ω) P ∧
      ∫ ω, Ψ ω • D j ω ∂P = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact integral_smul_sub_condExp ((𝓕 n).le j) (hΨ.mono ((𝓕 n).mono hj.1) le_rfl) hΨB
      (hY j (by omega))
  -- the remainder
  set R : Ω → ℂ := fun ω ↦ martingaleIncrement α Sig f s t (path G n ω) -
    ∑ j ∈ Finset.Ico (a + 1) (b + 1), D j ω with hR
  have hRle : ∀ ω, ‖R ω‖ ≤ C * ‖G n (b + 1) ω - G n b ω‖ + C * ‖G n (a + 1) ω - G n a ω‖ +
      2 * X ω + ‖p b ω‖ + ‖p a ω‖ := by
    intro ω
    set It := ∫ u in (0 : ℝ)..t, generator α Sig f (path G n ω u.toNNReal) with hIt
    set Is := ∫ u in (0 : ℝ)..s, generator α Sig f (path G n ω u.toNNReal) with hIs
    have h1 := hle ω _ (isBetween_path G n ω) t t.2 le_rfl
      (intervalIntegrable_generator_path hf hα G n ω _ _)
    have h2 := hle ω _ (isBetween_path G n ω) s s.2 hst'
      (intervalIntegrable_generator_path hf hα G n ω _ _)
    have h3 : ∫ u in (s : ℝ)..t, generator α Sig f (path G n ω u.toNNReal) = It - Is :=
      (intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_generator_path hf hα G n ω _ _)
        (intervalIntegrable_generator_path hf hα G n ω _ _)).symm
    have h4 : ∑ j ∈ Finset.Ico (a + 1) (b + 1), D j ω = f (G n (b + 1) ω) - f (G n (a + 1) ω) -
        ((∑ j ∈ Finset.Ico n b, p j ω + p b ω) - (∑ j ∈ Finset.Ico n a, p j ω + p a ω)) := by
      rw [← Finset.sum_Ico_succ_top (hna.trans hab), ← Finset.sum_Ico_succ_top hna,
        ← Finset.sum_Ico_consecutive (fun j ↦ p j ω) (hna.trans a.le_succ)
          (Nat.succ_le_succ hab), add_sub_cancel_left, Finset.sum_sub_distrib,
        Finset.sum_Ico_sub (fun j ↦ f (G n j ω)) (Nat.succ_le_succ hab)]
    have h5 : R ω = (f (path G n ω t) - f (G n (b + 1) ω)) -
        (f (path G n ω s) - f (G n (a + 1) ω)) + (∑ j ∈ Finset.Ico n b, p j ω - It) -
        (∑ j ∈ Finset.Ico n a, p j ω - Is) + p b ω - p a ω := by
      simp only [hR, martingaleIncrement]
      rw [h3, h4]
      ring
    have h6 : ∀ r : ℝ≥0, ‖f (path G n ω r) - f (G n (lastIndex n r + 1) ω)‖ ≤
        C * ‖G n (lastIndex n r + 1) ω - G n (lastIndex n r) ω‖ := fun r ↦
      (hf.norm_sub_le hC1 _ _).trans (by gcongr; exact norm_path_sub_succ_le G n r ω)
    rw [h5]
    calc _ ≤ ‖f (path G n ω t) - f (G n (b + 1) ω)‖ + ‖f (path G n ω s) - f (G n (a + 1) ω)‖ +
          ‖∑ j ∈ Finset.Ico n b, p j ω - It‖ + ‖∑ j ∈ Finset.Ico n a, p j ω - Is‖ +
          ‖p b ω‖ + ‖p a ω‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
              (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by linarith [h6 t, h6 s]
  have hpi : ∀ j, Integrable (p j) P := fun j ↦ integrable_condExp
  have hΔ : ∀ j ≥ n, Integrable (fun ω ↦ ‖G n (j + 1) ω - G n j ω‖) P := fun j hj ↦
    ((h.memLp_two_increment hn1 hj).integrable one_le_two).norm
  have hpε : ∀ j ≥ n, ∫ ω, ‖p j ω‖ ∂P ≤ C * ε₁ := by
    intro j hj
    calc ∫ ω, ‖p j ω‖ ∂P ≤ ∫ ω, ‖f (G n (j + 1) ω) - f (G n j ω)‖ ∂P := integral_norm_condExp_le _
      _ ≤ ∫ ω, C * ‖G n (j + 1) ω - G n j ω‖ ∂P :=
          integral_mono (hY j hj).norm ((hΔ j hj).const_mul C) fun ω ↦ hf.norm_sub_le hC1 _ _
      _ ≤ C * ε₁ := by
          rw [integral_const_mul]
          gcongr
          exact H₂ n ((le_max_right _ _).trans hn) j hj
  have hnb : n ≤ b := hna.trans hab
  have i1 := (hΔ b hnb).const_mul C
  have i2 := (hΔ a hna).const_mul C
  have i3 := hX.const_mul 2
  have hbound : Integrable (fun ω ↦ C * ‖G n (b + 1) ω - G n b ω‖ + C * ‖G n (a + 1) ω - G n a ω‖ +
      2 * X ω + ‖p b ω‖ + ‖p a ω‖) P :=
    (((i1.add i2).add i3).add (hpi b).norm).add (hpi a).norm
  have hboundint : ∫ ω, (C * ‖G n (b + 1) ω - G n b ω‖ + C * ‖G n (a + 1) ω - G n a ω‖ +
      2 * X ω + ‖p b ω‖ + ‖p a ω‖) ∂P ≤ (4 * C + 2) * ε₁ := by
    have e1 := integral_add' (((i1.add i2).add i3).add (hpi b).norm) (hpi a).norm
    have e2 := integral_add' ((i1.add i2).add i3) (hpi b).norm
    have e3 := integral_add' (i1.add i2) i3
    have e4 := integral_add' i1 i2
    refine (le_of_eq e1).trans ?_
    rw [e2, e3, e4, integral_const_mul, integral_const_mul, integral_const_mul]
    have h7 := mul_le_mul_of_nonneg_left (H₂ n ((le_max_right _ _).trans hn) b hnb) hC0
    have h8 := mul_le_mul_of_nonneg_left (H₂ n ((le_max_right _ _).trans hn) a hna) hC0
    linarith [hpε b hnb, hpε a hna]
  -- conclusion
  have hRm : AEStronglyMeasurable R P := by
    refine ((continuous_martingaleIncrement hf hα s t).comp_aestronglyMeasurable
      (h.measurable_path n).aestronglyMeasurable).sub
      (Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    exact ((hY j (by omega)).sub (hpi j)).aestronglyMeasurable
  have hΨR : Integrable (fun ω ↦ Ψ ω • R ω) P :=
    (hbound.mono' hRm (ae_of_all _ hRle)).bdd_smul B
      (hΨ.mono ((𝓕 n).le _) le_rfl).aestronglyMeasurable (ae_of_all _ hΨB)
  have e1 : ∀ ω, Ψ ω • martingaleIncrement α Sig f s t (path G n ω) =
      Ψ ω • R ω + ∑ j ∈ Finset.Ico (a + 1) (b + 1), Ψ ω • D j ω := by
    intro ω
    rw [← Finset.smul_sum, ← smul_add, hR]
    simp only [sub_add_cancel]
  simp_rw [e1]
  rw [integral_add hΨR (integrable_finsetSum _ fun j hj ↦ (hDΨ j hj).1),
    integral_finsetSum _ fun j hj ↦ (hDΨ j hj).1, Finset.sum_eq_zero fun j hj ↦ (hDΨ j hj).2,
    add_zero]
  calc ‖∫ ω, Ψ ω • R ω ∂P‖ ≤ ∫ ω, B * (C * ‖G n (b + 1) ω - G n b ω‖ +
        C * ‖G n (a + 1) ω - G n a ω‖ + 2 * X ω + ‖p b ω‖ + ‖p a ω‖) ∂P := by
        refine norm_integral_le_of_norm_le (hbound.const_mul B) (ae_of_all _ fun ω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        · exact hΨB ω
        · exact hRle ω
    _ ≤ B * ((4 * C + 2) * ε₁) := by
        rw [integral_const_mul]
        gcongr
    _ ≤ (B + 1) * ((4 * C + 2) * ε₁) := by gcongr; linarith
    _ = ε := by
        rw [hε₁]
        field_simp

/-! ### The martingale problem for the limit -/

private theorem measurable_comp_pi {Ω' ι : Type*} {m : MeasurableSpace Ω'} {ψ : (ι → Vec d) → ℝ}
    (hψ : Measurable ψ) {Z : ι → Ω' → Vec d} (hZ : ∀ i, Measurable (Z i)) :
    Measurable fun ω ↦ ψ fun i ↦ Z i ω :=
  hψ.comp (measurable_pi_lambda _ hZ)

/-- The law of the interpolated path of the row `n`. -/
noncomputable def pathLaw [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) (n : ℕ) :
    ProbabilityMeasure C(ℝ≥0, Vec d) :=
  ⟨P.map (path G n), Measure.isProbabilityMeasure_map (h.measurable_path n).aemeasurable⟩

theorem lintegral_pathLaw [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) (n : ℕ)
    {g : C(ℝ≥0, Vec d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂(h.pathLaw n : Measure C(ℝ≥0, Vec d)) = ∫⁻ ω, g (path G n ω) ∂P :=
  lintegral_map hg (h.measurable_path n)

theorem integral_pathLaw [IsProbabilityMeasure P] (h : DiffusionScheme P 𝓕 α Sig G U) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : C(ℝ≥0, Vec d) → E}
    (hg : StronglyMeasurable g) :
    ∫ w, g w ∂(h.pathLaw n : Measure C(ℝ≥0, Vec d)) = ∫ ω, g (path G n ω) ∂P :=
  integral_map (h.measurable_path n).aemeasurable hg.aestronglyMeasurable

/-- The weak limits of the laws of the interpolated paths satisfy `𝔼(1 + ‖Y_u‖)² ≤ K` for all
`u`. -/
theorem exists_lintegral_sq_le_of_tendsto [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) {φ : ℕ → ℕ} (hφ1 : ∀ k, 1 ≤ φ k)
    {Q : ProbabilityMeasure C(ℝ≥0, Vec d)}
    (hQ : Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2)
      ∂(Q : Measure C(ℝ≥0, Vec d)) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := h.exists_lintegral_path_sq_le
  refine ⟨K, hK0, fun u ↦ ?_⟩
  have hc : Continuous fun w : C(ℝ≥0, Vec d) ↦ (1 + ‖w u‖) ^ 2 :=
    (continuous_const.add (continuous_eval_const (F := C(ℝ≥0, Vec d)) u).norm).pow 2
  refine lintegral_ofReal_le_of_tendsto hQ hc (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  rw [h.lintegral_pathLaw _ hc.measurable.ennreal_ofReal]
  exact hK (φ k) (hφ1 k) u

/-- The first part of **Lemma 3.7** of the manuscript: the weak limits of the laws of the
interpolated paths solve the martingale problem for the operator `ℒ`. -/
theorem isMartingaleSolution_of_tendsto [IsProbabilityMeasure P]
    (h : DiffusionScheme P 𝓕 α Sig G U) (hα : 0 < α) (hα1 : α < 1) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ k, 1 ≤ φ k) {Q : ProbabilityMeasure C(ℝ≥0, Vec d)}
    (hQ : Tendsto (fun k ↦ h.pathLaw (φ k)) atTop (𝓝 Q)) :
    IsMartingaleSolution α Sig (Q : Measure C(ℝ≥0, Vec d)) := by
  intro f hf
  obtain ⟨K, hK0, hK⟩ := h.exists_lintegral_path_sq_le
  have hKk : ∀ k, ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2)
      ∂(h.pathLaw (φ k) : Measure C(ℝ≥0, Vec d)) ≤ ENNReal.ofReal K := by
    intro k u
    have hc : Continuous fun w : C(ℝ≥0, Vec d) ↦ (1 + ‖w u‖) ^ 2 :=
      (continuous_const.add (continuous_eval_const (F := C(ℝ≥0, Vec d)) u).norm).pow 2
    rw [h.lintegral_pathLaw _ hc.measurable.ennreal_ofReal]
    exact hK (φ k) (hφ1 k) u
  -- integrability of the increments
  have hint : ∀ {s t : ℝ≥0}, s ≤ t → Integrable (martingaleIncrement α Sig f s t)
      (Q : Measure C(ℝ≥0, Vec d)) := by
    intro s t hst
    obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_martingaleIncrement_sq_le (Sig := Sig) hf hα hα1
      hK0 t
    exact (tendsto_integral_of_lintegral_sq_le hQ (continuous_martingaleIncrement hf hα s t) hK'0
      fun k ↦ hK' _ inferInstance (hKk k) s t hst le_rfl).1.integrable one_le_two
  -- the increments are orthogonal to the past
  have hcond : ∀ {s t : ℝ≥0}, s ≤ t → (Q : Measure C(ℝ≥0, Vec d))[martingaleIncrement α Sig f s t |
      pathFiltration d s] =ᵐ[(Q : Measure C(ℝ≥0, Vec d))] 0 := by
    intro s t hst
    refine condExp_eq_zero_of_forall_finset (hint hst) fun J ψ ↦ ?_
    obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_martingaleIncrement_sq_le (Sig := Sig) hf hα hα1
      hK0 t
    have hψc : Continuous fun w : C(ℝ≥0, Vec d) ↦ ψ (fun u ↦ w u) :=
      ψ.continuous.comp (continuous_pi fun u ↦ continuous_eval_const (F := C(ℝ≥0, Vec d)) _)
    have hc : Continuous fun w : C(ℝ≥0, Vec d) ↦
        ψ (fun u ↦ w u) • martingaleIncrement α Sig f s t w :=
      hψc.smul (continuous_martingaleIncrement hf hα s t)
    have h1 := (tendsto_integral_of_lintegral_sq_le hQ hc (K := ‖ψ‖ ^ 2 * K') (by positivity)
      fun k ↦ ?_).2.2
    · refine tendsto_nhds_unique h1 ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, -, hn₀⟩ := h.exists_norm_integral_martingaleIncrement_le hα hα1 hf hst
        (norm_nonneg ψ) (half_pos hε)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hφ.eventually (eventually_ge_atTop n₀))
      refine ⟨k₀, fun k hk ↦ ?_⟩
      rw [dist_zero_right, h.integral_pathLaw _ hc.stronglyMeasurable]
      refine (hn₀ (φ k) (hk₀ k hk) (fun ω ↦ ψ fun u ↦ path G (φ k) ω u) ?_
        fun ω ↦ ψ.norm_coe_le_norm _).trans_lt (half_lt_self hε)
      refine measurable_comp_pi ψ.continuous.measurable fun u ↦ ?_
      refine measurable_path_apply (h.measurable (φ k))
        ((le_lastIndex _ s.2).trans (Nat.le_succ _)) ?_
      have h2 : ((u : Set.Iic s) : ℝ≥0) ≤ s := (u : Set.Iic s).2
      exact (NNReal.coe_le_coe.2 h2).trans (lt_clock_lastIndex_succ_sub _ s.2).le
    · calc ∫⁻ w, ENNReal.ofReal (‖ψ (fun u ↦ w u) • martingaleIncrement α Sig f s t w‖ ^ 2)
            ∂(h.pathLaw (φ k) : Measure C(ℝ≥0, Vec d))
          ≤ ∫⁻ w, ENNReal.ofReal (‖ψ‖ ^ 2) *
              ENNReal.ofReal (‖martingaleIncrement α Sig f s t w‖ ^ 2)
              ∂(h.pathLaw (φ k) : Measure C(ℝ≥0, Vec d)) := by
            refine lintegral_mono fun w ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), norm_smul, mul_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            exact ψ.norm_coe_le_norm _
        _ ≤ ENNReal.ofReal (‖ψ‖ ^ 2) * ENNReal.ofReal K' := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact hK' _ inferInstance (hKk k) s t hst le_rfl
        _ = ENNReal.ofReal (‖ψ‖ ^ 2 * K') := (ENNReal.ofReal_mul (by positivity)).symm
  -- conclusion
  have hadapted : ∀ t : ℝ≥0,
      StronglyMeasurable[pathFiltration d t] (martingaleIncrement α Sig f 0 t) := by
    intro t
    have h1 : ∀ r ≤ t, StronglyMeasurable[pathFiltration d t] fun w : C(ℝ≥0, Vec d) ↦ f (w r) :=
      fun r hr ↦ hf.contDiff.continuous.comp_stronglyMeasurable
        (measurable_eval_pathFiltration hr).stronglyMeasurable
    exact ((h1 t le_rfl).sub (h1 0 zero_le)).sub
      (stronglyMeasurable_integral_eval (hf.continuous_generator Sig hα) t)
  refine ⟨hadapted, fun s t hst ↦ ?_⟩
  have e1 : martingaleIncrement α Sig f 0 t =
      martingaleIncrement α Sig f 0 s + martingaleIncrement α Sig f s t := by
    funext w
    exact (martingaleIncrement_add hf hα 0 s t w).symm
  change (Q : Measure C(ℝ≥0, Vec d))[martingaleIncrement α Sig f 0 t | pathFiltration d s] =ᵐ[_]
    martingaleIncrement α Sig f 0 s
  rw [e1]
  filter_upwards [condExp_add (hint zero_le) (hint hst) (pathFiltration d s), hcond hst]
    with w h1 h2
  rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero,
    condExp_of_stronglyMeasurable ((pathFiltration d).le s) (hadapted s) (hint zero_le)]

end DiffusionScheme

end RWSD
