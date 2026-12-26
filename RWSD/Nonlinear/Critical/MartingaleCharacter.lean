module

public import RWSD.Nonlinear.Critical.Exponential
public import RWSD.Nonlinear.Critical.MartingaleProblem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The martingale part of a solution of the martingale problem

Let `Q` be a solution of the martingale problem for `ℒ` on the path space, with bounded second
moments, and let `Y` be the canonical process. We show that for `s ≤ t`, `ξ ∈ ℝ^d` and every event
`A` of the past at the time `s`,

`𝔼[exp(i⟨N, ξ⟩); A] = exp(-(t - s) v(ξ)) Q(A)`, where `N = Y_t - Y_s - ∫_s^t F(Y_u) du`

and `v(ξ) = (1/2) ⟨ξ, Sig ξ⟩`. It follows that `N` has the law `N(0, (t - s) Sig)` and is
independent of the past.

For the proof let `e_ξ(x) = exp(i⟨x, ξ⟩)`, `c_u = v(ξ) - i⟨F(Y_u), ξ⟩` and
`A_u = exp(∫_s^u c_r dr)`. Since `ℒ e_ξ(Y_u) = -c_u e_ξ(Y_u)`, an integration by parts yields

`e_ξ(Y_t) A_t - e_ξ(Y_s) = M_{s,t} + ∫_s^t c_u A_u M_{u,t} du`,

where `M_{u,t}` are the increments of the martingale that belongs to `e_ξ`. The random variables
`c_u A_u` are determined by the past at the time `u`, and therefore the expectation of the
right-hand side, multiplied by a bounded random variable that is determined by the past at the time
`s`, vanishes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### An integration by parts -/

/-- For continuous functions `x` and `c` let `A(u) = exp(∫_s^u c)`. Then `x(t) A(t) - x(s)` is equal
to `m(s) + ∫_s^t c(u) A(u) m(u) du`, where `m(u) = x(t) - x(u) + ∫_u^t c x`. -/
theorem mul_exp_integral_sub {x c : ℝ → ℂ} (hx : Continuous x) (hc : Continuous c) (s t : ℝ) :
    x t * Complex.exp (∫ r in s..t, c r) - x s = (x t - x s + ∫ r in s..t, c r * x r) +
      ∫ u in s..t, c u * Complex.exp (∫ r in s..u, c r) *
        (x t - x u + ∫ r in u..t, c r * x r) := by
  have hcx : Continuous fun r ↦ c r * x r := hc.mul hx
  have h1 : ∀ u, HasDerivAt (fun u ↦ ∫ r in s..u, c r) (c u) u := fun u ↦
    (hc.integral_hasStrictDerivAt s u).hasDerivAt
  have h2 : ∀ u, HasDerivAt (fun u ↦ ∫ r in s..u, c r * x r) (c u * x u) u := fun u ↦
    (hcx.integral_hasStrictDerivAt s u).hasDerivAt
  have h3 : ∀ u, ∫ r in u..t, c r * x r = (∫ r in s..t, c r * x r) - ∫ r in s..u, c r * x r :=
    fun u ↦ (intervalIntegral.integral_interval_sub_left (hcx.intervalIntegrable _ _)
      (hcx.intervalIntegrable _ _)).symm
  have h4 : ∀ u, HasDerivAt (fun u ↦ Complex.exp (∫ r in s..u, c r) *
      (x t + ((∫ r in s..t, c r * x r) - ∫ r in s..u, c r * x r)))
      (c u * Complex.exp (∫ r in s..u, c r) * (x t - x u + ∫ r in u..t, c r * x r)) u := by
    intro u
    refine ((h1 u).cexp.mul (((h2 u).const_sub _).const_add _)).congr_deriv ?_
    rw [h3 u]
    ring
  have hA : Continuous fun u ↦ ∫ r in s..u, c r :=
    continuous_iff_continuousAt.2 fun u ↦ (h1 u).continuousAt
  have hI : Continuous fun u ↦ ∫ r in s..u, c r * x r :=
    continuous_iff_continuousAt.2 fun u ↦ (h2 u).continuousAt
  have hcont : Continuous fun u ↦ c u * Complex.exp (∫ r in s..u, c r) *
      (x t - x u + ∫ r in u..t, c r * x r) := by
    refine (hc.mul (Complex.continuous_exp.comp hA)).mul ((continuous_const.sub hx).add ?_)
    exact (continuous_const.sub hI).congr fun u ↦ (h3 u).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ h4 u)
    (hcont.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_same, Complex.exp_zero, sub_self, add_zero, sub_zero]
  ring

/-! ### The integrating factor -/

/-- The integration by parts for the function `e_ξ`. -/
theorem expInner_mul_exp_sub (hα : 0 < α) (ξ : Vec d) (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) :
    expInner ξ (w t) * Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal)) -
        expInner ξ (w s) = martingaleIncrement α Sig (expInner ξ) s t w +
      ∫ u in (s : ℝ)..t, expRate α Sig ξ (w u.toNNReal) *
        Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)) *
          (expInner ξ (w t) - expInner ξ (w u.toNNReal) -
            ∫ r in u..t, generator α Sig (expInner ξ) (w r.toNNReal)) := by
  have hw : Continuous fun u : ℝ ↦ w u.toNNReal := w.continuous.comp continuous_real_toNNReal
  have hx : Continuous fun u : ℝ ↦ expInner ξ (w u.toNNReal) := (continuous_expInner ξ).comp hw
  have hc : Continuous fun u : ℝ ↦ expRate α Sig ξ (w u.toNNReal) :=
    (continuous_expRate hα Sig ξ).comp hw
  have h1 := mul_exp_integral_sub hx hc s t
  simp only [Real.toNNReal_coe] at h1
  have h2 : ∀ a b : ℝ, ∫ r in a..b, generator α Sig (expInner ξ) (w r.toNNReal) =
      -∫ r in a..b, expRate α Sig ξ (w r.toNNReal) * expInner ξ (w r.toNNReal) := by
    intro a b
    simp only [generator_expInner]
    exact intervalIntegral.integral_neg
  rw [h1, martingaleIncrement]
  simp only [h2, sub_neg_eq_add]

/-- For `s ≤ u` the integral `∫_s^u g(Y_r) dr` is determined by the path up to the time `u`. -/
theorem stronglyMeasurable_integral_eval_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec d → E} (hg : Continuous g) {s u : ℝ≥0} (hsu : s ≤ u) :
    StronglyMeasurable[pathFiltration d u]
      fun w : C(ℝ≥0, Vec d) ↦ ∫ r in (s : ℝ)..u, g (w r.toNNReal) := by
  have h1 : (fun w : C(ℝ≥0, Vec d) ↦ ∫ r in (s : ℝ)..u, g (w r.toNNReal)) = fun w ↦
      (∫ r in (0 : ℝ)..u, g (w r.toNNReal)) - ∫ r in (0 : ℝ)..s, g (w r.toNNReal) := by
    funext w
    have h2 : Continuous fun r : ℝ ↦ g (w r.toNNReal) :=
      hg.comp (w.continuous.comp continuous_real_toNNReal)
    exact (intervalIntegral.integral_interval_sub_left (h2.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _)).symm
  rw [h1]
  exact (stronglyMeasurable_integral_eval hg u).sub
    ((stronglyMeasurable_integral_eval hg s).mono ((pathFiltration d).mono hsu))

/-- The integrals `∫_a^b g(w(r)) dr` depend continuously on the path `w` and on the end point. -/
theorem continuous_integral_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec d → E} (hg : Continuous g) (a : ℝ) :
    Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ ∫ r in a..p.2, g (p.1 r.toNNReal) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : C(ℝ≥0, Vec d) × ℝ) (r : ℝ) ↦ g (p.1 r.toNNReal)) ?_ continuous_snd
  exact hg.comp (continuous_eval_toNNReal.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

/-- The random variable `c_u A_u` is determined by the path up to the time `u`. -/
theorem stronglyMeasurable_expRate_mul_exp (hα : 0 < α) (ξ : Vec d) {s u : ℝ≥0} (hsu : s ≤ u) :
    StronglyMeasurable[pathFiltration d u] fun w : C(ℝ≥0, Vec d) ↦ expRate α Sig ξ (w u) *
      Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)) :=
  ((continuous_expRate hα Sig ξ).comp_stronglyMeasurable
    (measurable_eval_pathFiltration le_rfl).stronglyMeasurable).mul
    (Complex.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_integral_eval_of_le (continuous_expRate hα Sig ξ) hsu))

/-- `‖A_u‖ ≤ exp(|v(ξ)| (t - s))` for `s ≤ u ≤ t`. -/
theorem norm_exp_integral_expRate_le (hα : 0 < α) (ξ : Vec d) (w : C(ℝ≥0, Vec d)) {s u t : ℝ}
    (hsu : s ≤ u) (hut : u ≤ t) :
    ‖Complex.exp (∫ r in s..u, expRate α Sig ξ (w r.toNNReal))‖ ≤
      Real.exp (|halfCov Sig ξ| * (t - s)) := by
  have hc : Continuous fun u : ℝ ↦ expRate α Sig ξ (w u.toNNReal) :=
    (continuous_expRate hα Sig ξ).comp (w.continuous.comp continuous_real_toNNReal)
  have h1 : (∫ r in s..u, expRate α Sig ξ (w r.toNNReal)).re = halfCov Sig ξ * (u - s) := by
    have h2 := Complex.reCLM.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) s u)
    simp only [Complex.reCLM_apply, expRate_re, intervalIntegral.integral_const, smul_eq_mul] at h2
    rw [← h2, mul_comm]
  rw [Complex.norm_exp, h1]
  refine Real.exp_le_exp.2 ?_
  calc halfCov Sig ξ * (u - s) ≤ |halfCov Sig ξ| * (u - s) := by
        gcongr
        exact le_abs_self _
    _ ≤ |halfCov Sig ξ| * (t - s) := by gcongr

/-! ### Expectations -/

section Expectation

variable {Q : Measure C(ℝ≥0, Vec d)} [IsProbabilityMeasure Q] {K : ℝ}

/-- The increments of the martingales are orthogonal to the square integrable random variables that
are determined by the past. -/
theorem IsMartingaleSolution.integral_mul_eq_zero (hQ : IsMartingaleSolution α Sig Q) (hα : 0 < α)
    (hα1 : α < 1) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K)
    {f : Vec d → ℂ} (hf : IsTestFunction f) {u t : ℝ≥0} (hut : u ≤ t) {V : C(ℝ≥0, Vec d) → ℂ}
    (hV : StronglyMeasurable[pathFiltration d u] V) (hV2 : MemLp V 2 Q) :
    ∫ w, V w * martingaleIncrement α Sig f u t w ∂Q = 0 := by
  have hN : ∀ a b : ℝ≥0, a ≤ b → MemLp (martingaleIncrement α Sig f a b) 2 Q := by
    intro a b hab
    obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_martingaleIncrement_sq_le (Sig := Sig) hf hα hα1
      hK0 b
    exact (memLp_two_of_lintegral_sq_le (continuous_martingaleIncrement hf hα a b) hK'0
      (hK' Q inferInstance hK a b hab le_rfl)).1
  have h1 : Q[martingaleIncrement α Sig f u t | pathFiltration d u] =ᵐ[Q] 0 := by
    have e1 : martingaleIncrement α Sig f u t =
        martingaleIncrement α Sig f 0 t - martingaleIncrement α Sig f 0 u := by
      funext w
      rw [Pi.sub_apply, ← martingaleIncrement_add hf hα 0 u t w, add_sub_cancel_left]
    have i1 := (hN 0 t zero_le).integrable one_le_two
    have i2 := (hN 0 u zero_le).integrable one_le_two
    have h2 : Q[martingaleIncrement α Sig f 0 t | pathFiltration d u] =ᵐ[Q]
        martingaleIncrement α Sig f 0 u := (hQ f hf).2 u t hut
    rw [e1]
    filter_upwards [condExp_sub i1 i2 (pathFiltration d u), h2] with w h3 h4
    rw [h3, Pi.sub_apply, h4, condExp_of_stronglyMeasurable ((pathFiltration d).le u)
      ((hQ f hf).1 u) i2, sub_self, Pi.zero_apply]
  have h2 := condExp_bilin_of_stronglyMeasurable_left (μ := Q) (ContinuousLinearMap.mul ℝ ℂ) hV
    (hV2.integrable_mul (hN u t hut)) ((hN u t hut).integrable one_le_two)
  calc ∫ w, V w * martingaleIncrement α Sig f u t w ∂Q
      = ∫ w, (Q[fun w ↦ V w * martingaleIncrement α Sig f u t w | pathFiltration d u]) w ∂Q :=
        (integral_condExp ((pathFiltration d).le u)).symm
    _ = ∫ _, (0 : ℂ) ∂Q := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h2] with w h3 h4
        refine h4.trans ?_
        rw [h3, Pi.zero_apply, map_zero]
    _ = 0 := integral_zero _ _

/-- The integrand `c_u A_u M_{u,t}` in the integration by parts. -/
private noncomputable def partsIntegrand (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ : Vec d)
    (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) (u : ℝ) : ℂ :=
  expRate α Sig ξ (w u.toNNReal) *
    Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)) *
    (expInner ξ (w t) - expInner ξ (w u.toNNReal) -
      ∫ r in u..t, generator α Sig (expInner ξ) (w r.toNNReal))

private theorem partsIntegrand_coe (ξ : Vec d) (s t u : ℝ≥0) (w : C(ℝ≥0, Vec d)) :
    partsIntegrand α Sig ξ s t w u = expRate α Sig ξ (w u) *
      Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)) *
        martingaleIncrement α Sig (expInner ξ) u t w := by
  rw [partsIntegrand, martingaleIncrement, Real.toNNReal_coe]

private theorem continuous_partsIntegrand (hα : 0 < α) (ξ : Vec d) (s t : ℝ≥0) :
    Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ partsIntegrand α Sig ξ s t p.1 p.2 := by
  have h1 := continuous_integral_eval (continuous_expRate hα Sig ξ) s
  have h2 : Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦
      ∫ r in p.2..t, generator α Sig (expInner ξ) (p.1 r.toNNReal) := by
    have h3 := (continuous_integral_eval
      ((isTestFunction_expInner ξ).continuous_generator Sig hα) t).neg
    exact h3.congr fun p ↦ (intervalIntegral.integral_symm _ _).symm
  have h4 : Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ expInner ξ (p.1 t) :=
    (continuous_expInner ξ).comp
      ((continuous_eval_const (F := C(ℝ≥0, Vec d)) t).comp continuous_fst)
  have h5 : Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ expInner ξ (p.1 p.2.toNNReal) :=
    (continuous_expInner ξ).comp continuous_eval_toNNReal
  have h6 : Continuous fun p : C(ℝ≥0, Vec d) × ℝ ↦ expRate α Sig ξ (p.1 p.2.toNNReal) :=
    (continuous_expRate hα Sig ξ).comp continuous_eval_toNNReal
  exact (h6.mul (Complex.continuous_exp.comp h1)).mul ((h4.sub h5).sub h2)

omit [IsProbabilityMeasure Q] in
/-- `1 + ‖Y_u‖` is square integrable. -/
private theorem memLp_one_add_norm (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) (u : ℝ≥0) :
    MemLp (fun w : C(ℝ≥0, Vec d) ↦ ((1 + ‖w u‖ : ℝ) : ℂ)) 2 Q := by
  have hc : Continuous fun w : C(ℝ≥0, Vec d) ↦ ((1 + ‖w u‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_eval_const (F := C(ℝ≥0, Vec d)) u).norm)
  refine (memLp_two_of_lintegral_sq_le hc hK0 (le_trans (le_of_eq ?_) (hK u))).1
  refine lintegral_congr fun w ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The expectation of the time integral in the integration by parts vanishes. -/
private theorem IsMartingaleSolution.integral_mul_partsIntegrand (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) (ξ : Vec d)
    {s t : ℝ≥0} (hst : s ≤ t) {Z : C(ℝ≥0, Vec d) → ℂ}
    (hZ : StronglyMeasurable[pathFiltration d s] Z) (hZ1 : ∀ w, ‖Z w‖ ≤ 1) :
    ∫ w, Z w * (∫ u in (s : ℝ)..t, partsIntegrand α Sig ξ s t w u) ∂Q = 0 := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hZm : StronglyMeasurable Z := hZ.mono ((pathFiltration d).le s)
  set C₀ := (|halfCov Sig ξ| + 2 * ‖ξ‖) * Real.exp (|halfCov Sig ξ| * (t - s)) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  -- the factor in front of the martingale increment
  have hV : ∀ (w : C(ℝ≥0, Vec d)) (u : ℝ≥0), s ≤ u → u ≤ t →
      ‖Z w * (expRate α Sig ξ (w u) *
        Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)))‖ ≤ C₀ * (1 + ‖w u‖) := by
    intro w u hsu hut
    have h1 := norm_expRate_le hα hα1 Sig ξ (w u)
    have h2 := norm_exp_integral_expRate_le (Sig := Sig) hα ξ w (NNReal.coe_le_coe.2 hsu)
      (NNReal.coe_le_coe.2 hut)
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (((|halfCov Sig ξ| + 2 * ‖ξ‖) * (1 + ‖w u‖)) *
          Real.exp (|halfCov Sig ξ| * (t - s))) := by
          gcongr
          exact hZ1 w
      _ = _ := by ring
  obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_martingaleIncrement_sq_le (Sig := Sig)
    (isTestFunction_expInner ξ) hα hα1 hK0 t
  have hmeas : StronglyMeasurable
      fun p : C(ℝ≥0, Vec d) × ℝ ↦ Z p.1 * partsIntegrand α Sig ξ s t p.1 p.2 :=
    (hZm.comp_measurable measurable_fst).mul (continuous_partsIntegrand hα ξ s t).stronglyMeasurable
  -- integrability on the product space
  have hint : Integrable
      (Function.uncurry fun (w : C(ℝ≥0, Vec d)) (u : ℝ) ↦ Z w * partsIntegrand α Sig ξ s t w u)
      (Q.prod (volume.restrict (Set.Ioc (s : ℝ) t))) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have h1 : ∀ u ∈ Set.Ioc (s : ℝ) t,
        ∫⁻ w, ‖Z w * partsIntegrand α Sig ξ s t w u‖ₑ ∂Q ≤ ENNReal.ofReal (C₀ * (K + K')) := by
      intro u hu
      lift u to ℝ≥0 using s.coe_nonneg.trans hu.1.le
      have hsu : s ≤ u := NNReal.coe_le_coe.1 hu.1.le
      have hut : u ≤ t := NNReal.coe_le_coe.1 hu.2
      have h2 : ∀ w, ‖Z w * partsIntegrand α Sig ξ s t w u‖ₑ ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((1 + ‖w u‖) ^ 2) +
            ENNReal.ofReal (‖martingaleIncrement α Sig (expInner ξ) u t w‖ ^ 2)) := by
        intro w
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₀0,
          ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [partsIntegrand_coe, ← mul_assoc, norm_mul]
        calc _ ≤ C₀ * (1 + ‖w u‖) * ‖martingaleIncrement α Sig (expInner ξ) u t w‖ := by
              gcongr
              exact hV w u hsu hut
          _ ≤ _ := by
              rw [mul_assoc]
              gcongr
              nlinarith [sq_nonneg (1 + ‖w u‖ - ‖martingaleIncrement α Sig (expInner ξ) u t w‖),
                sq_nonneg (1 + ‖w u‖), sq_nonneg ‖martingaleIncrement α Sig (expInner ξ) u t w‖]
      have h3 : Measurable fun w : C(ℝ≥0, Vec d) ↦ ENNReal.ofReal ((1 + ‖w u‖) ^ 2) :=
        ((continuous_const.add (continuous_eval_const (F := C(ℝ≥0, Vec d)) u).norm).pow
          2).measurable.ennreal_ofReal
      calc ∫⁻ w, ‖Z w * partsIntegrand α Sig ξ s t w u‖ₑ ∂Q
          ≤ ∫⁻ w, ENNReal.ofReal C₀ * (ENNReal.ofReal ((1 + ‖w u‖) ^ 2) +
              ENNReal.ofReal (‖martingaleIncrement α Sig (expInner ξ) u t w‖ ^ 2)) ∂Q :=
            lintegral_mono h2
        _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K + ENNReal.ofReal K') := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h3]
            gcongr
            · exact hK u
            · exact hK' Q inferInstance hK u t hut le_rfl
        _ = _ := by
            rw [← ENNReal.ofReal_add hK0 hK'0, ← ENNReal.ofReal_mul hC₀0]
    calc ∫⁻ p, ‖Z p.1 * partsIntegrand α Sig ξ s t p.1 p.2‖ₑ
          ∂(Q.prod (volume.restrict (Set.Ioc (s : ℝ) t)))
        = ∫⁻ u in Set.Ioc (s : ℝ) t, ∫⁻ w, ‖Z w * partsIntegrand α Sig ξ s t w u‖ₑ ∂Q :=
          lintegral_prod_symm' _ hmeas.enorm
      _ ≤ ∫⁻ _ in Set.Ioc (s : ℝ) t, ENNReal.ofReal (C₀ * (K + K')) :=
          setLIntegral_mono' measurableSet_Ioc h1
      _ < ∞ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc ∫ w, Z w * (∫ u in (s : ℝ)..t, partsIntegrand α Sig ξ s t w u) ∂Q
      = ∫ w, (∫ u in Set.Ioc (s : ℝ) t, Z w * partsIntegrand α Sig ξ s t w u) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        simp only
        rw [intervalIntegral.integral_of_le hst', integral_const_mul]
    _ = ∫ u in Set.Ioc (s : ℝ) t, ∫ w, Z w * partsIntegrand α Sig ξ s t w u ∂Q :=
        integral_integral_swap hint
    _ = ∫ _ in Set.Ioc (s : ℝ) t, (0 : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        lift u to ℝ≥0 using s.coe_nonneg.trans hu.1.le
        have hsu : s ≤ u := NNReal.coe_le_coe.1 hu.1.le
        have hut : u ≤ t := NNReal.coe_le_coe.1 hu.2
        have hVm : StronglyMeasurable[pathFiltration d u] fun w ↦ Z w * (expRate α Sig ξ (w u) *
            Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal))) :=
          (hZ.mono ((pathFiltration d).mono hsu)).mul (stronglyMeasurable_expRate_mul_exp hα ξ hsu)
        have hV2 : MemLp (fun w ↦ Z w * (expRate α Sig ξ (w u) *
            Complex.exp (∫ r in (s : ℝ)..u, expRate α Sig ξ (w r.toNNReal)))) 2 Q := by
          refine (memLp_one_add_norm hK0 hK u).of_le_mul (c := C₀)
            (hVm.mono ((pathFiltration d).le u)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact hV w u hsu hut
        have h1 := hQ.integral_mul_eq_zero hα hα1 hK0 hK (isTestFunction_expInner ξ) hut hVm hV2
        simp only [partsIntegrand_coe, ← mul_assoc] at h1 ⊢
        exact h1
    _ = 0 := integral_zero _ _

/-- For bounded random variables `Z` that are determined by the past at the time `s` we have
`𝔼[Z e_ξ(Y_t) A_t] = 𝔼[Z e_ξ(Y_s)]`, where `A_t = exp(∫_s^t c(Y_r) dr)`. -/
theorem IsMartingaleSolution.integral_mul_expInner (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) (ξ : Vec d)
    {s t : ℝ≥0} (hst : s ≤ t) {Z : C(ℝ≥0, Vec d) → ℂ}
    (hZ : StronglyMeasurable[pathFiltration d s] Z) (hZ1 : ∀ w, ‖Z w‖ ≤ 1) :
    ∫ w, Z w * (expInner ξ (w t) *
        Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal))) ∂Q =
      ∫ w, Z w * expInner ξ (w s) ∂Q := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hZm : StronglyMeasurable Z := hZ.mono ((pathFiltration d).le s)
  have hc : ∀ r : ℝ≥0, Continuous fun w : C(ℝ≥0, Vec d) ↦ expInner ξ (w r) := fun r ↦
    (continuous_expInner ξ).comp (continuous_eval_const (F := C(ℝ≥0, Vec d)) r)
  have hA : StronglyMeasurable fun w : C(ℝ≥0, Vec d) ↦
      Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal)) :=
    Complex.continuous_exp.comp_stronglyMeasurable ((stronglyMeasurable_integral_eval_of_le
      (continuous_expRate hα Sig ξ) hst).mono ((pathFiltration d).le t))
  have i1 : Integrable (fun w ↦ Z w * (expInner ξ (w t) *
      Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal)))) Q := by
    refine Integrable.of_bound (hZm.mul
      ((hc t).stronglyMeasurable.mul hA)).aestronglyMeasurable
      (Real.exp (|halfCov Sig ξ| * (t - s))) (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_mul, norm_expInner, one_mul]
    calc _ ≤ 1 * Real.exp (|halfCov Sig ξ| * (t - s)) := by
          gcongr
          · exact hZ1 w
          · exact norm_exp_integral_expRate_le hα ξ w hst' le_rfl
      _ = _ := one_mul _
  have i2 : Integrable (fun w ↦ Z w * expInner ξ (w s)) Q := by
    refine Integrable.of_bound (hZm.mul (hc s).stronglyMeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, norm_expInner, mul_one]
    exact hZ1 w
  have hZ2 : MemLp Z 2 Q := MemLp.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ hZ1)
  have hf := isTestFunction_expInner ξ
  obtain ⟨K', hK'0, hK'⟩ := exists_lintegral_martingaleIncrement_sq_le (Sig := Sig) hf hα hα1
    hK0 t
  have i3 : Integrable (fun w ↦ Z w * martingaleIncrement α Sig (expInner ξ) s t w) Q :=
    hZ2.integrable_mul (memLp_two_of_lintegral_sq_le (continuous_martingaleIncrement hf hα s t)
      hK'0 (hK' Q inferInstance hK s t hst le_rfl)).1
  have h1 := hQ.integral_mul_eq_zero hα hα1 hK0 hK hf hst hZ hZ2
  have h2 := hQ.integral_mul_partsIntegrand hα hα1 hK0 hK ξ hst hZ hZ1
  have e1 : ∀ w, Z w * (∫ u in (s : ℝ)..t, partsIntegrand α Sig ξ s t w u) =
      (Z w * (expInner ξ (w t) *
        Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal))) -
        Z w * expInner ξ (w s)) - Z w * martingaleIncrement α Sig (expInner ξ) s t w := by
    intro w
    have h3 := expInner_mul_exp_sub (Sig := Sig) hα ξ s t w
    simp only [partsIntegrand]
    linear_combination -(Z w) * h3
  simp_rw [e1] at h2
  have i4 : Integrable (fun w ↦ Z w * (expInner ξ (w t) *
      Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal))) -
      Z w * expInner ξ (w s)) Q := i1.sub i2
  rw [integral_sub i4 i3, integral_sub i1 i2, h1, sub_zero, sub_eq_zero] at h2
  exact h2

/-- The increment `Y_t - Y_s - ∫_s^t F(Y_u) du` of the martingale part of the canonical process. -/
noncomputable def driftIncrement (α : ℝ) (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) : Vec d :=
  w t - w s - ∫ u in (s : ℝ)..t, limitDrift α (w u.toNNReal)

omit [IsProbabilityMeasure Q] in
theorem stronglyMeasurable_driftIncrement (hα : 0 < α) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[pathFiltration d t] (driftIncrement (d := d) α s t) :=
  ((measurable_eval_pathFiltration le_rfl).stronglyMeasurable.sub
    (measurable_eval_pathFiltration hst).stronglyMeasurable).sub
    (stronglyMeasurable_integral_eval_of_le (DiffusionScheme.continuous_limitDrift hα) hst)

private theorem integral_expRate (hα : 0 < α) (ξ : Vec d) (s t : ℝ) (w : C(ℝ≥0, Vec d)) :
    ∫ r in s..t, expRate α Sig ξ (w r.toNNReal) = ((t - s) * halfCov Sig ξ : ℝ) -
      (⟪∫ u in s..t, limitDrift α (w u.toNNReal), ξ⟫ : ℝ) * Complex.I := by
  have hF : Continuous fun u : ℝ ↦ limitDrift α (w u.toNNReal) :=
    (DiffusionScheme.continuous_limitDrift hα).comp (w.continuous.comp continuous_real_toNNReal)
  have h1 : ∫ r in s..t, ⟪limitDrift α (w r.toNNReal), ξ⟫ =
      ⟪∫ u in s..t, limitDrift α (w u.toNNReal), ξ⟫ := by
    have h2 := (innerSL ℝ ξ).intervalIntegral_comp_comm
      (hF.intervalIntegrable (μ := volume) s t)
    simp only [innerSL_apply_apply] at h2
    simp_rw [real_inner_comm ξ]
    exact h2
  have h3 : Continuous fun u : ℝ ↦ ((⟪limitDrift α (w u.toNNReal), ξ⟫ : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (hF.inner continuous_const)).mul continuous_const
  simp only [expRate]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h3.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, h1, Complex.real_smul]
  push_cast
  ring

/-- For `s ≤ t`, `ξ ∈ ℝ^d` and every event `A` of the past at the time `s` we have
`𝔼[exp(i⟨N, ξ⟩); A] = exp(-(t - s) v(ξ)) Q(A)` for `N = Y_t - Y_s - ∫_s^t F(Y_u) du`. -/
theorem IsMartingaleSolution.setIntegral_exp_driftIncrement (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) (ξ : Vec d)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, Vec d)} (hA : MeasurableSet[pathFiltration d s] A) :
    ∫ w in A, Complex.exp ((⟪driftIncrement α s t w, ξ⟫ : ℝ) * Complex.I) ∂Q =
      Complex.exp (-((t - s) * halfCov Sig ξ : ℝ)) * Q.real A := by
  have hA' : MeasurableSet A := (pathFiltration d).le s A hA
  set Z : C(ℝ≥0, Vec d) → ℂ := A.indicator fun w ↦ expInner (-ξ) (w s) with hZdef
  have hZ : StronglyMeasurable[pathFiltration d s] Z :=
    ((continuous_expInner (-ξ)).comp_stronglyMeasurable
      (measurable_eval_pathFiltration le_rfl).stronglyMeasurable).indicator hA
  have hZ1 : ∀ w, ‖Z w‖ ≤ 1 := fun w ↦
    (norm_indicator_le_norm_self _ _).trans (norm_expInner _ _).le
  have h1 := hQ.integral_mul_expInner hα hα1 hK0 hK ξ hst hZ hZ1
  have e1 : ∀ w, Z w * expInner ξ (w s) = A.indicator (fun _ ↦ (1 : ℂ)) w := by
    intro w
    by_cases hw : w ∈ A
    · rw [hZdef, Set.indicator_of_mem hw, Set.indicator_of_mem hw, expInner, expInner,
        ← Complex.exp_add, inner_neg_right, Complex.ofReal_neg, neg_mul, neg_add_cancel,
        Complex.exp_zero]
    · rw [hZdef, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]
  have e2 : ∀ w, Z w * (expInner ξ (w t) *
      Complex.exp (∫ r in (s : ℝ)..t, expRate α Sig ξ (w r.toNNReal))) =
      Complex.exp ((t - s) * halfCov Sig ξ : ℝ) * A.indicator
        (fun w ↦ Complex.exp ((⟪driftIncrement α s t w, ξ⟫ : ℝ) * Complex.I)) w := by
    intro w
    by_cases hw : w ∈ A
    · rw [hZdef, Set.indicator_of_mem hw, Set.indicator_of_mem hw, expInner, expInner,
        integral_expRate hα ξ s t w, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        driftIncrement, inner_sub_left, inner_sub_left, inner_neg_right]
      congr 1
      push_cast
      ring
    · rw [hZdef, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul, mul_zero]
  simp_rw [e1, e2] at h1
  rw [integral_const_mul, integral_indicator hA', integral_indicator_const _ hA',
    Complex.real_smul, mul_one] at h1
  rw [Complex.exp_neg, ← h1, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

end Expectation

end RWSD
