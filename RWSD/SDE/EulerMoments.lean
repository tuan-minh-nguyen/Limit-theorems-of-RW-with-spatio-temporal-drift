module

public import RWSD.Nonlinear.Basic
public import RWSD.SDE.EulerKernel
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The Euler scheme: transition probabilities and second moments

The first part of this file contains elementary properties of the drift `F(x) = -x/2 + H(x)` of the
limiting equation and of the transition kernel `eulerKernel b Sig h`, whose value at `x` is the law
of `x + h b(x) + √h W`, where `W` has the law `N(0, Sig)`.

The second part contains the Lyapunov estimate for the drift `F`. By
`𝔼‖x + h F(x) + √h W‖² = ‖x + h F(x)‖² + h tr(Sig)` and `⟪x, F(x)⟫ = -‖x‖²/2 + ‖x‖^(α+1)`, one step
of the scheme with a small step size `h` maps the function `‖x‖²` to a function that is at most
`(1 - h/4) ‖x‖² + h K`. By iteration, the second moment after `N` steps is at most
`exp(-h N/4) ‖x‖² + 4 K`; see `exists_lintegral_eulerKernel_pow_le`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RWSD

variable {d : ℕ}

/-! ### The drift of the limiting equation -/

/-- `‖F(x)‖ ≤ 1 + 2 ‖x‖`. -/
theorem norm_limitDrift_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (x : Vec d) :
    ‖limitDrift α x‖ ≤ 1 + 2 * ‖x‖ := by
  have h1 : ‖-(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
    rw [norm_smul]
    norm_num
    ring
  calc ‖limitDrift α x‖ ≤ ‖-(1 / 2 : ℝ) • x‖ + ‖driftField α x‖ := norm_add_le _ _
    _ ≤ ‖x‖ / 2 + (1 + ‖x‖) := by rw [h1]; gcongr; exact norm_driftField_le hα hα1 x
    _ ≤ 1 + 2 * ‖x‖ := by linarith [norm_nonneg x]

@[fun_prop]
theorem measurable_limitDrift (α : ℝ) : Measurable (limitDrift α : Vec d → Vec d) :=
  (measurable_id.const_smul (-(1 / 2 : ℝ))).add (measurable_driftField α)

/-- `⟪x, F(x)⟫ = -‖x‖²/2 + ‖x‖^(α+1)`. -/
theorem inner_limitDrift {α : ℝ} (hα : 0 < α) (x : Vec d) :
    ⟪x, limitDrift α x⟫ = -(‖x‖ ^ 2 / 2) + ‖x‖ ^ (α + 1) := by
  rw [limitDrift, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_driftField hα]
  ring

/-! ### The transition kernel -/

section Kernel

variable {b : Vec d → Vec d}

/-- The transition probability from `x` is the law of `x + h b(x) + √h W`, where `W` has the law
`N(0, Sig)`. -/
theorem eulerKernel_apply (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) : eulerKernel b Sig h x =
      (multivariateGaussian 0 Sig).map fun w ↦ x + h • b x + √h • w := by
  have hm : Measurable fun p : Vec d × Vec d ↦ p.1 + h • b p.1 + √h • p.2 := by fun_prop
  rw [eulerKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm (by fun_prop)]
  rfl

theorem isMarkovKernel_eulerKernel (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    IsMarkovKernel (eulerKernel b Sig h) := by
  unfold eulerKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem isMarkovKernel_eulerKernel_pow (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) : IsMarkovKernel (eulerKernel b Sig h ^ n) := by
  have := isMarkovKernel_eulerKernel hb Sig h
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (Vec d) (Vec d)))
  | succ n ih => exact inferInstanceAs (IsMarkovKernel ((eulerKernel b Sig h ^ n) ∘ₖ _))

instance isMarkovKernel_eulerKernel_limitDrift (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    IsMarkovKernel (eulerKernel (limitDrift α) Sig h) :=
  isMarkovKernel_eulerKernel (measurable_limitDrift α) Sig h

instance isMarkovKernel_eulerKernel_limitDrift_pow (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) : IsMarkovKernel (eulerKernel (limitDrift α) Sig h ^ n) :=
  isMarkovKernel_eulerKernel_pow (measurable_limitDrift α) Sig h n

/-- Integrals with respect to the transition probabilities are Gaussian integrals. -/
theorem lintegral_eulerKernel (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(eulerKernel b Sig h x) =
      ∫⁻ w, f (x + h • b x + √h • w) ∂(multivariateGaussian 0 Sig) := by
  rw [eulerKernel_apply hb, lintegral_map hf (by fun_prop)]

/-- Integrals with respect to the transition probabilities are Gaussian integrals. -/
theorem integral_eulerKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hb : Measurable b) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (x : Vec d) {f : Vec d → E}
    (hf : AEStronglyMeasurable f (eulerKernel b Sig h x)) :
    ∫ y, f y ∂(eulerKernel b Sig h x) =
      ∫ w, f (x + h • b x + √h • w) ∂(multivariateGaussian 0 Sig) := by
  rw [eulerKernel_apply hb] at hf ⊢
  exact integral_map (by fun_prop) hf

theorem eulerKernel_pow_zero_apply (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ)
    (x : Vec d) : (eulerKernel b Sig h ^ 0) x = Measure.dirac x := by
  rw [pow_zero, show (1 : Kernel (Vec d) (Vec d)) = Kernel.id from rfl, Kernel.id_apply]

/-- The Chapman-Kolmogorov equation: `n + 1` steps are `n` steps followed by one step. -/
theorem lintegral_eulerKernel_pow_succ (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) (x : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((eulerKernel b Sig h ^ (n + 1)) x) =
      ∫⁻ y, ∫⁻ z, f z ∂(eulerKernel b Sig h y) ∂((eulerKernel b Sig h ^ n) x) := by
  rw [pow_succ']
  exact Kernel.lintegral_comp _ _ _ hf

/-- The Chapman-Kolmogorov equation: `n + 1` steps are one step followed by `n` steps. -/
theorem lintegral_eulerKernel_pow_succ' (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) (x : Vec d) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂((eulerKernel b Sig h ^ (n + 1)) x) =
      ∫⁻ y, ∫⁻ z, f z ∂((eulerKernel b Sig h ^ n) y) ∂(eulerKernel b Sig h x) := by
  rw [pow_succ]
  exact Kernel.lintegral_comp _ _ _ hf

/-- The Chapman-Kolmogorov equation for the transition probabilities. -/
theorem eulerKernel_pow_succ_apply' (b : Vec d → Vec d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (h : ℝ) (n : ℕ) (x : Vec d) {A : Set (Vec d)} (hA : MeasurableSet A) :
    (eulerKernel b Sig h ^ (n + 1)) x A =
      ∫⁻ y, (eulerKernel b Sig h ^ n) y A ∂(eulerKernel b Sig h x) := by
  rw [pow_succ]
  exact Kernel.comp_apply' _ _ _ hA

end Kernel

/-! ### Second moments -/

/-- The second moment of `N(0, Sig)` is the trace of `Sig`. -/
theorem integral_norm_sq_multivariateGaussian {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosSemidef) :
    ∫ w : Vec d, ‖w‖ ^ 2 ∂(multivariateGaussian 0 Sig) = Sig.trace := by
  have hL : MemLp (fun w : Vec d ↦ w) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have hc : ∀ i, MemLp (fun w : Vec d ↦ w i) 2 (multivariateGaussian 0 Sig) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hL
  have h0 : ∀ i, ∫ w : Vec d, w i ∂(multivariateGaussian 0 Sig) = 0 := fun i ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hL.integrable one_le_two)
    simpa using h1
  have h2 : ∀ i, ∫ w : Vec d, w i ^ 2 ∂(multivariateGaussian 0 Sig) = Sig i i := fun i ↦ by
    rw [← variance_eval_multivariateGaussian (μ := 0) hSig i,
      variance_of_integral_eq_zero (hc i).aestronglyMeasurable.aemeasurable (h0 i)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hc i).integrable_sq]
  simp [h2, Matrix.trace]

/-- `𝔼‖a + c W‖² = ‖a‖² + c² tr(Sig)`, where `W` has the law `N(0, Sig)`. -/
theorem lintegral_norm_add_smul_sq_multivariateGaussian {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosSemidef) (a : Vec d) (c : ℝ) :
    ∫⁻ w : Vec d, ENNReal.ofReal (‖a + c • w‖ ^ 2) ∂(multivariateGaussian 0 Sig) =
      ENNReal.ofReal (‖a‖ ^ 2 + c ^ 2 * Sig.trace) := by
  have hL : MemLp (fun w : Vec d ↦ w) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have h1 : Integrable (fun w : Vec d ↦ w) (multivariateGaussian 0 Sig) :=
    hL.integrable one_le_two
  have h2 : MemLp (fun w : Vec d ↦ a + c • w) 2 (multivariateGaussian 0 Sig) :=
    (memLp_const a).add (hL.const_smul c)
  rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_norm_pow'
    (ae_of_all _ fun _ ↦ by positivity)]
  congr 1
  have h3 : ∀ w : Vec d, ‖a + c • w‖ ^ 2 = ‖a‖ ^ 2 + 2 * c * ⟪a, w⟫ + c ^ 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h4 : ∫ w : Vec d, ⟪a, w⟫ ∂(multivariateGaussian 0 Sig) = 0 := by
    have h5 := (innerSL ℝ a).integral_comp_comm h1
    simpa using h5
  have h5 : Integrable (fun w : Vec d ↦ 2 * c * ⟪a, w⟫) (multivariateGaussian 0 Sig) :=
    ((innerSL ℝ a).integrable_comp h1).const_mul _
  have h6 : Integrable (fun w : Vec d ↦ c ^ 2 * ‖w‖ ^ 2) (multivariateGaussian 0 Sig) :=
    hL.integrable_norm_pow'.const_mul _
  have h7 : Integrable (fun w : Vec d ↦ ‖a‖ ^ 2 + 2 * c * ⟪a, w⟫) (multivariateGaussian 0 Sig) :=
    (integrable_const _).add h5
  simp_rw [h3]
  rw [integral_add h7 h6, integral_add (integrable_const _) h5, integral_const_mul,
    integral_const_mul, h4, integral_norm_sq_multivariateGaussian hSig]
  simp

/-- The second moment after one step from `x` is `‖x + h b(x)‖² + h tr(Sig)`. -/
theorem lintegral_norm_sq_eulerKernel {b : Vec d → Vec d} (hb : Measurable b)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef) {h : ℝ} (hh : 0 ≤ h) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(eulerKernel b Sig h x) =
      ENNReal.ofReal (‖x + h • b x‖ ^ 2 + h * Sig.trace) := by
  rw [lintegral_eulerKernel hb Sig h x (by fun_prop),
    lintegral_norm_add_smul_sq_multivariateGaussian hSig, Real.sq_sqrt hh]

/-! ### The Lyapunov estimate -/

/-- For `α < 1` and `ε > 0` the function `ε r² + C` dominates `r^(α+1)` if `C` is large. -/
private theorem exists_rpow_add_one_le {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ (α + 1) ≤ ε * r ^ 2 + C := by
  have hα' : 0 < 1 - α := by linarith
  set M : ℝ := ε⁻¹ ^ (1 - α)⁻¹ with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M ^ (α + 1), by positivity, fun r hr ↦ ?_⟩
  rcases le_total r M with h | h
  · exact (Real.rpow_le_rpow hr h (by linarith)).trans (le_add_of_nonneg_left (by positivity))
  · have hr0 : 0 < r := hM0.trans_le h
    have h1 : ε⁻¹ ≤ r ^ (1 - α) := by
      calc ε⁻¹ = M ^ (1 - α) := by
            rw [hM, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα'.ne', Real.rpow_one]
        _ ≤ r ^ (1 - α) := Real.rpow_le_rpow hM0.le h hα'.le
    have h2 : r ^ 2 = r ^ (α + 1) * r ^ (1 - α) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_two]
      congr 1
      ring
    have h3 : r ^ (α + 1) ≤ ε * r ^ 2 := by
      calc r ^ (α + 1) = ε * (r ^ (α + 1) * ε⁻¹) := by field_simp
        _ ≤ ε * (r ^ (α + 1) * r ^ (1 - α)) := by gcongr
        _ = ε * r ^ 2 := by rw [h2]
    exact h3.trans (le_add_of_nonneg_right (by positivity))

/-- For small `h` the deterministic part of the step satisfies
`‖x + h F(x)‖² ≤ (1 - h/4) ‖x‖² + h C`. -/
theorem exists_norm_add_smul_limitDrift_sq_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 16 → ∀ x : Vec d,
      ‖x + h • limitDrift α x‖ ^ 2 ≤ (1 - h / 4) * ‖x‖ ^ 2 + h * C := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_add_one_le hα hα1 (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨2 * C + 1, by positivity, fun h h0 h1 x ↦ ?_⟩
  have h2 : ⟪x, limitDrift α x⟫ ≤ -(‖x‖ ^ 2 / 2) + (1 / 8 * ‖x‖ ^ 2 + C) := by
    rw [inner_limitDrift hα]
    gcongr
    exact hC _ (norm_nonneg x)
  have h3 : ‖limitDrift α x‖ ^ 2 ≤ 2 + 8 * ‖x‖ ^ 2 := by
    calc ‖limitDrift α x‖ ^ 2 ≤ (1 + 2 * ‖x‖) ^ 2 := by
          gcongr
          exact norm_limitDrift_le hα hα1.le x
      _ ≤ 2 + 8 * ‖x‖ ^ 2 := by linarith [sq_nonneg (1 - 2 * ‖x‖)]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : h * ⟪x, limitDrift α x⟫ ≤ h * (-(‖x‖ ^ 2 / 2) + (1 / 8 * ‖x‖ ^ 2 + C)) := by gcongr
  have h5 : h ^ 2 * ‖limitDrift α x‖ ^ 2 ≤ h * (1 / 16) * (2 + 8 * ‖x‖ ^ 2) := by
    rw [sq h]
    gcongr
  linarith

/-- If one step maps `V` to a function that is at most `ρ V + (1 - ρ) K`, then `n` steps map `V` to
a function that is at most `ρ^n V + K`. -/
theorem lintegral_eulerKernel_pow_le_of_step {b : Vec d → Vec d} (hb : Measurable b)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) {V : Vec d → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ K : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hK : 0 ≤ K)
    (hstep : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(eulerKernel b Sig h x) ≤
      ENNReal.ofReal (ρ * V x + (1 - ρ) * K)) (n : ℕ) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂((eulerKernel b Sig h ^ n) x) ≤
      ENNReal.ofReal (ρ ^ n * V x + K) := by
  have hρ : 0 ≤ (1 - ρ) * K := mul_nonneg (by linarith) hK
  induction n with
  | zero =>
    rw [eulerKernel_pow_zero_apply, lintegral_dirac' _ hV.ennreal_ofReal, pow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ n ih =>
    have := isMarkovKernel_eulerKernel_pow hb Sig h n
    rw [lintegral_eulerKernel_pow_succ b Sig h n x hV.ennreal_ofReal]
    calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (V z) ∂(eulerKernel b Sig h y) ∂((eulerKernel b Sig h ^ n) x)
        ≤ ∫⁻ y, (ENNReal.ofReal ρ * ENNReal.ofReal (V y) + ENNReal.ofReal ((1 - ρ) * K))
            ∂((eulerKernel b Sig h ^ n) x) := by
          refine lintegral_mono fun y ↦ (hstep y).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg hρ0 (hV0 y)) hρ, ENNReal.ofReal_mul hρ0]
      _ = ENNReal.ofReal ρ * ∫⁻ y, ENNReal.ofReal (V y) ∂((eulerKernel b Sig h ^ n) x) +
            ENNReal.ofReal ((1 - ρ) * K) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.ennreal_ofReal,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ n * V x + K) + ENNReal.ofReal ((1 - ρ) * K) := by
          gcongr
      _ = ENNReal.ofReal (ρ ^ (n + 1) * V x + K) := by
          have h1 : 0 ≤ ρ ^ n * V x + K := by have := hV0 x; positivity
          rw [← ENNReal.ofReal_mul hρ0, ← ENNReal.ofReal_add (mul_nonneg hρ0 h1) hρ]
          congr 1
          ring

/-- **The Lyapunov estimate** for the Euler scheme of the limiting equation: if the step size `h` is
small, then the second moment after `N` steps from `x` is at most `exp(-c h N) ‖x‖² + K`, where the
constants `c > 0` and `K` do not depend on `h`, `N` and `x`. -/
theorem exists_lintegral_eulerKernel_pow_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (hSig : Sig.PosDef) :
    ∃ c > 0, ∃ K ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (N : ℕ) (x : Vec d),
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂((eulerKernel (limitDrift α) Sig h ^ N) x) ≤
        ENNReal.ofReal (Real.exp (-(c * h * N)) * ‖x‖ ^ 2 + K) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_add_smul_limitDrift_sq_le (d := d) hα hα1
  have hT : 0 ≤ Sig.trace := hSig.posSemidef.trace_nonneg
  refine ⟨1 / 4, by norm_num, 4 * (C + Sig.trace), by positivity, 1 / 16, by norm_num,
    fun h h0 h1 N x ↦ ?_⟩
  have h2 := lintegral_eulerKernel_pow_le_of_step (measurable_limitDrift α) Sig h
    (V := fun x ↦ ‖x‖ ^ 2) (ρ := 1 - h / 4) (K := 4 * (C + Sig.trace)) (by fun_prop)
    (fun x ↦ by positivity) (by linarith) (by linarith) (by positivity) (fun x ↦ by
      rw [lintegral_norm_sq_eulerKernel (measurable_limitDrift α) hSig.posSemidef h0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [hC h h0.le h1 x]) N x
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  calc (1 - h / 4) ^ N ≤ Real.exp (-(h / 4)) ^ N := by
        gcongr
        · linarith
        · exact Real.one_sub_le_exp_neg _
    _ = Real.exp (-(1 / 4 * h * N)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

end RWSD
