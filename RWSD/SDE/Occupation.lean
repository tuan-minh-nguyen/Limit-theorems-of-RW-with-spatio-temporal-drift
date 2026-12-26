module

public import RWSD.SDE.OccupationFunction
public import RWSD.SDE.EulerKernel
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # An occupation estimate for the Euler scheme

Let `Y_0 = x, Y_1, Y_2, …` be the Euler scheme with step `h` for the limiting equation. The drift of
this equation is not Lipschitz continuous at the origin, and the weights
`κ_δ(y) = (‖y‖² + δ²)^((α-1)/2)` measure this defect. We show that

`h ∑_{i<n} 𝔼[κ_δ(Y_i)] ≤ C (1 + ‖x‖²)` for all `n ≤ t/h`,

for every `δ ∈ (0, 1]` and all sufficiently small `h`, where `C` depends on `t` but not on `δ`. For
the proof we apply the scheme to the function `φ_δ(x) = (‖x‖² + δ²)^((1+α)/2)`: one step from `x`
increases its expectation by at least `c h κ_δ(x) - C h (1 + ‖x‖²)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {α δ : ℝ}

/-! ### One step of the Euler scheme -/

section Gaussian

variable {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- The transition kernel of the Euler scheme is the law of `x + h b(x) + √h W`. -/
theorem euler_aux_apply {b : Vec d → Vec d} (hb : Measurable b)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (x : Vec d) :
    eulerKernel b Sig h x =
      (multivariateGaussian 0 Sig).map fun w ↦ x + h • b x + Real.sqrt h • w := by
  rw [eulerKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Integrals with respect to the transition kernel of the Euler scheme as Gaussian integrals. -/
theorem euler_aux_lintegral {b : Vec d → Vec d} (hb : Measurable b)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (x : Vec d) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(eulerKernel b Sig h x) =
      ∫⁻ w, g (x + h • b x + Real.sqrt h • w) ∂(multivariateGaussian 0 Sig) := by
  rw [euler_aux_apply hb, lintegral_map hg (by fun_prop)]

private theorem integrable_norm_sq_add_smul (z : Vec d) (r : ℝ) :
    Integrable (fun w : Vec d ↦ ‖z + r • w‖ ^ 2) (multivariateGaussian 0 Sig) := by
  have h1 : MemLp (id : Vec d → Vec d) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have h2 : MemLp (fun w : Vec d ↦ z + r • w) (2 : ℕ) (multivariateGaussian 0 Sig) :=
    (memLp_const z).add (h1.const_smul r)
  exact h2.integrable_norm_pow two_ne_zero

private theorem integrable_norm_sq :
    Integrable (fun w : Vec d ↦ ‖w‖ ^ 2) (multivariateGaussian 0 Sig) := by
  simpa using integrable_norm_sq_add_smul (Sig := Sig) 0 1

private theorem integrable_inner_left (v : Vec d) :
    Integrable (fun w : Vec d ↦ ⟪v, w⟫) (multivariateGaussian 0 Sig) :=
  Integrable.const_inner v IsGaussian.integrable_id

private theorem integral_inner_left (v : Vec d) :
    ∫ w, ⟪v, w⟫ ∂(multivariateGaussian 0 Sig) = 0 := by
  have h := integral_inner (𝕜 := ℝ) (μ := multivariateGaussian (0 : Vec d) Sig)
    IsGaussian.integrable_id v
  simp only [id_eq, integral_id_multivariateGaussian, inner_zero_right] at h
  exact h

private theorem integrable_truncated (R : ℝ) :
    Integrable ({w : Vec d | ‖w‖ ≤ R}.indicator fun w ↦ ‖w‖ ^ 2) (multivariateGaussian 0 Sig) :=
  integrable_norm_sq.indicator (measurableSet_le measurable_norm measurable_const)

/-- A nondegenerate Gaussian vector `W` satisfies `𝔼[‖W‖² 1{‖W‖ ≤ R}] > 0` for some `R`. -/
private theorem exists_integral_truncated_pos [NeZero d] (hSig : Sig.PosDef) :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < ∫ w, {w : Vec d | ‖w‖ ≤ R}.indicator (fun w ↦ ‖w‖ ^ 2) w
      ∂(multivariateGaussian 0 Sig) := by
  by_contra! hc
  have h0 (n : ℕ) : ∀ᵐ w ∂(multivariateGaussian (0 : Vec d) Sig),
      {w : Vec d | ‖w‖ ≤ n}.indicator (fun w ↦ ‖w‖ ^ 2) w = 0 := by
    have hnn : 0 ≤ {w : Vec d | ‖w‖ ≤ n}.indicator fun w ↦ ‖w‖ ^ 2 := fun w ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) w
    exact (integral_eq_zero_iff_of_nonneg hnn (integrable_truncated n)).1
      (le_antisymm (hc n n.cast_nonneg) (integral_nonneg hnn))
  have h1 : ∀ᵐ w ∂(multivariateGaussian (0 : Vec d) Sig), w = 0 := by
    filter_upwards [ae_all_iff.2 h0] with w hw
    obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
    have h2 := hw n
    rw [Set.indicator_of_mem (show w ∈ {w : Vec d | ‖w‖ ≤ n} from hn)] at h2
    simpa using h2
  have h2 := variance_eval_multivariateGaussian (μ := (0 : Vec d)) hSig.posSemidef 0
  have h3 : (fun w : Vec d ↦ w 0) =ᵐ[multivariateGaussian (0 : Vec d) Sig] 0 := by
    filter_upwards [h1] with w hw
    simp [hw]
  rw [variance_congr h3, variance_zero] at h2
  exact (hSig.diag_pos (i := 0)).ne h2

/-- If `A + B ⟪v, w⟫ + D ‖w‖² 1{‖w‖ ≤ R} ≤ g(w)` for all `w`, then
`A + D 𝔼[‖W‖² 1{‖W‖ ≤ R}] ≤ 𝔼[g(W)]` for the centred Gaussian vector `W`. -/
private theorem integral_affine_le {R A B D : ℝ} {v : Vec d} {g : Vec d → ℝ}
    (hg : Integrable g (multivariateGaussian 0 Sig))
    (h : ∀ w, A + B * ⟪v, w⟫ + D * {w : Vec d | ‖w‖ ≤ R}.indicator (fun w ↦ ‖w‖ ^ 2) w ≤ g w) :
    A + D * ∫ w, {w : Vec d | ‖w‖ ≤ R}.indicator (fun w ↦ ‖w‖ ^ 2) w
      ∂(multivariateGaussian 0 Sig) ≤ ∫ w, g w ∂(multivariateGaussian 0 Sig) := by
  have h1 : Integrable (fun w : Vec d ↦ A + B * ⟪v, w⟫) (multivariateGaussian 0 Sig) :=
    (integrable_const A).add ((integrable_inner_left v).const_mul B)
  have h2 := (integrable_truncated (Sig := Sig) R).const_mul D
  have h3 := integral_mono (h1.add h2) hg h
  refine le_trans (le_of_eq ?_) h3
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_add (integrable_const A)
    ((integrable_inner_left v).const_mul B), integral_const_mul, integral_const_mul,
    integral_inner_left]
  simp

/-- The lower bound for one step of the Euler scheme in the case `‖x‖ ≤ 1`, where the noise provides
an additional gain. -/
private theorem regPower_step_of_le_one (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) {R h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hh : h * (3 + R) ^ 2 ≤ δ ^ 2) {x : Vec d} (hx : ‖x‖ ≤ 1)
    (w : Vec d) :
    (regPower α δ x + (1 + α) * regWeight α δ x * (h * ⟪x, limitDrift α x⟫) -
        α * (1 + α) / 4 * regWeight α δ x * (9 * h ^ 2)) +
      (1 + α) * regWeight α δ x * Real.sqrt h * ⟪x, w⟫ +
      α * (1 + α) / 4 * regWeight α δ x * (h / 2) *
        {w : Vec d | ‖w‖ ≤ R}.indicator (fun w ↦ ‖w‖ ^ 2) w ≤
      regPower α δ (x + h • limitDrift α x + Real.sqrt h • w) := by
  have hκ := regWeight_nonneg α δ x
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt h0
  have hs0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hs1 : h ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by nlinarith)
  set y : Vec d := h • limitDrift α x + Real.sqrt h • w with hy
  have hin : ⟪x, y⟫ = h * ⟪x, limitDrift α x⟫ + Real.sqrt h * ⟪x, w⟫ := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hF : ‖h • limitDrift α x‖ ≤ 3 * h := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [euler_aux_norm_limitDrift_le hα hα1 x]
  have hW : ‖Real.sqrt h • w‖ = Real.sqrt h * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs0]
  have ha : 0 ≤ α * (1 + α) / 4 * regWeight α δ x := by positivity
  rw [add_assoc x, ← hy]
  by_cases hw : ‖w‖ ≤ R
  · rw [Set.indicator_of_mem (show w ∈ {w : Vec d | ‖w‖ ≤ R} from hw)]
    have h2 : ‖y‖ ≤ Real.sqrt h * (3 + R) := by
      refine (norm_add_le _ _).trans ?_
      rw [hW]
      nlinarith
    have h3 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + δ ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (Real.sqrt h * (3 + R)) ^ 2 := by gcongr
        _ = h * (3 + R) ^ 2 := by rw [mul_pow, hsq]
        _ ≤ ‖x‖ ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have h4 : h / 2 * ‖w‖ ^ 2 - 9 * h ^ 2 ≤ ‖y‖ ^ 2 := by
      have h5 : Real.sqrt h * ‖w‖ ≤ ‖y‖ + 3 * h := by
        have h6 := norm_sub_le y (h • limitDrift α x)
        rw [hy, add_sub_cancel_left, hW] at h6
        linarith
      have h7 : (Real.sqrt h * ‖w‖) ^ 2 ≤ (‖y‖ + 3 * h) ^ 2 := by gcongr
      rw [mul_pow, hsq] at h7
      nlinarith [sq_nonneg (‖y‖ - 3 * h)]
    have h8 := regPower_add_ge_of_le hα hα1 hδ h3
    have h9 := mul_le_mul_of_nonneg_left h4 ha
    rw [hin] at h8
    linarith
  · rw [Set.indicator_of_notMem (show w ∉ {w : Vec d | ‖w‖ ≤ R} from hw)]
    have h8 := regPower_add_ge hα hα1 hδ x y
    have h9 : 0 ≤ α * (1 + α) / 4 * regWeight α δ x * (9 * h ^ 2) := by positivity
    rw [hin] at h8
    linarith

/-- For `0 < δ ≤ 1` we have `κ_δ(x) ‖x‖² ≤ 2 (1 + ‖x‖²)`. -/
private theorem regWeight_mul_norm_sq_le (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (x : Vec d) : regWeight α δ x * ‖x‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
  have hA : 0 < ‖x‖ ^ 2 + δ ^ 2 := by positivity
  have h1 : regPower α δ x = regWeight α δ x * (‖x‖ ^ 2 + δ ^ 2) := by
    rw [regPower, regWeight, ← Real.rpow_add_one hA.ne']
    congr 1
    ring
  have h2 := regPower_le hα hα1 hδ hδ1 x
  have h3 := mul_nonneg (regWeight_nonneg α δ x) (sq_nonneg δ)
  rw [h1] at h2
  linarith

private theorem integrable_regPower (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Vec d) (r : ℝ) :
    Integrable (fun w : Vec d ↦ regPower α δ (z + r • w)) (multivariateGaussian 0 Sig) := by
  have hc : Continuous fun w : Vec d ↦ regPower α δ (z + r • w) :=
    (continuous_regPower hα).comp (by fun_prop)
  refine (((integrable_const (1 : ℝ)).add (integrable_norm_sq_add_smul z r)).const_mul 2).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (regPower_nonneg _ _ _)]
  exact regPower_le hα hα1 hδ hδ1 _

/-- **One step of the Euler scheme.** There are constants `c > 0` and `C` such that for every
`δ ∈ (0, 1]` and every sufficiently small step `h` the scheme satisfies
`φ_δ(x) + c h κ_δ(x) ≤ 𝔼[φ_δ(x + h F(x) + √h W)] + C h (1 + ‖x‖²)` for all `x`. -/
theorem exists_regPower_step [NeZero d] (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) :
    ∃ c > 0, ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
      ∀ x : Vec d, regPower α δ x + c * h * regWeight α δ x ≤
        (∫ w, regPower α δ (x + h • limitDrift α x + Real.sqrt h • w)
          ∂(multivariateGaussian 0 Sig)) + C * h * (1 + ‖x‖ ^ 2) := by
  obtain ⟨R, hR, hc₃⟩ := exists_integral_truncated_pos hSig
  set c₃ : ℝ := ∫ w, {w : Vec d | ‖w‖ ≤ R}.indicator (fun w ↦ ‖w‖ ^ 2) w
    ∂(multivariateGaussian 0 Sig)
  refine ⟨α * (1 + α) * c₃ / 16, by positivity, 2 + α * (1 + α) * c₃ / 16, by positivity,
    fun δ hδ hδ1 ↦ ⟨min 1 (min (c₃ / 36) (δ ^ 2 / (3 + R) ^ 2)), by positivity, min_le_left _ _,
      fun h h0 hh x ↦ ?_⟩⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : h ≤ c₃ / 36 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : h * (3 + R) ^ 2 ≤ δ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ := regWeight_nonneg α δ x
  have hint := integrable_regPower (Sig := Sig) hα hα1 hδ hδ1 (x + h • limitDrift α x)
    (Real.sqrt h)
  have hd : -(2 * h * (1 + ‖x‖ ^ 2)) ≤
      (1 + α) * regWeight α δ x * (h * ⟪x, limitDrift α x⟫) := by
    have h4 := mul_le_mul_of_nonneg_left (euler_aux_inner_limitDrift_ge (α := α) x)
      (show 0 ≤ (1 + α) * regWeight α δ x * h by positivity)
    have h5 := mul_le_mul_of_nonneg_left (regWeight_mul_norm_sq_le hα hα1 hδ hδ1 x) h0
    have h6 : 0 ≤ (1 - α) * (h * (regWeight α δ x * ‖x‖ ^ 2)) := by
      have : 0 ≤ 1 - α := by linarith
      positivity
    linarith
  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hc : 0 ≤ α * (1 + α) * c₃ / 16 * h := by positivity
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have h4 := integral_affine_le hint (regPower_step_of_le_one hα hα1 hδ h0 h1 h3 hx)
    have h5 : 0 ≤ α * (1 + α) / 4 * regWeight α δ x * h * (c₃ / 4 - 9 * h) := by
      have : 0 ≤ c₃ / 4 - 9 * h := by linarith
      positivity
    have h6 := mul_nonneg hc hx0
    linarith
  · have h4 := integral_affine_le (R := R) (v := x) (D := 0) hint
      (A := regPower α δ x + (1 + α) * regWeight α δ x * (h * ⟪x, limitDrift α x⟫))
      (B := (1 + α) * regWeight α δ x * Real.sqrt h) fun w ↦ by
        have h5 := regPower_add_ge hα hα1 hδ x (h • limitDrift α x + Real.sqrt h • w)
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← add_assoc x] at h5
        linarith
    have h6 : regWeight α δ x ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg δ]) (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h6 hc
    have h8 := mul_nonneg hc hx0
    linarith

/-- The second moment after one step of the Euler scheme with step `h ≤ 1`:
`𝔼[1 + ‖x + h F(x) + √h W‖²] ≤ (1 + C h) (1 + ‖x‖²)` with `C = 11 + 𝔼[‖W‖²]`. -/
theorem integral_one_add_norm_sq_step_le (hα : 0 < α) (hα1 : α < 1) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (x : Vec d) :
    ∫ w, (1 + ‖x + h • limitDrift α x + Real.sqrt h • w‖ ^ 2) ∂(multivariateGaussian 0 Sig) ≤
      (1 + (11 + ∫ w, ‖w‖ ^ 2 ∂(multivariateGaussian (0 : Vec d) Sig)) * h) * (1 + ‖x‖ ^ 2) := by
  set S : ℝ := ∫ w, ‖w‖ ^ 2 ∂(multivariateGaussian (0 : Vec d) Sig)
  have hS : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  set z : Vec d := x + h • limitDrift α x with hz
  have h2 (w : Vec d) : 1 + ‖z + Real.sqrt h • w‖ ^ 2 =
      1 + ‖z‖ ^ 2 + 2 * Real.sqrt h * ⟪z, w⟫ + h * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h0]
    ring
  have h3 : ∫ w, (1 + ‖z + Real.sqrt h • w‖ ^ 2) ∂(multivariateGaussian 0 Sig) =
      1 + ‖z‖ ^ 2 + h * S := by
    have h4 : Integrable (fun w : Vec d ↦ 1 + ‖z‖ ^ 2 + 2 * Real.sqrt h * ⟪z, w⟫)
        (multivariateGaussian 0 Sig) :=
      (integrable_const _).add ((integrable_inner_left z).const_mul _)
    simp_rw [h2]
    rw [integral_add h4 (integrable_norm_sq.const_mul h), integral_add (integrable_const _)
      ((integrable_inner_left z).const_mul _), integral_const_mul, integral_const_mul,
      integral_inner_left]
    simp [S]
  have h5 : ‖z‖ ≤ ‖x‖ + h * (1 + 2 * ‖x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    gcongr
    exact euler_aux_norm_limitDrift_le hα hα1 x
  have h6 : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 + 11 * h * (1 + ‖x‖ ^ 2) := by
    have h7 : ‖z‖ ^ 2 ≤ (‖x‖ + h * (1 + 2 * ‖x‖)) ^ 2 := by gcongr
    have h8 : h * h * (1 + 2 * ‖x‖) ^ 2 ≤ h * 1 * (1 + 2 * ‖x‖) ^ 2 := by gcongr
    have h9 : 0 ≤ h * (‖x‖ - 1) ^ 2 := by positivity
    have h10 : 0 ≤ h * ‖x‖ ^ 2 := by positivity
    linarith
  have h11 : 0 ≤ h * S * ‖x‖ ^ 2 := by positivity
  rw [h3]
  linarith

/-! ### Summation over the steps -/

/-- Integrals with respect to the powers of a kernel: `∫ g dK^(n+1)(x) = ∫∫ g dK(y) dK^n(x)(y)`. -/
theorem euler_aux_lintegral_pow_succ {E : Type*} [MeasurableSpace E] (K : Kernel E E) (n : ℕ)
    (x : E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂((K ^ (n + 1)) x) = ∫⁻ y, ∫⁻ z, g z ∂(K y) ∂((K ^ n) x) := by
  rw [pow_succ']
  exact Kernel.lintegral_comp K (K ^ n) x hg

theorem euler_aux_lintegral_pow_zero {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    (x : E) {g : E → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, g z ∂((K ^ 0) x) = g x := by
  rw [pow_zero]
  exact lintegral_dirac' x hg

/-- Let `φ + c κ ≤ K φ + C V`, `K V ≤ q V` and `φ ≤ 2 V`. Then
`c (κ + K κ + ⋯ + K^(n-1) κ) ≤ (2 + n C) q^n V`. -/
private theorem mul_sum_lintegral_pow_le {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    {φ κ V : E → ℝ≥0∞} (hφ : Measurable φ) (hκ : Measurable κ) (hV : Measurable V)
    {c C q : ℝ≥0∞} (h1 : ∀ x, φ x + c * κ x ≤ ∫⁻ y, φ y ∂(K x) + C * V x)
    (h2 : ∀ x, ∫⁻ y, V y ∂(K x) ≤ q * V x) (h3 : ∀ x, φ x ≤ 2 * V x) (hq : 1 ≤ q) (n : ℕ)
    (x : E) :
    c * ∑ i ∈ Finset.range n, ∫⁻ y, κ y ∂((K ^ i) x) ≤ (2 + n * C) * q ^ n * V x := by
  have h4 (i : ℕ) : ∫⁻ y, V y ∂((K ^ i) x) ≤ q ^ i * V x := by
    induction i with
    | zero => rw [euler_aux_lintegral_pow_zero K x hV, pow_zero, one_mul]
    | succ i ih =>
      rw [euler_aux_lintegral_pow_succ K i x hV]
      calc ∫⁻ y, ∫⁻ z, V z ∂(K y) ∂((K ^ i) x) ≤ ∫⁻ y, q * V y ∂((K ^ i) x) := lintegral_mono h2
        _ = q * ∫⁻ y, V y ∂((K ^ i) x) := lintegral_const_mul q hV
        _ ≤ q * (q ^ i * V x) := by gcongr
        _ = q ^ (i + 1) * V x := by rw [pow_succ', mul_assoc]
  have h5 (m : ℕ) : φ x + c * ∑ i ∈ Finset.range m, ∫⁻ y, κ y ∂((K ^ i) x) ≤
      ∫⁻ y, φ y ∂((K ^ m) x) + C * ∑ i ∈ Finset.range m, ∫⁻ y, V y ∂((K ^ i) x) := by
    induction m with
    | zero => rw [euler_aux_lintegral_pow_zero K x hφ, Finset.sum_range_zero, Finset.sum_range_zero,
        mul_zero, mul_zero]
    | succ m ih =>
      have h6 : ∫⁻ y, φ y ∂((K ^ m) x) + c * ∫⁻ y, κ y ∂((K ^ m) x) ≤
          ∫⁻ y, φ y ∂((K ^ (m + 1)) x) + C * ∫⁻ y, V y ∂((K ^ m) x) := by
        rw [euler_aux_lintegral_pow_succ K m x hφ, ← lintegral_const_mul c hκ,
          ← lintegral_const_mul C hV, ← lintegral_add_left hφ,
          ← lintegral_add_right _ (hV.const_mul C)]
        exact lintegral_mono h1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      calc φ x + (c * ∑ i ∈ Finset.range m, ∫⁻ y, κ y ∂((K ^ i) x) +
            c * ∫⁻ y, κ y ∂((K ^ m) x))
          = (φ x + c * ∑ i ∈ Finset.range m, ∫⁻ y, κ y ∂((K ^ i) x)) +
            c * ∫⁻ y, κ y ∂((K ^ m) x) := by rw [add_assoc]
        _ ≤ (∫⁻ y, φ y ∂((K ^ m) x) + C * ∑ i ∈ Finset.range m, ∫⁻ y, V y ∂((K ^ i) x)) +
            c * ∫⁻ y, κ y ∂((K ^ m) x) := by gcongr
        _ = (∫⁻ y, φ y ∂((K ^ m) x) + c * ∫⁻ y, κ y ∂((K ^ m) x)) +
            C * ∑ i ∈ Finset.range m, ∫⁻ y, V y ∂((K ^ i) x) := by ring
        _ ≤ (∫⁻ y, φ y ∂((K ^ (m + 1)) x) + C * ∫⁻ y, V y ∂((K ^ m) x)) +
            C * ∑ i ∈ Finset.range m, ∫⁻ y, V y ∂((K ^ i) x) := by gcongr
        _ = _ := by ring
  have h7 : ∫⁻ y, φ y ∂((K ^ n) x) ≤ 2 * (q ^ n * V x) := by
    calc ∫⁻ y, φ y ∂((K ^ n) x) ≤ ∫⁻ y, 2 * V y ∂((K ^ n) x) := lintegral_mono h3
      _ = 2 * ∫⁻ y, V y ∂((K ^ n) x) := lintegral_const_mul 2 hV
      _ ≤ _ := by gcongr; exact h4 n
  have h8 : ∑ i ∈ Finset.range n, ∫⁻ y, V y ∂((K ^ i) x) ≤ n * (q ^ n * V x) := by
    calc ∑ i ∈ Finset.range n, ∫⁻ y, V y ∂((K ^ i) x)
        ≤ ∑ _i ∈ Finset.range n, q ^ n * V x := by
          refine Finset.sum_le_sum fun i hi ↦ (h4 i).trans ?_
          gcongr
          exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc c * ∑ i ∈ Finset.range n, ∫⁻ y, κ y ∂((K ^ i) x)
      ≤ φ x + c * ∑ i ∈ Finset.range n, ∫⁻ y, κ y ∂((K ^ i) x) := le_add_self
    _ ≤ _ := h5 n
    _ ≤ 2 * (q ^ n * V x) + C * (n * (q ^ n * V x)) := by gcongr
    _ = _ := by ring

/-- **Occupation estimate.** For every `t ≥ 0` there is a constant `C` such that for every
`δ ∈ (0, 1]` and all sufficiently small steps `h` the Euler scheme `Y_0 = x, Y_1, Y_2, …` satisfies
`h ∑_{i<n} 𝔼[κ_δ(Y_i)] ≤ C (1 + ‖x‖²)` for all `n ≤ t/h`. The constant does not depend on `δ`. -/
theorem exists_occupation_le [NeZero d] (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ h₀ > 0, ∀ h : ℝ, 0 ≤ h → h ≤ h₀ →
      ∀ n : ℕ, n * h ≤ t → ∀ x : Vec d,
        ENNReal.ofReal h * ∑ i ∈ Finset.range n, ∫⁻ y, ENNReal.ofReal (regWeight α δ y)
          ∂((eulerKernel (limitDrift α) Sig h ^ i) x) ≤ ENNReal.ofReal (C * (1 + ‖x‖ ^ 2)) := by
  obtain ⟨c, hc, C₁, hC₁, hstep⟩ := exists_regPower_step hα hα1 hSig
  set C₂ : ℝ := 11 + ∫ w, ‖w‖ ^ 2 ∂(multivariateGaussian (0 : Vec d) Sig)
  have hC₂0 : 0 ≤ C₂ := add_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨(2 + C₁ * t) * Real.exp (C₂ * t) / c, by positivity, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨h₀, hh₀, hh₀1, hstep⟩ := hstep δ hδ hδ1
  refine ⟨h₀, hh₀, fun h h0 hh n hn x ↦ ?_⟩
  have hF := euler_aux_measurable_limitDrift (d := d) hα
  have hmφ : Measurable fun y : Vec d ↦ ENNReal.ofReal (regPower α δ y) :=
    (continuous_regPower hα).measurable.ennreal_ofReal
  have hmκ : Measurable fun y : Vec d ↦ ENNReal.ofReal (regWeight α δ y) :=
    (continuous_regWeight hδ).measurable.ennreal_ofReal
  have hmV : Measurable fun y : Vec d ↦ ENNReal.ofReal (1 + ‖y‖ ^ 2) := by fun_prop
  have h1 (x : Vec d) : ENNReal.ofReal (regPower α δ x) +
      ENNReal.ofReal (c * h) * ENNReal.ofReal (regWeight α δ x) ≤
      ∫⁻ y, ENNReal.ofReal (regPower α δ y) ∂(eulerKernel (limitDrift α) Sig h x) +
        ENNReal.ofReal (C₁ * h) * ENNReal.ofReal (1 + ‖x‖ ^ 2) := by
    rw [euler_aux_lintegral hF Sig h x hmφ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_regPower hα hα1 hδ hδ1 _ _)
      (Filter.Eventually.of_forall fun _ ↦ regPower_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (regPower_nonneg _ _ _)
        (mul_nonneg (by positivity) (regWeight_nonneg _ _ _)),
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ regPower_nonneg _ _ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hstep h h0 hh x)
  have h2 (x : Vec d) : ∫⁻ y, ENNReal.ofReal (1 + ‖y‖ ^ 2) ∂(eulerKernel (limitDrift α) Sig h x) ≤
      ENNReal.ofReal (1 + C₂ * h) * ENNReal.ofReal (1 + ‖x‖ ^ 2) := by
    have h3 := ofReal_integral_eq_lintegral_ofReal (μ := multivariateGaussian (0 : Vec d) Sig)
      (f := fun w ↦ 1 + ‖x + h • limitDrift α x + Real.sqrt h • w‖ ^ 2)
      ((integrable_const (1 : ℝ)).add (integrable_norm_sq_add_smul _ _))
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
    rw [euler_aux_lintegral hF Sig h x hmV, ← h3, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (integral_one_add_norm_sq_step_le hα hα1 h0 (hh.trans hh₀1) x)
  have h3 (x : Vec d) :
      ENNReal.ofReal (regPower α δ x) ≤ 2 * ENNReal.ofReal (1 + ‖x‖ ^ 2) := by
    refine (ENNReal.ofReal_le_ofReal (regPower_le hα hα1 hδ hδ1 x)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C₂ * h) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C₂ * h := by positivity
    linarith
  have h5 := mul_sum_lintegral_pow_le (eulerKernel (limitDrift α) Sig h) hmφ hmκ hmV h1 h2 h3 h4 n x
  have h6 : (2 + n * ENNReal.ofReal (C₁ * h)) * ENNReal.ofReal (1 + C₂ * h) ^ n *
      ENNReal.ofReal (1 + ‖x‖ ^ 2) ≤
      ENNReal.ofReal ((2 + C₁ * t) * Real.exp (C₂ * t) * (1 + ‖x‖ ^ 2)) := by
    have h7 : 2 + n * ENNReal.ofReal (C₁ * h) = ENNReal.ofReal (2 + n * (C₁ * h)) := by
      rw [ENNReal.ofReal_add two_pos.le (by positivity), ENNReal.ofReal_mul n.cast_nonneg,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [h7, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : (n : ℝ) * (C₁ * h) ≤ C₁ * t := by
      calc (n : ℝ) * (C₁ * h) = C₁ * (n * h) := by ring
        _ ≤ C₁ * t := by gcongr
    have h9 : (1 + C₂ * h) ^ n ≤ Real.exp (C₂ * t) := by
      calc (1 + C₂ * h) ^ n ≤ Real.exp (C₂ * h) ^ n := by
            gcongr
            linarith [Real.add_one_le_exp (C₂ * h)]
        _ = Real.exp (C₂ * (n * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (C₂ * t) := by gcongr
    gcongr
  have h10 : ENNReal.ofReal h = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * h) := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hc.ne']
  rw [h10, mul_assoc]
  calc ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (c * h) * ∑ i ∈ Finset.range n,
        ∫⁻ y, ENNReal.ofReal (regWeight α δ y) ∂((eulerKernel (limitDrift α) Sig h ^ i) x))
      ≤ ENNReal.ofReal c⁻¹ *
        ENNReal.ofReal ((2 + C₁ * t) * Real.exp (C₂ * t) * (1 + ‖x‖ ^ 2)) := by
        gcongr
        exact h5.trans h6
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Gaussian

end RWSD
