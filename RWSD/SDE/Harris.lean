module

public import RWSD.SDE.Harris.Contraction
public import RWSD.SDE.Harris.SetwiseLimit
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Invariance

/-! # Harris' theorem

Let `P` be a Markov kernel on a measurable space `E` and let `V : E → [0, ∞)` be a measurable
function with `P V ≤ γ V + K`, where `0 ≤ γ < 1` and `K ≥ 0`. If the sublevel set `{V ≤ R}` is small
for some `R > 2 K / (1 - γ)`, then `P` has exactly one invariant probability measure `π`, and
`P ^ n f x` converges to `π f` geometrically fast, uniformly over all measurable functions `f` with
`|f| ≤ 1 + V`. This is Theorem D.3 of the manuscript.

* `exists_invariant_of_drift_of_small`: here `{V ≤ R}` is small in the sense that for some `κ > 0`
  the inequality `κ ≤ P x A + P y Aᶜ` holds for all measurable sets `A` and all `x`, `y` with
  `V x ≤ R` and `V y ≤ R`. Equivalently, the total variation distance `sup_A |P x A - P y A|` of
  `P x` and `P y` is at most `1 - κ`.
* `exists_invariant_of_drift_of_minorisation`: here `{V ≤ R}` is small in the sense that for some
  `α > 0` and some probability measure `ν` the inequality `α ν A ≤ P x A` holds for all measurable
  sets `A` and all `x` with `V x ≤ R`.

The proof follows M. Hairer and J. C. Mattingly, *Yet another look at Harris' ergodic theorem for
Markov chains*. By the contraction estimate `P ^ n f x - P ^ n f y` decays geometrically. Hence the
measures `P ^ n x₀` converge setwise, with a geometric rate which is uniform over all measurable
sets, and the limit is the invariant probability measure. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace RWSD

namespace Harris

variable {E : Type*} [MeasurableSpace E]

/-! ### Powers of the kernel -/

private theorem isMarkovKernel_pow (P : Kernel E E) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (P ^ n) := by
  induction n with
  | zero => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel E E))
  | succ n ih => exact (inferInstance : IsMarkovKernel ((P ^ n) ∘ₖ P))

private theorem pow_zero_apply (P : Kernel E E) (x : E) : (P ^ 0) x = Measure.dirac x :=
  Kernel.id_apply x

private theorem pow_succ_apply (P : Kernel E E) (n : ℕ) (x : E) :
    (P ^ (n + 1)) x = ((P ^ n) ∘ₖ P) x := rfl

private theorem pow_succ_apply' (P : Kernel E E) (n : ℕ) (x : E) :
    (P ^ (n + 1)) x = (P ∘ₖ (P ^ n)) x := by
  rw [pow_succ']
  rfl

private theorem integral_pow_succ {P : Kernel E E} {f : E → ℝ} {n : ℕ} {x : E}
    (hf : Integrable f ((P ^ (n + 1)) x)) :
    ∫ z, f z ∂((P ^ (n + 1)) x) = ∫ y, ∫ z, f z ∂((P ^ n) y) ∂(P x) := by
  rw [pow_succ_apply] at hf ⊢
  exact Kernel.integral_comp hf

private theorem invariant_pow {P : Kernel E E} {π : Measure E} (hπ : Kernel.Invariant P π)
    (n : ℕ) : Kernel.Invariant (P ^ n) π := by
  induction n with
  | zero => exact Measure.id_comp
  | succ n ih => exact ih.comp hπ

/-- The drift condition `P V ≤ γ V + K` bounds the integrals of `V` with respect to all powers of
the kernel: `P ^ n V ≤ γ ^ n V + K / (1 - γ)`. -/
theorem lintegral_ofReal_pow_le (P : Kernel E E) [IsMarkovKernel P] {V : E → ℝ}
    (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (γ * V x + K))
    (n : ℕ) (x : E) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ n) x) ≤ ENNReal.ofReal (γ ^ n * V x + K / (1 - γ)) := by
  have hγ : 0 < 1 - γ := by linarith
  have hV0x := hV0 x
  induction n with
  | zero =>
    rw [pow_zero_apply, lintegral_dirac' _ hV.ennreal_ofReal, pow_zero, one_mul]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have hP := isMarkovKernel_pow P n
    rw [pow_succ_apply', Kernel.lintegral_comp _ _ _ hV.ennreal_ofReal]
    calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (V z) ∂(P y) ∂((P ^ n) x)
        ≤ ∫⁻ y, (ENNReal.ofReal γ * ENNReal.ofReal (V y) + ENNReal.ofReal K) ∂((P ^ n) x) :=
          lintegral_mono fun y ↦ (hdrift y).trans <| by
            rw [ENNReal.ofReal_add (mul_nonneg hγ0 (hV0 y)) hK, ENNReal.ofReal_mul hγ0]
      _ = ENNReal.ofReal γ * ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ n) x) + ENNReal.ofReal K := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hV.ennreal_ofReal,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal γ * ENNReal.ofReal (γ ^ n * V x + K / (1 - γ)) + ENNReal.ofReal K := by
          gcongr
      _ = ENNReal.ofReal (γ ^ (n + 1) * V x + K / (1 - γ)) := by
          rw [← ENNReal.ofReal_mul hγ0, ← ENNReal.ofReal_add (by positivity) hK]
          congr 1
          field_simp
          ring

/-! ### Functions bounded by `1 + V` -/

private theorem integrable_of_lintegral_ofReal_le {μ : Measure E} {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {c : ℝ}
    (h : ∫⁻ y, ENNReal.ofReal (V y) ∂μ ≤ ENNReal.ofReal c) : Integrable V μ :=
  (lintegral_ofReal_ne_top_iff_integrable hV.aestronglyMeasurable (ae_of_all _ hV0)).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

private theorem integrable_of_abs_le_one_add {μ : Measure E} [IsFiniteMeasure μ] {V f : E → ℝ}
    (hVμ : Integrable V μ) (hf : Measurable f) (hfV : ∀ x, |f x| ≤ 1 + V x) : Integrable f μ :=
  ((integrable_const 1).add hVμ).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hfV x))

private theorem abs_indicator_one_le {X : Type*} {V : X → ℝ} (hV0 : ∀ x, 0 ≤ V x) {A : Set X}
    (x : X) : |A.indicator (1 : X → ℝ) x| ≤ 1 + V x := by
  have h1 := hV0 x
  by_cases hx : x ∈ A
  · simp [hx, h1]
  · rw [Set.indicator_of_notMem hx, abs_zero]
    linarith

/-- If `|φ x - φ y| ≤ c (1 + V x + V y)` for all `y`, then the value `φ x` differs from the mean of
`φ` under a probability measure `ρ` by at most `c (1 + V x + ∫ V dρ)`. -/
private theorem abs_apply_sub_integral_le {ρ : Measure E} [IsProbabilityMeasure ρ] {V φ : E → ℝ}
    (hVρ : Integrable V ρ) (hφ : Measurable φ) {c : ℝ} {x : E}
    (h : ∀ y, |φ x - φ y| ≤ c * (1 + V x + V y)) :
    |φ x - ∫ y, φ y ∂ρ| ≤ c * (1 + V x + ∫ y, V y ∂ρ) := by
  have h1 : Integrable (fun y ↦ c * (1 + V x + V y)) ρ :=
    ((integrable_const (1 + V x)).add hVρ).const_mul c
  have h2 : Integrable (fun y ↦ φ x - φ y) ρ :=
    h1.mono' (hφ.const_sub _).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (h y))
  have h3 : Integrable φ ρ :=
    ((integrable_const (φ x)).sub h2).congr (ae_of_all _ fun y ↦ by simp)
  have h4 : ∫ y, (φ x - φ y) ∂ρ = φ x - ∫ y, φ y ∂ρ := by
    rw [integral_sub (integrable_const _) h3]
    simp
  have h5 : ∫ y, c * (1 + V x + V y) ∂ρ = c * (1 + V x + ∫ y, V y ∂ρ) := by
    rw [integral_const_mul, integral_add (integrable_const _) hVρ]
    simp
  rw [← h4, ← h5]
  exact norm_integral_le_of_norm_le h1 (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (h y))

/-! ### Geometric loss of memory -/

/-- Geometric loss of memory: under the drift condition and the small set condition the integrals of
a measurable function `f` with `|f| ≤ 1 + V` with respect to `P ^ n x` and `P ^ n y` differ by at
most `L q ^ n (1 + V x + V y)`, where `L` and `q < 1` do not depend on `f`, `n`, `x` and `y`. -/
theorem exists_forall_abs_integral_pow_sub_le [Nonempty E] (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVi : ∀ (n : ℕ) (x : E), Integrable V ((P ^ n) x))
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K)
    (hVP : ∀ x, ∫ y, V y ∂(P x) ≤ γ * V x + K)
    {R κ : ℝ} (hR : 2 * K / (1 - γ) < R) (hκ : 0 < κ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal κ ≤ P x A + P y Aᶜ) :
    ∃ L q : ℝ, 0 < L ∧ 0 < q ∧ q < 1 ∧ ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1 + V x) →
      ∀ (n : ℕ) (x y : E),
        |∫ z, f z ∂((P ^ n) x) - ∫ z, f z ∂((P ^ n) y)| ≤ L * q ^ n * (1 + V x + V y) := by
  have hVi1 : ∀ x, Integrable V (P x) := fun x ↦ by simpa only [pow_one] using hVi 1 x
  obtain ⟨β, q, hβ, hq0, hq1, hcontr⟩ :=
    exists_forall_abs_integral_sub_le P hV0 hVi1 hγ0 hγ1 hK hVP hR hκ hsmall
  refine ⟨(1 + 1 / β) * (2 + β), q, by positivity, hq0, hq1, fun f hf hfV n x y ↦ ?_⟩
  have key : ∀ x y, |∫ z, f z ∂((P ^ n) x) - ∫ z, f z ∂((P ^ n) y)| ≤
      (1 + 1 / β) * q ^ n * (2 + β * (V x + V y)) := by
    induction n with
    | zero =>
      intro x y
      rw [pow_zero_apply, pow_zero_apply, integral_dirac' _ _ hf.stronglyMeasurable,
        integral_dirac' _ _ hf.stronglyMeasurable, pow_zero, mul_one]
      have h1 := abs_le.1 (hfV x)
      have h2 := abs_le.1 (hfV y)
      have h3 : (1 + 1 / β) * (2 + β * (V x + V y)) =
          2 + β * (V x + V y) + 2 / β + (V x + V y) := by
        field_simp
        ring
      have h4 : 0 ≤ β * (V x + V y) := mul_nonneg hβ.le (add_nonneg (hV0 x) (hV0 y))
      have h5 : 0 < 2 / β := by positivity
      rw [h3, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ n ih =>
      intro x y
      have hP := isMarkovKernel_pow P (n + 1)
      have h1 : ∀ x, ∫ z, f z ∂((P ^ (n + 1)) x) = ∫ y, ∫ z, f z ∂((P ^ n) y) ∂(P x) := fun x ↦
        integral_pow_succ (integrable_of_abs_le_one_add (hVi (n + 1) x) hf hfV)
      rw [h1, h1]
      refine (hcontr _ _ hf.stronglyMeasurable.integral_kernel.measurable
        (by positivity) ih x y).trans_eq ?_
      ring
  refine (key x y).trans ?_
  have h1 : 2 + β * (V x + V y) ≤ (2 + β) * (1 + V x + V y) := by
    have h2 := hV0 x
    have h3 := hV0 y
    linarith
  calc (1 + 1 / β) * q ^ n * (2 + β * (V x + V y))
      ≤ (1 + 1 / β) * q ^ n * ((2 + β) * (1 + V x + V y)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + 1 / β) * (2 + β) * q ^ n * (1 + V x + V y) := by ring

/-! ### The invariant probability measure -/

/-- Geometric loss of memory gives an invariant probability measure, which integrates `V` if the
integrals of `V` with respect to `P ^ n x` are bounded in `n`. -/
theorem exists_invariant_of_forall_abs_integral_pow_sub_le [Nonempty E] (P : Kernel E E)
    [IsMarkovKernel P] {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {c : E → ℝ}
    (hVc : ∀ (n : ℕ) (x : E),
      ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ n) x) ≤ ENNReal.ofReal (c x))
    {L q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1 + V x) → ∀ (n : ℕ) (x y : E),
      |∫ z, f z ∂((P ^ n) x) - ∫ z, f z ∂((P ^ n) y)| ≤ L * q ^ n * (1 + V x + V y)) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ Kernel.Invariant P π ∧ Integrable V π := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hP := isMarkovKernel_pow P
  have hVi : ∀ n, Integrable V ((P ^ n) x₀) := fun n ↦
    integrable_of_lintegral_ofReal_le hV hV0 (hVc n x₀)
  have hVi1 : Integrable V (P x₀) := by simpa only [pow_one] using hVi 1
  have hstep : ∀ A, MeasurableSet A → ∀ n, |((P ^ n) x₀).real A - ((P ^ (n + 1)) x₀).real A| ≤
      L * (1 + V x₀ + ∫ y, V y ∂(P x₀)) * q ^ n := by
    intro A hA n
    have hf : Measurable (A.indicator (1 : E → ℝ)) := measurable_one.indicator hA
    rw [← integral_indicator_one hA, ← integral_indicator_one hA, integral_pow_succ
      (integrable_of_abs_le_one_add (hVi (n + 1)) hf (abs_indicator_one_le hV0))]
    refine (abs_apply_sub_integral_le hVi1 hf.stronglyMeasurable.integral_kernel.measurable
      (h _ hf (abs_indicator_one_le hV0) n x₀)).trans_eq ?_
    ring
  obtain ⟨π, hπ1, hπ⟩ := exists_isProbabilityMeasure_forall_tendsto hq0 hq1 hstep
  refine ⟨π, hπ1, ?_, integrable_of_lintegral_ofReal_le hV hV0 (c := c x₀) ?_⟩
  · refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.2 fun A hA ↦ ?_)
    rw [Measure.bind_apply hA P.aemeasurable]
    have h1 := lintegral_ofReal_le_liminf_of_forall_tendsto hπ
      (P.measurable_coe hA).ennreal_toReal fun _ ↦ ENNReal.toReal_nonneg
    simp only [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Kernel.pow_succ_apply_eq_lintegral P _ x₀ hA] at h1
    rwa [((tendsto_add_atTop_iff_nat 1).2 (hπ A hA)).liminf_eq] at h1
  · exact (lintegral_ofReal_le_liminf_of_forall_tendsto hπ hV hV0).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ hVc n x₀).frequently)

/-- Geometric loss of memory for `f` gives geometric convergence of `P ^ n f x` to `π f`, where `π`
is any invariant probability measure which integrates `V`. -/
theorem abs_integral_pow_sub_integral_le (P : Kernel E E) [IsMarkovKernel P] {V : E → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) {L q : ℝ} (hL : 0 ≤ L) (hq0 : 0 ≤ q) {f : E → ℝ} (hf : Measurable f)
    (hfV : ∀ x, |f x| ≤ 1 + V x)
    (h : ∀ (n : ℕ) (x y : E),
      |∫ z, f z ∂((P ^ n) x) - ∫ z, f z ∂((P ^ n) y)| ≤ L * q ^ n * (1 + V x + V y))
    {π : Measure E} [IsProbabilityMeasure π] (hπ : Kernel.Invariant P π) (hVπ : Integrable V π)
    (n : ℕ) (x : E) :
    |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ L * (1 + ∫ y, V y ∂π) * q ^ n * (1 + V x) := by
  have h1 : ∫ y, f y ∂π = ∫ y, ∫ z, f z ∂((P ^ n) y) ∂π := by
    have h2 : Integrable f ((P ^ n : Kernel E E) ∘ₘ π) := by
      rw [(invariant_pow hπ n).def]
      exact integrable_of_abs_le_one_add hVπ hf hfV
    rw [Measure.comp_eq_comp_const_apply] at h2
    have h3 := Kernel.integral_comp h2
    rwa [← Measure.comp_eq_comp_const_apply, (invariant_pow hπ n).def, Kernel.const_apply] at h3
  rw [h1]
  refine (abs_apply_sub_integral_le hVπ hf.stronglyMeasurable.integral_kernel.measurable
    (h n x)).trans ?_
  have h4 : 0 ≤ ∫ y, V y ∂π := integral_nonneg hV0
  have h5 : 1 + V x + ∫ y, V y ∂π ≤ (1 + ∫ y, V y ∂π) * (1 + V x) := by
    have h6 := mul_nonneg h4 (hV0 x)
    linarith
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  ring

/-- Geometric convergence of `P ^ n f x` to `π f`, uniformly over all measurable functions `f` with
`|f| ≤ 1 + V`, implies that `P ^ n x` converges setwise to `π`. -/
theorem tendsto_pow_apply_of_forall_abs_integral_sub_le (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {π : Measure E} [IsProbabilityMeasure π] {M q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1 + V x) → ∀ (n : ℕ) (x : E),
      |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ M * q ^ n * (1 + V x))
    {A : Set E} (hA : MeasurableSet A) (x : E) :
    Tendsto (fun n ↦ (P ^ n) x A) atTop (𝓝 (π A)) := by
  have hP := isMarkovKernel_pow P
  have h1 : Tendsto (fun n : ℕ ↦ M * q ^ n * (1 + V x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M).mul_const (1 + V x)
  refine (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h1)
  have h2 := h (A.indicator 1) (measurable_one.indicator hA) (abs_indicator_one_le hV0) n x
  rwa [integral_indicator_one hA, integral_indicator_one hA] at h2

/-- If `P ^ n x` converges setwise to `π` for every `x`, then every invariant probability measure of
`P` is equal to `π`. -/
theorem eq_of_invariant_of_forall_tendsto (P : Kernel E E) [IsMarkovKernel P] {π π' : Measure E}
    [IsProbabilityMeasure π']
    (h : ∀ A, MeasurableSet A → ∀ x, Tendsto (fun n ↦ (P ^ n) x A) atTop (𝓝 (π A)))
    (hπ' : Kernel.Invariant P π') : π' = π := by
  have hP := isMarkovKernel_pow P
  ext A hA
  have h1 : ∀ n, ∫⁻ x, (P ^ n) x A ∂π' = π' A := fun n ↦ by
    rw [← Measure.bind_apply hA (Kernel.aemeasurable _), (invariant_pow hπ' n).def]
  have h2 : Tendsto (fun n ↦ ∫⁻ x, (P ^ n) x A ∂π') atTop (𝓝 (∫⁻ _, π A ∂π')) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ Kernel.measurable_coe _ hA)
      (fun n ↦ ae_of_all _ fun x ↦ prob_le_one) (by simp) (ae_of_all _ fun x ↦ h A hA x)
  simp only [h1, lintegral_const, measure_univ, mul_one] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

end Harris

/-! ### Harris' theorem -/

/-- **Harris' theorem.** Let `P` be a Markov kernel on `E` and let `V : E → [0, ∞)` be a measurable
function such that `P V ≤ γ V + K`, where `0 ≤ γ < 1` and `K ≥ 0`. Suppose that there are
`R > 2 K / (1 - γ)` and `κ > 0` such that `κ ≤ P x A + P y Aᶜ` for all measurable sets `A` and all
`x`, `y` with `V x ≤ R` and `V y ≤ R`. Then `P` has exactly one invariant probability measure `π`,
the function `V` is integrable with respect to `π`, and there are `M > 0` and `q ∈ (0, 1)` such that
`|P ^ n f x - π f| ≤ M q ^ n (1 + V x)` for all `n`, all `x` and all measurable functions `f` with
`|f| ≤ 1 + V`. -/
theorem exists_invariant_of_drift_of_small {E : Type*} [MeasurableSpace E] [Nonempty E]
    (P : Kernel E E) [IsMarkovKernel P] {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (γ * V x + K))
    {R κ : ℝ} (hR : 2 * K / (1 - γ) < R) (hκ : 0 < κ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal κ ≤ P x A + P y Aᶜ) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ Kernel.Invariant P π ∧
      (∀ π' : Measure E, IsProbabilityMeasure π' → Kernel.Invariant P π' → π' = π) ∧
      Integrable V π ∧ ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ f : E → ℝ, Measurable f →
        (∀ x, |f x| ≤ 1 + V x) → ∀ (n : ℕ) (x : E),
          |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ M * q ^ n * (1 + V x) := by
  have hVc : ∀ (n : ℕ) (x : E),
      ∫⁻ y, ENNReal.ofReal (V y) ∂((P ^ n) x) ≤ ENNReal.ofReal (V x + K / (1 - γ)) := fun n x ↦ by
    refine (Harris.lintegral_ofReal_pow_le P hV hV0 hγ0 hγ1 hK hdrift n x).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact mul_le_of_le_one_left (hV0 x) (pow_le_one₀ hγ0 hγ1.le)
  have hVi : ∀ (n : ℕ) (x : E), Integrable V ((P ^ n) x) := fun n x ↦
    Harris.integrable_of_lintegral_ofReal_le hV hV0 (hVc n x)
  have hVP : ∀ x, ∫ y, V y ∂(P x) ≤ γ * V x + K := fun x ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hV.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg hγ0 (hV0 x)) hK) (hdrift x)
  obtain ⟨L, q, hL, hq0, hq1, h⟩ :=
    Harris.exists_forall_abs_integral_pow_sub_le P hV0 hVi hγ0 hγ1 hK hVP hR hκ hsmall
  obtain ⟨π, hπ1, hπ, hVπ⟩ :=
    Harris.exists_invariant_of_forall_abs_integral_pow_sub_le P hV hV0 hVc hq0.le hq1 h
  have hconv := fun f hf hfV ↦
    Harris.abs_integral_pow_sub_integral_le P hV0 hL.le hq0.le hf hfV (h f hf hfV) hπ hVπ
  have hm : 0 ≤ ∫ y, V y ∂π := integral_nonneg hV0
  refine ⟨π, hπ1, hπ, fun π' _ hπ' ↦ ?_, hVπ, L * (1 + ∫ y, V y ∂π), q, by positivity, hq0, hq1,
    hconv⟩
  exact Harris.eq_of_invariant_of_forall_tendsto P (fun A hA x ↦
    Harris.tendsto_pow_apply_of_forall_abs_integral_sub_le P hV0 hq0.le hq1 hconv hA x) hπ'

/-- **Harris' theorem with a minorisation condition.** Let `P` be a Markov kernel on `E` and let
`V : E → [0, ∞)` be a measurable function such that `P V ≤ γ V + K`, where `0 ≤ γ < 1` and `K ≥ 0`.
Suppose that there are `R > 2 K / (1 - γ)`, `α > 0` and a probability measure `ν` such that
`α ν A ≤ P x A` for all measurable sets `A` and all `x` with `V x ≤ R`. Then `P` has exactly one
invariant probability measure `π`, the function `V` is integrable with respect to `π`, and there are
`M > 0` and `q ∈ (0, 1)` such that `|P ^ n f x - π f| ≤ M q ^ n (1 + V x)` for all `n`, all `x` and
all measurable functions `f` with `|f| ≤ 1 + V`. -/
theorem exists_invariant_of_drift_of_minorisation {E : Type*} [MeasurableSpace E] [Nonempty E]
    (P : Kernel E E) [IsMarkovKernel P] {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (γ * V x + K))
    {R : ℝ} (hR : 2 * K / (1 - γ) < R)
    (hminor : ∃ (α : ℝ) (ν : Measure E), 0 < α ∧ IsProbabilityMeasure ν ∧
      ∀ x, V x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ P x A) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ Kernel.Invariant P π ∧
      (∀ π' : Measure E, IsProbabilityMeasure π' → Kernel.Invariant P π' → π' = π) ∧
      Integrable V π ∧ ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ f : E → ℝ, Measurable f →
        (∀ x, |f x| ≤ 1 + V x) → ∀ (n : ℕ) (x : E),
          |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ M * q ^ n * (1 + V x) := by
  obtain ⟨α, ν, hα, hν, h⟩ := hminor
  refine exists_invariant_of_drift_of_small P hV hV0 hγ0 hγ1 hK hdrift hR hα
    fun x y hx hy A hA ↦ ?_
  calc ENNReal.ofReal α = ENNReal.ofReal α * ν A + ENNReal.ofReal α * ν Aᶜ := by
        rw [← mul_add, prob_add_prob_compl hA, mul_one]
    _ ≤ P x A + P y Aᶜ := add_le_add (h x hx A hA) (h y hy _ hA.compl)

end RWSD
