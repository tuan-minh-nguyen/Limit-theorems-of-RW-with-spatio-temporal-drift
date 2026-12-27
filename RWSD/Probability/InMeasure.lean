module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Convergence in measure of sums -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

theorem tendstoInMeasure_add {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f g : ι → Ω → E} {f' g' : Ω → E} (hf : TendstoInMeasure μ f l f')
    (hg : TendstoInMeasure μ g l g') :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) l (fun ω ↦ f' ω + g' ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ ?_
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω hc
  have h1 : f n ω + g n ω - (f' ω + g' ω) = (f n ω - f' ω) + (g n ω - g' ω) := by abel
  have h2 := norm_add_le (f n ω - f' ω) (g n ω - g' ω)
  rw [← h1] at h2
  linarith [hc.1, hc.2]

theorem tendstoInMeasure_const_mul {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {f' : Ω → ℝ}
    (hf : TendstoInMeasure μ f l f') (c : ℝ) :
    TendstoInMeasure μ (fun n ω ↦ c * f n ω) l (fun ω ↦ c * f' ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf (ε / (|c| + 1))
    (div_pos hε hc)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hc]
  rw [← mul_sub, norm_mul, Real.norm_eq_abs c] at hω
  nlinarith [norm_nonneg (f n ω - f' ω)]

theorem tendstoInMeasure_const {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    (f : Ω → E) : TendstoInMeasure μ (fun _ : ι ↦ f) l f := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa [not_le.2 hε] using tendsto_const_nhds

/-- Convergence in measure of a finite linear combination. -/
theorem tendstoInMeasure_sum {ι κ : Type*} {l : Filter ι} (s : Finset κ) (c : κ → ℝ)
    {f : κ → ι → Ω → ℝ} {f' : κ → Ω → ℝ} (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) l (f' i)) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ s, c i * f i n ω) l (fun ω ↦ ∑ i ∈ s, c i * f' i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendstoInMeasure_const (fun _ ↦ (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoInMeasure_add
      (tendstoInMeasure_const_mul (hf a (Finset.mem_insert_self a s)) (c a))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence in measure to zero follows from convergence of the first absolute moments. -/
theorem tendstoInMeasure_of_integral_norm {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f : ι → Ω → E} {f' : Ω → E} (hint : ∀ n, Integrable (fun ω ↦ ‖f n ω - f' ω‖) μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖f n ω - f' ω‖ ∂μ) l (𝓝 0)) : TendstoInMeasure μ f l f' := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (ε⁻¹ * ∫ ω, ‖f n ω - f' ω‖ ∂μ)) l (𝓝 0) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (h.const_mul ε⁻¹)
    rw [mul_zero, ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ ?_
  have h2 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ norm_nonneg (f n ω - f' ω)) (hint n) ε
  by_cases hfin : μ {ω | ε ≤ ‖f n ω - f' ω‖} = ∞
  · exact absurd ((hint n).measure_ge_lt_top hε) (by rw [hfin]; simp)
  · rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
    exact h2

/-! ### Convergence in `L²` -/

/-- Convergence of the second moments to zero is convergence to zero in `L²`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have h1 : ∀ n, eLpNorm (f n) 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, ‖f n ω‖ ^ 2 ∂μ)) := fun n ↦ by
    rw [(hf n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  simp only [h1]
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h.sqrt)
  rwa [ENNReal.ofReal_zero] at h2

/-- Convergence of the second moments to zero implies convergence to zero in measure. -/
theorem tendstoInMeasure_zero_of_tendsto_integral_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖f n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) : TendstoInMeasure μ f atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n ↦ (hf n).aestronglyMeasurable)
    aestronglyMeasurable_zero ?_
  simpa only [sub_zero] using tendsto_eLpNorm_two_of_tendsto_integral hf h

/-- Convergence in `L²` implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_integral_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E} {f' : Ω → E} (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, ‖f n ω - f' ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop f' := by
  have h1 := tendstoInMeasure_zero_of_tendsto_integral_sq (fun n ↦ (hf n).sub hf') h
  rw [tendstoInMeasure_iff_norm] at h1 ⊢
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using h1

end RWSD
