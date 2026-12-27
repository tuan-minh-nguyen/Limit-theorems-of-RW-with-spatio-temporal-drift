module

public import RWSD.SDE.EulerConvergence
public import RWSD.SDE.EulerMoments
public import RWSD.SDE.Transition
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The transition semigroup of the limiting equation

Suppose that the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with the drift `F(x) = -x/2 + H(x)`
has a weak solution for every initial law. Let `K_h` be the transition kernel of the Euler scheme
with step `h`. For every `t ≥ 0` and every `x` the measures `K_{t/(N+1)}^(N+1)(x)` converge weakly
to the law of `X_t`, where `X` is a weak solution with `X_0 = x`. The limits define the transition
semigroup `Q` of the equation.

* `exists_isLimitSemigroup`: the limits exist and are Markov kernels.
* `IsLimitSemigroup.integral_mul_eq`: the Markov property `𝔼[g f(X_{s+t})] = 𝔼[g (Q_t f)(X_s)]` for
  every weak solution `X`, every bounded measurable `f` and every bounded `ℱ_s`-measurable `g`.
* `IsLimitSemigroup.condExp_eq`: the Markov property `𝔼[f(X_{s+t}) | ℱ_s] = (Q_t f)(X_s)`.
* `IsLimitSemigroup.map_add_eq`: if `X_s` has the law `ν`, then `X_{s+t}` has the law `ν Q_t`.
* `IsLimitSemigroup.add_eq_comp`: the semigroup property `Q_{s+t} = Q_s Q_t`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### Weak limits of kernels -/

/-- Let `κ_n` be kernels and let `μ(x)` be probability measures such that `∫ f dκ_n(x) → ∫ f dμ(x)`
for every `x` and every bounded continuous function `f`. Then `x ↦ μ(x)` is measurable. -/
theorem measurable_of_forall_tendsto_integral {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace F] [HasOuterApproxClosed F] [MeasurableSpace F] [BorelSpace F]
    {κ : ℕ → Kernel E F} {μ : E → Measure F} [∀ x, IsProbabilityMeasure (μ x)]
    (h : ∀ (x : E) (f : F →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ y, f y ∂(κ n x)) atTop (𝓝 (∫ y, f y ∂(μ x)))) : Measurable μ := by
  have h1 (f : F →ᵇ ℝ) : Measurable fun x ↦ ∫ y, f y ∂(μ x) :=
    measurable_of_tendsto_metrizable
      (fun n ↦ f.continuous.stronglyMeasurable.integral_kernel.measurable)
      (tendsto_pi_nhds.2 fun x ↦ h x f)
  refine .measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    fun C (hC : IsClosed C) ↦ ?_
  refine measurable_of_tendsto_metrizable (f := fun n x ↦ ∫⁻ y, hC.apprSeq n y ∂(μ x)) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun x ↦ HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (μ x))
  let f : F →ᵇ ℝ := ⟨⟨fun y ↦ (hC.apprSeq n y : ℝ),
    NNReal.continuous_coe.comp (hC.apprSeq n).continuous⟩, (hC.apprSeq n).map_bounded'⟩
  have h2 (x : E) : ∫⁻ y, hC.apprSeq n y ∂(μ x) = ENNReal.ofReal (∫ y, f y ∂(μ x)) :=
    lintegral_coe_eq_integral _ (f.integrable (μ x))
  simp only [h2]
  exact (h1 f).ennreal_ofReal

/-! ### Existence -/

section Existence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X B : ℝ≥0 → Ω → Vec d} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- The Euler schemes that start in `x` converge weakly to the law of `X_t`, where `X` is a weak
solution with `X_0 = x`. -/
theorem IsWeakSolution.tendsto_integral_eulerKernel_of_map_zero_eq_dirac [NeZero d]
    [IsProbabilityMeasure P] (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) {x : Vec d}
    (h0 : P.map (X 0) = Measure.dirac x) (t : ℝ≥0) (f : Vec d →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦
      ∫ y, f y ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) x)) atTop
        (𝓝 (∫ y, f y ∂(P.map (X t)))) := by
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  have hx : ∀ᵐ ω ∂P, X 0 ω = x := by
    refine ae_of_ae_map (hX 0).aemeasurable (p := fun y ↦ y = x) ?_
    rw [h0, ae_dirac_eq]
    exact rfl
  have h1 := h.tendsto_integral_eulerKernel hα hα1 hSig 0 t f (g := fun _ ↦ 1) measurable_const
    (C := 1) (by simp)
  rw [integral_map (hX t).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [one_mul, zero_add] at h1
  refine h1.congr fun N ↦ ?_
  have h2 : ∀ᵐ ω ∂P, ∫ y, f y
      ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) (X 0 ω)) =
        ∫ y, f y ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) x) := by
    filter_upwards [hx] with ω hω
    rw [hω]
  rw [integral_congr_ae h2]
  simp

end Existence

/-- **The transition semigroup.** Suppose that the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with
the drift `F(x) = -x/2 + H(x)` has a weak solution for every initial law. Then for every `t ≥ 0` the
transition probabilities of the Euler scheme with `N + 1` steps of the length `t/(N+1)` converge
weakly to a Markov kernel `Q_t` as `N → ∞`. -/
theorem exists_isLimitSemigroup [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν) :
    ∃ Q : ℝ≥0 → Kernel (Vec d) (Vec d), IsLimitSemigroup α Sig Q := by
  have key (t : ℝ≥0) (x : Vec d) : ∃ μ : Measure (Vec d), IsProbabilityMeasure μ ∧
      ∀ f : Vec d →ᵇ ℝ, Tendsto (fun N : ℕ ↦
        ∫ y, f y ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) x)) atTop
          (𝓝 (∫ y, f y ∂μ)) := by
    obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, h0⟩ := hex (Measure.dirac x) inferInstance
    exact ⟨P.map (X t), Measure.isProbabilityMeasure_map
      ((hX.measurable t).mono (ℱ.le t) le_rfl).aemeasurable, fun f ↦
        hX.tendsto_integral_eulerKernel_of_map_zero_eq_dirac hα hα1 hSig h0 t f⟩
  choose μ hμ h using key
  exact ⟨fun t ↦ ⟨μ t, measurable_of_forall_tendsto_integral (h t)⟩, fun t ↦ ⟨hμ t⟩, h⟩

/-! ### The Markov property -/

/-- If `|f| ≤ K`, then the integral of `f` with respect to a probability measure is at most `K` in
absolute value. -/
theorem abs_integral_le_of_abs_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → ℝ} {K : ℝ} (hK : ∀ y, |f y| ≤ K) : |∫ y, f y ∂μ| ≤ K := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (ae_of_all _ hK)

/-- The integral of a bounded measurable function `f` with respect to `μ κ` is `∫ κ f dμ`. -/
theorem integral_comp_measure_of_abs_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {κ : Kernel E F} [IsMarkovKernel κ] {μ : Measure E} [IsFiniteMeasure μ] {f : F → ℝ}
    (hf : Measurable f) {K : ℝ} (hK : ∀ y, |f y| ≤ K) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  have h1 : Integrable f (κ ∘ₘ μ) :=
    Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  rw [Measure.comp_eq_comp_const_apply] at h1 ⊢
  rw [Kernel.integral_comp h1, Kernel.const_apply]

/-- Let `g ≥ 0` be a bounded random variable and let `κ` be a Markov kernel. If
`𝔼[g f(Y)] = 𝔼[g (κ f)(Z)]` for all bounded continuous functions `f`, then this equation holds for
all bounded measurable functions `f`. -/
private theorem integral_mul_eq_of_forall_continuous {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [HasOuterApproxClosed E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {κ : Kernel E E} [IsMarkovKernel κ] {Y Z : Ω → E}
    (hY : Measurable Y) (hZ : Measurable Z) {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    {C : ℝ} (hgC : ∀ ω, g ω ≤ C)
    (h : ∀ f : E →ᵇ ℝ, ∫ ω, g ω * f (Y ω) ∂P = ∫ ω, g ω * ∫ y, f y ∂(κ (Z ω)) ∂P)
    {f : E → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ y, |f y| ≤ K) :
    ∫ ω, g ω * f (Y ω) ∂P = ∫ ω, g ω * ∫ y, f y ∂(κ (Z ω)) ∂P := by
  have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg0 ω)]; exact hgC ω)
  set ρ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (g ω) with hρ
  have hρf : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hgi.2
  have h1 (u : Ω → ℝ) : ∫ ω, u ω ∂ρ = ∫ ω, g ω * u ω ∂P := by
    rw [hρ, integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
  have h2 {u : E → ℝ} (hu : Measurable u) : ∫ y, u y ∂(ρ.map Y) = ∫ ω, g ω * u (Y ω) ∂P := by
    rw [integral_map hY.aemeasurable hu.aestronglyMeasurable, h1]
  have h3 {u : E → ℝ} (hu : Measurable u) {M : ℝ} (hM : ∀ y, |u y| ≤ M) :
      ∫ y, u y ∂(κ ∘ₘ ρ.map Z) = ∫ ω, g ω * ∫ y, u y ∂(κ (Z ω)) ∂P := by
    rw [integral_comp_measure_of_abs_le hu hM, integral_map hZ.aemeasurable
      hu.stronglyMeasurable.integral_kernel.aestronglyMeasurable, h1]
  have h4 : ρ.map Y = κ ∘ₘ ρ.map Z := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun u ↦ ?_
    rw [h2 u.continuous.measurable, h3 u.continuous.measurable u.norm_coe_le_norm, h u]
  rw [← h2 hf, ← h3 hf hK, h4]

section Markov

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X B : ℝ≥0 → Ω → Vec d}

/-- The Markov property for bounded continuous functions: both sides are limits of the same
expressions for the Euler scheme. -/
private theorem IsLimitSemigroup.integral_mul_eq_of_continuous [NeZero d] [IsProbabilityMeasure P]
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0) (f : Vec d →ᵇ ℝ)
    {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * f (X (s + t) ω) ∂P = ∫ ω, g ω * ∫ y, f y ∂(Q t (X s ω)) ∂P := by
  have hXs : Measurable (X s) := (h.measurable s).mono (ℱ.le s) le_rfl
  refine tendsto_nhds_unique (h.tendsto_integral_eulerKernel hα hα1 hSig s t f hg hgC) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ‖f‖) (fun N ↦ ?_)
    (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ (hQ.tendsto_euler t (X s ω) f).const_mul (g ω))
  · exact ((hg.mono (ℱ.le s) le_rfl).mul
      (f.continuous.stronglyMeasurable.integral_kernel.measurable.comp hXs)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hgC ω) (abs_integral_le_of_abs_le f.norm_coe_le_norm) (norm_nonneg _)
      ((abs_nonneg _).trans (hgC ω))

end Markov

/-- **The Markov property.** Let `X` be a weak solution of the limiting equation with respect to the
filtration `ℱ`, and let `Q` be the transition semigroup. If `f` is bounded and measurable and `g` is
bounded and `ℱ_s`-measurable, then `𝔼[g f(X_{s+t})] = 𝔼[g (Q_t f)(X_s)]`. -/
theorem IsLimitSemigroup.integral_mul_eq [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
    (hQ : IsLimitSemigroup α Sig Q)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X B : ℝ≥0 → Ω → Vec d}
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0)
    {f : Vec d → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ y, |f y| ≤ K)
    {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * f (X (s + t) ω) ∂P = ∫ ω, g ω * ∫ y, f y ∂(Q t (X s ω)) ∂P := by
  have := hQ.isMarkovKernel t
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  have hg' : Measurable g := hg.mono (ℱ.le s) le_rfl
  -- the equation for nonnegative `g`
  have key {G : Ω → ℝ} (hG : Measurable[ℱ s] G) (hG0 : ∀ ω, 0 ≤ G ω) {M : ℝ}
      (hGM : ∀ ω, G ω ≤ M) :
      ∫ ω, G ω * f (X (s + t) ω) ∂P = ∫ ω, G ω * ∫ y, f y ∂(Q t (X s ω)) ∂P :=
    integral_mul_eq_of_forall_continuous (hX (s + t)) (hX s) (hG.mono (ℱ.le s) le_rfl) hG0 hGM
      (fun u ↦ hQ.integral_mul_eq_of_continuous hα hα1 hSig h s t u hG (C := M)
        fun ω ↦ by rw [abs_of_nonneg (hG0 ω)]; exact hGM ω) hf hK
  -- the decomposition `g = (g + C) - C`
  have hsplit {u : Ω → ℝ} (hu : Measurable u) (huK : ∀ ω, |u ω| ≤ K) :
      ∫ ω, g ω * u ω ∂P = ∫ ω, (g ω + C) * u ω ∂P - ∫ ω, C * u ω ∂P := by
    have h1 : Integrable u P := Integrable.of_bound hu.aestronglyMeasurable K (ae_of_all _ huK)
    have h2 : Integrable (fun ω ↦ (g ω + C) * u ω) P :=
      h1.bdd_mul (c := C + C) (hg'.add_const C).aestronglyMeasurable (ae_of_all _ fun ω ↦
        (norm_add_le _ _).trans (add_le_add (hgC ω) (by
          rw [Real.norm_of_nonneg ((abs_nonneg _).trans (hgC ω))])))
    rw [← integral_sub h2 (h1.const_mul C)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [hsplit (u := fun ω ↦ f (X (s + t) ω)) (hf.comp (hX (s + t))) fun ω ↦ hK _,
    hsplit (u := fun ω ↦ ∫ y, f y ∂(Q t (X s ω)))
      (hf.stronglyMeasurable.integral_kernel.measurable.comp (hX s)) fun ω ↦
        abs_integral_le_of_abs_le hK]
  congr 1
  · exact key (hg.add_const C) (fun ω ↦ by linarith [(abs_le.1 (hgC ω)).1])
      (M := C + C) (fun ω ↦ by linarith [(abs_le.1 (hgC ω)).2])
  · obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact key measurable_const (fun _ ↦ (abs_nonneg _).trans (hgC ω₀)) (fun _ ↦ le_rfl)

/-- **The Markov property** in terms of conditional expectations: if `f` is bounded and measurable,
then `𝔼[f(X_{s+t}) | ℱ_s] = (Q_t f)(X_s)` almost surely. -/
theorem IsLimitSemigroup.condExp_eq [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
    (hQ : IsLimitSemigroup α Sig Q)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X B : ℝ≥0 → Ω → Vec d}
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0)
    {f : Vec d → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ y, |f y| ≤ K) :
    P[fun ω ↦ f (X (s + t) ω) | ℱ s] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(Q t (X s ω)) := by
  have := hQ.isMarkovKernel t
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  have h1 : Measurable fun x ↦ ∫ y, f y ∂(Q t x) := hf.stronglyMeasurable.integral_kernel.measurable
  have h2 : Integrable (fun ω ↦ ∫ y, f y ∂(Q t (X s ω))) P :=
    Integrable.of_bound (h1.comp (hX s)).aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ abs_integral_le_of_abs_le hK)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (Integrable.of_bound (hf.comp (hX (s + t))).aestronglyMeasurable K (ae_of_all _ fun ω ↦ hK _))
    (fun _ _ _ ↦ h2.integrableOn) (fun A hA _ ↦ ?_)
    (h1.comp (h.measurable s)).stronglyMeasurable.aestronglyMeasurable).symm
  have h3 := hQ.integral_mul_eq hα hα1 hSig h s t hf hK (g := A.indicator fun _ ↦ 1)
    (measurable_const.indicator hA) (C := 1) fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hω]
  have h4 : ∀ u : Ω → ℝ, ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * u ω ∂P = ∫ ω in A, u ω ∂P :=
    fun u ↦ by
      rw [← integral_indicator (ℱ.le s _ hA)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
  rw [h4, h4] at h3
  exact h3.symm

/-! ### The semigroup property -/

section Laws

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X B : ℝ≥0 → Ω → Vec d}

/-- Let `X` be a weak solution. If `X_s` has the law `ν`, then `X_{s+t}` has the law `ν Q_t`. -/
theorem IsLimitSemigroup.map_add_eq [NeZero d] [IsProbabilityMeasure P] (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosDef) (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0) :
    P.map (X (s + t)) = Q t ∘ₘ P.map (X s) := by
  have := hQ.isMarkovKernel t
  have hX (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf : StronglyMeasurable f := f.continuous.stronglyMeasurable
  rw [integral_comp_measure_of_abs_le hf.measurable f.norm_coe_le_norm,
    integral_map (hX _).aemeasurable hf.aestronglyMeasurable,
    integral_map (hX _).aemeasurable hf.integral_kernel.aestronglyMeasurable]
  simpa using hQ.integral_mul_eq hα hα1 hSig h s t hf.measurable f.norm_coe_le_norm
    (g := fun _ ↦ 1) measurable_const (C := 1) (by simp)

/-- If `X` is a weak solution with `X_0 = x`, then `X_t` has the law `Q_t(x)`. -/
theorem IsLimitSemigroup.map_eq_of_map_zero_eq_dirac [NeZero d] [IsProbabilityMeasure P]
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) (hQ : IsLimitSemigroup α Sig Q)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) {x : Vec d}
    (h0 : P.map (X 0) = Measure.dirac x) (t : ℝ≥0) : P.map (X t) = Q t x := by
  have h1 := hQ.map_add_eq hα hα1 hSig h 0 t
  rwa [zero_add, h0, Measure.dirac_bind (Q t).measurable] at h1

end Laws

/-- **The semigroup property** `Q_{s+t} = Q_s Q_t` of the transition semigroup. -/
theorem IsLimitSemigroup.add_eq_comp [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q) (s t : ℝ≥0) :
    Q (s + t) = Q t ∘ₖ Q s := by
  ext1 x
  obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, h0⟩ := hex (Measure.dirac x) inferInstance
  rw [Kernel.comp_apply, ← hQ.map_eq_of_map_zero_eq_dirac hα hα1 hSig hX h0 (s + t),
    ← hQ.map_eq_of_map_zero_eq_dirac hα hα1 hSig hX h0 s, hQ.map_add_eq hα hα1 hSig hX s t]

/-- The kernel `Q_0` is the identity. -/
theorem IsLimitSemigroup.zero_eq_id [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q) : Q 0 = Kernel.id := by
  ext1 x
  obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, h0⟩ := hex (Measure.dirac x) inferInstance
  rw [Kernel.id_apply, ← hQ.map_eq_of_map_zero_eq_dirac hα hα1 hSig hX h0 0, h0]

/-- The kernel `Q_n` is the `n`-th power of the kernel `Q_1`. -/
theorem IsLimitSemigroup.natCast_eq_pow [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q) (n : ℕ) :
    Q n = Q 1 ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, hQ.zero_eq_id hα hα1 hSig hex, pow_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, hQ.add_eq_comp hα hα1 hSig hex, ih, pow_succ']
    rfl

end RWSD
