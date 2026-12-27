module

public import RWSD.SDE.DriftEstimate
public import RWSD.SDE.Occupation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Weak solutions are limits of the Euler scheme

Let `(X, B)` be a weak solution of the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with the drift
`F(x) = -x/2 + ‖x‖^(α-1) x`, `0 < α < 1`, with respect to a filtration `ℱ`. We show that for all
`s, t ≥ 0`, every bounded continuous function `f` and every bounded `ℱ_s`-measurable random variable
`g`

`𝔼[g ∫ f dK_{t/(N+1)}^(N+1)(X_s)] → 𝔼[g f(X_{s+t})]` as `N → ∞`,

where `K_h` is the transition kernel of the Euler scheme with step `h`. The left-hand side depends
on the solution only through `g` and `X_s`. This is the reason for the uniqueness in law and for the
Markov property, although the drift is not Lipschitz continuous at the origin.

* `coupledEuler`: the Euler scheme that starts at the time `s` in `X_s` and uses the increments of
  the Brownian motion `B`;
* `integral_mul_coupledEuler`: its law is given by the powers of the transition kernel;
* `IsWeakSolution.tendstoInMeasure_coupledEuler`: it converges to `X_{s+t}` in probability;
* `IsWeakSolution.tendsto_integral_eulerKernel`: the main result. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### The noise of one step -/

section
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem sqrt_smul_one {r : ℝ} (hr : 0 ≤ r) :
    CFC.sqrt (r • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.sqrt r • 1 := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [smul_mul_smul_comm, Real.mul_self_sqrt hr, one_mul]
  · exact smul_nonneg (Real.sqrt_nonneg r) zero_le_one

end

/-- If `Z` has the law `N(0, r I)`, then `Sig^(1/2) Z` has the law of `√r W`, where `W` has the law
`N(0, Sig)`. -/
theorem map_mulVec_sqrtMatrix_smul_one (Sig : Matrix (Fin d) (Fin d) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (multivariateGaussian (0 : Vec d) (r • (1 : Matrix (Fin d) (Fin d) ℝ))).map
      (mulVec (sqrtMatrix Sig)) = (multivariateGaussian 0 Sig).map fun w ↦ Real.sqrt r • w := by
  rw [multivariateGaussian, multivariateGaussian, sqrt_smul_one hr,
    Measure.map_map (measurable_mulVec _) (by fun_prop), Measure.map_map (by fun_prop)
    (by fun_prop)]
  congr 1
  ext1 x
  simp only [Function.comp_apply, zero_add, map_smul, map_one, FunLike.coe_smul,
    Pi.smul_apply, one_apply_eq_self]
  rw [mulVec_smul]
  rfl

/-- The transition kernel of the Euler scheme is a Markov kernel. -/
theorem euler_aux_isMarkovKernel {b : Vec d → Vec d} (hb : Measurable b)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) : IsMarkovKernel (eulerKernel b Sig h) := by
  refine ⟨fun x ↦ ?_⟩
  rw [euler_aux_apply hb]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem isMarkovKernel_pow {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] (n : ℕ) : IsMarkovKernel (K ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel E E))
  | succ n ih =>
    rw [pow_succ']
    exact inferInstanceAs (IsMarkovKernel (K ∘ₖ (K ^ n)))

/-! ### The Euler scheme driven by the Brownian motion -/

section Coupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {X B : ℝ≥0 → Ω → Vec d} {b : Vec d → Vec d} {Sig : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}

/-- One step of the Euler scheme that uses an increment of the Brownian motion: if `Y` and `ρ` are
`ℱ_τ`-measurable, then `𝔼[ρ ψ(Y + (τ' - τ) b(Y) + Sig^(1/2) (B_τ' - B_τ))] = 𝔼[ρ ∫ ψ dK(Y)]`, where
`K` is the transition kernel of the Euler scheme with step `τ' - τ`. -/
private theorem lintegral_mul_step [IsFiniteMeasure P] (hB : IsBrownianMotion P ℱ B)
    (hb : Measurable b) {τ τ' : ℝ≥0} (hτ : τ ≤ τ') {Y : Ω → Vec d} (hY : Measurable[ℱ τ] Y)
    {ρ : Ω → ℝ≥0∞} (hρ : Measurable[ℱ τ] ρ) {ψ : Vec d → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ω, ρ ω * ψ (Y ω + ((τ' : ℝ) - τ) • b (Y ω) + mulVec (sqrtMatrix Sig) (B τ' ω - B τ ω)) ∂P =
      ∫⁻ ω, ρ ω * ∫⁻ y, ψ y ∂(eulerKernel b Sig ((τ' : ℝ) - τ) (Y ω)) ∂P := by
  have hr : 0 ≤ (τ' : ℝ) - τ := sub_nonneg.2 (by exact_mod_cast hτ)
  set r : ℝ := (τ' : ℝ) - τ
  have hZ : Measurable fun ω ↦ B τ' ω - B τ ω :=
    ((hB.measurable τ').mono (ℱ.le τ') le_rfl).sub ((hB.measurable τ).mono (ℱ.le τ) le_rfl)
  have hU : Measurable[ℱ τ] fun ω ↦ (ρ ω, Y ω) := hρ.prodMk hY
  have hU' : Measurable fun ω ↦ (ρ ω, Y ω) := hU.mono (ℱ.le τ) le_rfl
  have hind : IndepFun (fun ω ↦ (ρ ω, Y ω)) (fun ω ↦ B τ' ω - B τ ω) P :=
    IndepFun.symm (indep_of_indep_of_le_right (hB.indep_sub τ τ' hτ) hU.comap_le)
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hU'.aemeasurable hZ.aemeasurable).1 hind
  have hm := measurable_mulVec (sqrtMatrix Sig)
  have hG : Measurable fun p : (ℝ≥0∞ × Vec d) × Vec d ↦
      p.1.1 * ψ (p.1.2 + r • b p.1.2 + mulVec (sqrtMatrix Sig) p.2) := by fun_prop
  have h1 (y : Vec d) : ∫⁻ z, ψ (y + r • b y + mulVec (sqrtMatrix Sig) z)
      ∂(P.map fun ω ↦ B τ' ω - B τ ω) = ∫⁻ z, ψ z ∂(eulerKernel b Sig r y) := by
    have hψ' : Measurable fun v : Vec d ↦ ψ (y + r • b y + v) := by fun_prop
    rw [hB.map_sub τ τ' hτ, euler_aux_lintegral hb Sig r y hψ, ← lintegral_map hψ' hm,
      map_mulVec_sqrtMatrix_smul_one Sig hr, lintegral_map hψ' (by fun_prop)]
  calc ∫⁻ ω, ρ ω * ψ (Y ω + r • b (Y ω) + mulVec (sqrtMatrix Sig) (B τ' ω - B τ ω)) ∂P
      = ∫⁻ p, p.1.1 * ψ (p.1.2 + r • b p.1.2 + mulVec (sqrtMatrix Sig) p.2)
          ∂(P.map fun ω ↦ ((ρ ω, Y ω), B τ' ω - B τ ω)) := (lintegral_map hG (hU'.prodMk hZ)).symm
    _ = ∫⁻ u, ∫⁻ z, u.1 * ψ (u.2 + r • b u.2 + mulVec (sqrtMatrix Sig) z)
          ∂(P.map fun ω ↦ B τ' ω - B τ ω) ∂(P.map fun ω ↦ (ρ ω, Y ω)) := by
        rw [hlaw, lintegral_prod _ hG.aemeasurable]
    _ = ∫⁻ u, u.1 * ∫⁻ z, ψ z ∂(eulerKernel b Sig r u.2) ∂(P.map fun ω ↦ (ρ ω, Y ω)) := by
        refine lintegral_congr fun u ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop), h1]
    _ = _ := by
        have h2 : Measurable fun y ↦ ∫⁻ z, ψ z ∂(eulerKernel b Sig r y) := hψ.lintegral_kernel
        rw [lintegral_map (by fun_prop) hU']

/-- The Euler scheme with step `h` for the equation `dX_t = b(X_t) dt + σ dB_t` that starts at the
time `s` in the point `X_s` and uses the increments of the Brownian motion `B`. -/
noncomputable def coupledEuler (b : Vec d → Vec d) (σ : Matrix (Fin d) (Fin d) ℝ)
    (X B : ℝ≥0 → Ω → Vec d) (s h : ℝ≥0) : ℕ → Ω → Vec d
  | 0 => X s
  | i + 1 => fun ω ↦ coupledEuler b σ X B s h i ω + (h : ℝ) • b (coupledEuler b σ X B s h i ω) +
      mulVec σ (B (s + (i + 1 : ℕ) * h) ω - B (s + i * h) ω)

/-- The coupled Euler scheme is adapted: `Y_i` is `ℱ_{s+ih}`-measurable. -/
theorem measurable_coupledEuler (hB : IsBrownianMotion P ℱ B) (hX : ∀ t, Measurable[ℱ t] (X t))
    (hb : Measurable b) (σ : Matrix (Fin d) (Fin d) ℝ) (s h : ℝ≥0) (i : ℕ) :
    Measurable[ℱ (s + i * h)] (coupledEuler b σ X B s h i) := by
  induction i with
  | zero =>
    have h0 : s + ((0 : ℕ) : ℝ≥0) * h = s := by simp
    rw [h0]
    exact hX s
  | succ i ih =>
    have hle : s + (i : ℝ≥0) * h ≤ s + ((i + 1 : ℕ) : ℝ≥0) * h := by
      gcongr
      exact i.le_succ
    have h1 := ih.mono (ℱ.mono hle) le_rfl
    have h2 := (hB.measurable (s + (i : ℝ≥0) * h)).mono (ℱ.mono hle) le_rfl
    exact (h1.add ((hb.comp h1).const_smul (h : ℝ))).add
      ((measurable_mulVec σ).comp ((hB.measurable _).sub h2))

/-- The law of the coupled Euler scheme: for `ℱ_s`-measurable `ρ ≥ 0` and measurable `ψ ≥ 0` we have
`𝔼[ρ ψ(Y_n)] = 𝔼[ρ ∫ ψ dK_h^n(X_s)]`. -/
theorem lintegral_mul_coupledEuler [IsFiniteMeasure P] (hB : IsBrownianMotion P ℱ B)
    (hX : ∀ t, Measurable[ℱ t] (X t)) (hb : Measurable b) (s h : ℝ≥0) {ρ : Ω → ℝ≥0∞}
    (hρ : Measurable[ℱ s] ρ) (n : ℕ) {ψ : Vec d → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ω, ρ ω * ψ (coupledEuler b (sqrtMatrix Sig) X B s h n ω) ∂P =
      ∫⁻ ω, ρ ω * ∫⁻ y, ψ y ∂((eulerKernel b Sig h ^ n) (X s ω)) ∂P := by
  induction n generalizing ψ with
  | zero => simp only [euler_aux_lintegral_pow_zero _ _ hψ, coupledEuler]
  | succ n ih =>
    have hle : s + (n : ℝ≥0) * h ≤ s + ((n + 1 : ℕ) : ℝ≥0) * h := by
      gcongr
      exact n.le_succ
    have hsub : ((s + (n + 1 : ℕ) * h : ℝ≥0) : ℝ) - ((s + n * h : ℝ≥0) : ℝ) = h := by
      push_cast
      ring
    have h1 := lintegral_mul_step (Sig := Sig) hB hb hle
      (measurable_coupledEuler hB hX hb (sqrtMatrix Sig) s h n)
      (hρ.mono (ℱ.mono le_self_add) le_rfl) hψ
    rw [hsub] at h1
    simp only [euler_aux_lintegral_pow_succ _ _ _ hψ]
    rw [← ih hψ.lintegral_kernel]
    exact h1

private theorem integrable_of_abs_le [IsFiniteMeasure P] {u : Ω → ℝ} (hu : Measurable u) {M : ℝ}
    (huM : ∀ ω, |u ω| ≤ M) : Integrable u P :=
  Integrable.of_bound hu.aestronglyMeasurable M (Eventually.of_forall huM)

/-- The integral of `g u` in terms of integrals of products of the nonnegative functions `g + C` and
`u + M`, where `|g| ≤ C` and `|u| ≤ M`. -/
private theorem integral_mul_eq_shift [IsFiniteMeasure P] {g u : Ω → ℝ} (hg : Measurable g)
    (hu : Measurable u) {C M : ℝ} (hgC : ∀ ω, |g ω| ≤ C) (huM : ∀ ω, |u ω| ≤ M) :
    ∫ ω, g ω * u ω ∂P =
      ∫ ω, (g ω + C) * (u ω + M) ∂P - C * ∫ ω, 1 * (u ω + M) ∂P - M * ∫ ω, g ω ∂P := by
  have h1 : Integrable (fun ω ↦ g ω) P := integrable_of_abs_le hg hgC
  have h2 : Integrable (fun ω ↦ 1 * (u ω + M)) P :=
    ((integrable_of_abs_le hu huM).add (integrable_const M)).const_mul 1
  have h3 : Integrable (fun ω ↦ (g ω + C) * (u ω + M)) P := by
    refine integrable_of_abs_le (M := (C + C) * (M + M)) (by fun_prop) fun ω ↦ ?_
    have h4 := abs_le.1 (hgC ω)
    have h5 := abs_le.1 (huM ω)
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 : Integrable (fun ω ↦ (g ω + C) * (u ω + M) - C * (1 * (u ω + M))) P :=
    h3.sub (h2.const_mul C)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h3 (h2.const_mul C),
    ← integral_sub h4 (h1.const_mul M)]
  congr 1
  ext ω
  ring

/-- The law of the coupled Euler scheme: if `f` is bounded and continuous and `g` is bounded and
`ℱ_s`-measurable, then `𝔼[g f(Y_n)] = 𝔼[g ∫ f dK_h^n(X_s)]`. -/
theorem integral_mul_coupledEuler [IsProbabilityMeasure P] (hB : IsBrownianMotion P ℱ B)
    (hX : ∀ t, Measurable[ℱ t] (X t)) (hb : Measurable b) (s h : ℝ≥0) (f : Vec d →ᵇ ℝ)
    {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) (n : ℕ) :
    ∫ ω, g ω * f (coupledEuler b (sqrtMatrix Sig) X B s h n ω) ∂P =
      ∫ ω, g ω * ∫ y, f y ∂((eulerKernel b Sig h ^ n) (X s ω)) ∂P := by
  have := euler_aux_isMarkovKernel hb Sig h
  have hK := isMarkovKernel_pow (eulerKernel b Sig h) n
  have hf : Measurable f := f.continuous.measurable
  have hfM (y : Vec d) : 0 ≤ f y + ‖f‖ := by linarith [f.neg_norm_le_apply y]
  have hXs : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hY : Measurable (coupledEuler b (sqrtMatrix Sig) X B s h n) :=
    (measurable_coupledEuler hB hX hb (sqrtMatrix Sig) s h n).mono (ℱ.le _) le_rfl
  have hKf : Measurable fun x ↦ ∫ y, f y ∂((eulerKernel b Sig h ^ n) x) :=
    hf.stronglyMeasurable.integral_kernel.measurable
  have hKM (x : Vec d) : |∫ y, f y ∂((eulerKernel b Sig h ^ n) x)| ≤ ‖f‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := (eulerKernel b Sig h ^ n) x)
      (Eventually.of_forall f.norm_coe_le_norm)
  have hKs (x : Vec d) : ∫⁻ y, ENNReal.ofReal (f y + ‖f‖) ∂((eulerKernel b Sig h ^ n) x) =
      ENNReal.ofReal ((∫ y, f y ∂((eulerKernel b Sig h ^ n) x)) + ‖f‖) := by
    have h1 : Integrable (fun y ↦ f y + ‖f‖) ((eulerKernel b Sig h ^ n) x) :=
      (f.integrable _).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall hfM),
      integral_add (f.integrable _) (integrable_const _)]
    simp
  have key {G : Ω → ℝ} (hG : Measurable[ℱ s] G) (hG0 : ∀ ω, 0 ≤ G ω) :
      ∫ ω, G ω * (f (coupledEuler b (sqrtMatrix Sig) X B s h n ω) + ‖f‖) ∂P =
        ∫ ω, G ω * ((∫ y, f y ∂((eulerKernel b Sig h ^ n) (X s ω))) + ‖f‖) ∂P := by
    have hG' : Measurable G := hG.mono (ℱ.le s) le_rfl
    have hKM' (x : Vec d) : 0 ≤ (∫ y, f y ∂((eulerKernel b Sig h ^ n) x)) + ‖f‖ := by
      linarith [(abs_le.1 (hKM x)).1]
    have h1 := lintegral_mul_coupledEuler (Sig := Sig) hB hX hb s h hG.ennreal_ofReal n
      (hf.add_const ‖f‖).ennreal_ofReal
    simp only [hKs, ← ENNReal.ofReal_mul (hG0 _)] at h1
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ mul_nonneg (hG0 ω) (hfM _))
      (hG'.mul ((hf.comp hY).add_const _)).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ mul_nonneg (hG0 ω) (hKM' _))
      (hG'.mul ((hKf.comp hXs).add_const _)).aestronglyMeasurable, h1]
  have hg' : Measurable g := hg.mono (ℱ.le s) le_rfl
  have h1 := integral_mul_eq_shift (P := P) hg'
    (u := fun ω ↦ f (coupledEuler b (sqrtMatrix Sig) X B s h n ω)) (hf.comp hY) hgC
    (fun ω ↦ f.norm_coe_le_norm _)
  have h2 := integral_mul_eq_shift (P := P) hg'
    (u := fun ω ↦ ∫ y, f y ∂((eulerKernel b Sig h ^ n) (X s ω))) (hKf.comp hXs) hgC
    (fun ω ↦ hKM _)
  rw [h1, h2, key (G := fun ω ↦ g ω + C) (hg.add_const C)
    (fun ω ↦ by linarith [(abs_le.1 (hgC ω)).1]),
    key (G := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)]

/-! ### Convergence in probability -/

/-- Let `x` be a continuous path and `c > 0`. If `N` is sufficiently large, then the oscillation of
`x` on each of the `N + 1` intervals of length `t/(N+1)` in `[s, s + t]` is at most `c`. -/
private theorem eventually_oscillation_le {x : ℝ≥0 → Vec d} (hx : Continuous x) (s t : ℝ≥0)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N + 1, ∀ r : ℝ≥0, s + i * (t / ((N : ℝ≥0) + 1)) ≤ r →
      r ≤ s + (i + 1 : ℕ) * (t / ((N : ℝ≥0) + 1)) →
      ‖x r - x (s + i * (t / ((N : ℝ≥0) + 1)))‖ ≤ c := by
  have h1 := (isCompact_Icc (a := s) (b := s + t)).uniformContinuousOn_of_continuous hx.continuousOn
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 c hc
  have h3 : Tendsto (fun N : ℕ ↦ (t : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h3.eventually (gt_mem_nhds hη)] with N hN i hi r hr1 hr2
  set h : ℝ≥0 := t / ((N : ℝ≥0) + 1) with hh
  have h4 : s + ((i + 1 : ℕ) : ℝ≥0) * h ≤ s + t := by
    have h5 : ((i + 1 : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) + 1 := by exact_mod_cast hi
    calc s + ((i + 1 : ℕ) : ℝ≥0) * h ≤ s + ((N : ℝ≥0) + 1) * h := by gcongr
      _ = s + t := by rw [hh, mul_div_cancel₀ _ (by positivity)]
  have h6 : dist r (s + i * h) < η := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hr1))]
    have h7 : (r : ℝ) ≤ ((s + ((i + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) := by exact_mod_cast hr2
    have h8 : (h : ℝ) < η := by
      rw [hh]
      push_cast
      exact hN
    push_cast at h7 ⊢
    linarith
  rw [← dist_eq_norm]
  exact (h2 r ⟨le_self_add.trans hr1, hr2.trans h4⟩ _ ⟨le_self_add, hr1.trans (hr2.trans h4)⟩ h6).le

/-- Consider the Euler scheme `y_i` with the step `h = t/(N+1)` along a fixed path `w`, and let `δ`
be sufficiently small in terms of `M`, `t` and `ε`. If `N` is sufficiently large and
`h ∑ κ_δ(y_i) ≤ M`, then the distance of `y_{N+1}` and the solution at the time `s + t` is less than
`ε`. -/
private theorem eventually_norm_sub_lt (hα : 0 < α) (hα1 : α < 1) {x w : ℝ≥0 → Vec d}
    (hx : Continuous x) {σ : Matrix (Fin d) (Fin d) ℝ}
    (heq : ∀ t : ℝ≥0, x t =
      x 0 + (∫ r in (0 : ℝ)..t, limitDrift α (x r.toNNReal)) + mulVec σ (w t))
    (s t : ℝ≥0) {y : ℕ → ℕ → Vec d} (hy0 : ∀ N, y N 0 = x s)
    (hy : ∀ N i : ℕ, y N (i + 1) = y N i +
      ((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) • limitDrift α (y N i) +
      mulVec σ (w (s + (i + 1 : ℕ) * (t / ((N : ℝ≥0) + 1))) - w (s + i * (t / ((N : ℝ≥0) + 1)))))
    {δ ε M : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hδε : 4 * t * δ ^ α * Real.exp (t / 2 + 4 * M) < ε / 2) :
    ∀ᶠ N : ℕ in atTop, ((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) *
      ∑ i ∈ Finset.range (N + 1), regWeight α δ (y N i) ≤ M → ‖y N (N + 1) - x (s + t)‖ < ε := by
  set L : ℝ := t / 2 + 4 * M with hL
  have hL0 : 0 < L := by positivity
  set c : ℝ := ε / (2 * (L * Real.exp L)) with hc
  have hc0 : 0 < c := by positivity
  have hcL : c * L * Real.exp L = ε / 2 := by
    rw [hc]
    field_simp
  filter_upwards [eventually_oscillation_le hx s t hc0] with N hN hS
  set h : ℝ≥0 := t / ((N : ℝ≥0) + 1) with hh
  have ht : ((N + 1 : ℕ) : ℝ≥0) * h = t := by
    rw [hh]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  have ht' : ((N + 1 : ℕ) : ℝ) * (h : ℝ) = t := by exact_mod_cast ht
  have h1 := norm_sub_euler_le hα hα1 hδ hx heq (hy0 N) (hy N) (n := N + 1) hc0.le hN
  have h2 : (h : ℝ) * ∑ i ∈ Finset.range (N + 1), (1 / 2 + 4 * regWeight α δ (y N i)) ≤ L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hL]
    linarith
  have hδα : 0 ≤ δ ^ α := Real.rpow_nonneg hδ.le α
  rw [ht, ht', norm_sub_rev] at h1
  calc ‖y N (N + 1) - x (s + t)‖ ≤ _ := h1
    _ ≤ (c * L + 4 * t * δ ^ α) * Real.exp L := by gcongr
    _ < ε := by
        rw [add_mul, hcL]
        linarith

/-- If almost surely `ω ∈ A_n` holds only for finitely many `n`, then `P(A_n) → 0`. -/
private theorem tendsto_measure_zero_of_ae [IsFiniteMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) :
    Tendsto (fun n ↦ P (A n)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) MeasurableSet.empty hA (by
      filter_upwards [h] with ω hω
      filter_upwards [hω] with n hn
      simp [hn])
  simpa using h1

/-- The occupation estimate for the coupled Euler scheme: the probability that `‖X_s‖ ≤ k` and
`h ∑_{i<n} κ_δ(Y_i) > M` is at most `C (1 + k²) / M` if `h` is sufficiently small and `n h ≤ t`,
where `C` does not depend on `δ`. -/
private theorem exists_measure_occupation_le [NeZero d] [IsProbabilityMeasure P] (hα : 0 < α)
    (hα1 : α < 1) (hSig : Sig.PosDef) (hB : IsBrownianMotion P ℱ B)
    (hX : ∀ t, Measurable[ℱ t] (X t)) (s t : ℝ≥0) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ≥0, (h : ℝ) ≤ h₀ →
      ∀ n : ℕ, (n : ℝ) * h ≤ t → ∀ k M : ℝ, 0 < M →
        P {ω | ‖X s ω‖ ≤ k ∧ M < h * ∑ i ∈ Finset.range n,
          regWeight α δ (coupledEuler (limitDrift α) (sqrtMatrix Sig) X B s h i ω)} ≤
        ENNReal.ofReal (C * (1 + k ^ 2)) / ENNReal.ofReal M := by
  obtain ⟨C, hC, hocc⟩ := exists_occupation_le hα hα1 hSig t.2
  refine ⟨C, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨h₀, hh₀, hocc⟩ := hocc δ hδ hδ1
  refine ⟨h₀, hh₀, fun h hh n hn k M hM ↦ ?_⟩
  have hF := euler_aux_measurable_limitDrift (d := d) hα
  have hκ : Measurable fun y : Vec d ↦ ENNReal.ofReal (regWeight α δ y) :=
    (continuous_regWeight hδ).measurable.ennreal_ofReal
  set Y : ℕ → Ω → Vec d := coupledEuler (limitDrift α) (sqrtMatrix Sig) X B s h
  have hY (i : ℕ) : Measurable (Y i) :=
    (measurable_coupledEuler hB hX hF (sqrtMatrix Sig) s h i).mono (ℱ.le _) le_rfl
  set S : Set (Vec d) := {x | ‖x‖ ≤ k}
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  set ρ : Ω → ℝ≥0∞ := fun ω ↦ S.indicator (fun _ ↦ 1) (X s ω)
  have hρ : Measurable[ℱ s] ρ := (measurable_const.indicator hS).comp (hX s)
  have hρ' : Measurable ρ := hρ.mono (ℱ.le s) le_rfl
  have hκY (i : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (regWeight α δ (Y i ω)) := hκ.comp (hY i)
  have h1 : ∫⁻ ω, ρ ω * (ENNReal.ofReal h *
      ∑ i ∈ Finset.range n, ENNReal.ofReal (regWeight α δ (Y i ω))) ∂P ≤
      ENNReal.ofReal (C * (1 + k ^ 2)) := by
    have hKκ (i : ℕ) : Measurable fun ω ↦ ∫⁻ y, ENNReal.ofReal (regWeight α δ y)
        ∂((eulerKernel (limitDrift α) Sig h ^ i) (X s ω)) :=
      hκ.lintegral_kernel.comp ((hX s).mono (ℱ.le s) le_rfl)
    have h2 (u : ℕ → Ω → ℝ≥0∞) (hu : ∀ i, Measurable (u i)) :
        ∫⁻ ω, ρ ω * (ENNReal.ofReal h * ∑ i ∈ Finset.range n, u i ω) ∂P =
          ENNReal.ofReal h * ∑ i ∈ Finset.range n, ∫⁻ ω, ρ ω * u i ω ∂P := by
      have h3 : ∫⁻ ω, ∑ i ∈ Finset.range n, ρ ω * u i ω ∂P =
          ∑ i ∈ Finset.range n, ∫⁻ ω, ρ ω * u i ω ∂P :=
        lintegral_finsetSum _ fun i _ ↦ hρ'.mul (hu i)
      rw [← h3, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
    rw [h2 _ hκY, Finset.sum_congr rfl fun i _ ↦
      lintegral_mul_coupledEuler (Sig := Sig) hB hX hF s h hρ i hκ, ← h2 _ hKκ]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (C * (1 + k ^ 2)) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : X s ω ∈ S
          · have h3 : ‖X s ω‖ ^ 2 ≤ k ^ 2 := by
              have : ‖X s ω‖ ≤ k := hω
              gcongr
            simp only [ρ, Set.indicator_of_mem hω, one_mul]
            exact (hocc h h.2 hh n hn (X s ω)).trans (ENNReal.ofReal_le_ofReal (by gcongr))
          · simp only [ρ, Set.indicator_of_notMem hω, zero_mul]
            exact zero_le
      _ = ENNReal.ofReal (C * (1 + k ^ 2)) := by simp
  have h4 := meas_ge_le_lintegral_div (μ := P) (f := fun ω ↦ ρ ω * (ENNReal.ofReal h *
      ∑ i ∈ Finset.range n, ENNReal.ofReal (regWeight α δ (Y i ω)))) (by fun_prop)
    (ε := ENNReal.ofReal M) (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω ↦ ?_).trans (h4.trans (by gcongr))
  have h5 : X s ω ∈ S := hω.1
  change ENNReal.ofReal M ≤ ρ ω * (ENNReal.ofReal h *
    ∑ i ∈ Finset.range n, ENNReal.ofReal (regWeight α δ (Y i ω)))
  simp only [ρ, Set.indicator_of_mem h5, one_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ regWeight_nonneg _ _ _,
    ← ENNReal.ofReal_mul h.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hω.2.le

/-- **Convergence of the Euler scheme.** Let `(X, B)` be a weak solution of
`dX_t = F(X_t) dt + Sig^(1/2) dB_t` with `F(x) = -x/2 + H(x)`. The Euler schemes with the steps
`t/(N+1)` that start at the time `s` in `X_s` and use the increments of `B` converge to `X_{s+t}` in
probability. -/
theorem IsWeakSolution.tendstoInMeasure_coupledEuler [NeZero d] [IsProbabilityMeasure P]
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0) :
    TendstoInMeasure P (fun N : ℕ ↦ coupledEuler (limitDrift α) (sqrtMatrix Sig) X B s
      (t / ((N : ℝ≥0) + 1)) (N + 1)) atTop (X (s + t)) := by
  have hF := euler_aux_measurable_limitDrift (d := d) hα
  have hXm (r : ℝ≥0) : Measurable (X r) := (h.measurable r).mono (ℱ.le r) le_rfl
  set Y : ℕ → ℕ → Ω → Vec d := fun N ↦
    coupledEuler (limitDrift α) (sqrtMatrix Sig) X B s (t / ((N : ℝ≥0) + 1))
  have hY (N i : ℕ) : Measurable (Y N i) :=
    (measurable_coupledEuler h.brownian h.measurable hF (sqrtMatrix Sig) s _ i).mono (ℱ.le _) le_rfl
  obtain ⟨C, hocc⟩ := exists_measure_occupation_le hα hα1 hSig h.brownian h.measurable s t
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by simp)
  -- a large ball
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P {ω | (k : ℝ) < ‖X s ω‖} ≤ η / 3 := by
    have h1 := tendsto_measure_zero_of_ae (P := P) (A := fun k : ℕ ↦ {ω | (k : ℝ) < ‖X s ω‖})
      (fun k ↦ measurableSet_lt measurable_const (hXm s).norm) (Eventually.of_forall fun ω ↦ by
        obtain ⟨m, hm⟩ := exists_nat_ge ‖X s ω‖
        filter_upwards [eventually_ge_atTop m] with n hn
        have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
        exact not_lt.2 (hm.trans h2))
    obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 h1 (η / 3) hη3
    exact ⟨k, hk k le_rfl⟩
  -- a large bound for the occupation
  obtain ⟨M, hM, hMη⟩ : ∃ M : ℝ, 0 < M ∧
      ENNReal.ofReal (C * (1 + (k : ℝ) ^ 2)) / ENNReal.ofReal M ≤ η / 3 := by
    have h1 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C * (1 + (k : ℝ) ^ 2)) / (m : ℝ≥0∞)) atTop
        (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_div (a := ENNReal.ofReal (C * (1 + (k : ℝ) ^ 2)))
        ENNReal.tendsto_nat_nhds_top (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.div_top] at h2
    obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.1 h1 (η / 3) hη3
    refine ⟨(m + 1 : ℕ), by positivity, ?_⟩
    rw [ENNReal.ofReal_natCast]
    exact hm (m + 1) m.le_succ
  -- a small regularisation parameter
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      4 * t * δ ^ α * Real.exp (t / 2 + 4 * M) < ε / 2 := by
    set q : ℝ := ε / (4 * (4 * (t + 1) * Real.exp (t / 2 + 4 * M))) with hq
    have hq0 : 0 < q := by positivity
    refine ⟨min 1 (q ^ α⁻¹), lt_min one_pos (Real.rpow_pos_of_pos hq0 _), min_le_left _ _, ?_⟩
    have h1 : (min 1 (q ^ α⁻¹)) ^ α ≤ q := by
      calc (min 1 (q ^ α⁻¹)) ^ α ≤ (q ^ α⁻¹) ^ α := by
            gcongr
            exact min_le_right _ _
        _ = q := Real.rpow_inv_rpow hq0.le hα.ne'
    calc 4 * t * (min 1 (q ^ α⁻¹)) ^ α * Real.exp (t / 2 + 4 * M)
        ≤ 4 * (t + 1) * q * Real.exp (t / 2 + 4 * M) := by
          gcongr
          linarith
      _ = ε / 4 := by
          rw [hq]
          field_simp
      _ < ε / 2 := by linarith
  obtain ⟨h₀, hh₀, hocc⟩ := hocc δ hδ hδ1
  -- the event on which the pathwise comparison applies
  have hG : Tendsto (fun N : ℕ ↦ P {ω | ε ≤ ‖Y N (N + 1) ω - X (s + t) ω‖ ∧
      ((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) * ∑ i ∈ Finset.range (N + 1), regWeight α δ (Y N i ω) ≤ M})
      atTop (𝓝 0) := by
    refine tendsto_measure_zero_of_ae (fun N ↦ ?_) ?_
    · have hκ (i : ℕ) : Measurable fun ω ↦ regWeight α δ (Y N i ω) :=
        (continuous_regWeight hδ).measurable.comp (hY N i)
      exact (measurableSet_le measurable_const ((hY N (N + 1)).sub (hXm (s + t))).norm).inter
        (measurableSet_le ((Finset.measurable_fun_sum _ fun i _ ↦ hκ i).const_mul _)
          measurable_const)
    · filter_upwards [h.ae_continuous, h.ae_eq] with ω hc heq
      filter_upwards [eventually_norm_sub_lt hα hα1 hc heq s t (y := fun N i ↦ Y N i ω)
        (fun N ↦ rfl) (fun N i ↦ rfl) hδ hε hM hδε] with N hN hω
      exact not_le.2 (hN hω.2) hω.1
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.1 hG (η / 3) hη3
  have h3 : Tendsto (fun N : ℕ ↦ (t : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hh₀))
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h4 := hocc (t / ((N : ℝ≥0) + 1)) (by
    push_cast
    exact (hN₂ N ((le_max_right _ _).trans hN)).le) (N + 1) (by
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]) k M hM
  calc P {ω | ε ≤ ‖Y N (N + 1) ω - X (s + t) ω‖}
      ≤ P ({ω | (k : ℝ) < ‖X s ω‖} ∪ {ω | ‖X s ω‖ ≤ k ∧
          M < ((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) *
            ∑ i ∈ Finset.range (N + 1), regWeight α δ (Y N i ω)} ∪
          {ω | ε ≤ ‖Y N (N + 1) ω - X (s + t) ω‖ ∧ ((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) *
            ∑ i ∈ Finset.range (N + 1), regWeight α δ (Y N i ω) ≤ M}) := by
        refine measure_mono fun ω hω ↦ ?_
        rcases lt_or_ge (k : ℝ) ‖X s ω‖ with h5 | h5
        · exact Or.inl (Or.inl h5)
        · rcases lt_or_ge M (((t / ((N : ℝ≥0) + 1) : ℝ≥0) : ℝ) *
            ∑ i ∈ Finset.range (N + 1), regWeight α δ (Y N i ω)) with h6 | h6
          · exact Or.inl (Or.inr ⟨h5, h6⟩)
          · exact Or.inr ⟨hω, h6⟩
    _ ≤ η / 3 + η / 3 + η / 3 := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add hk (h4.trans hMη))) (hN₁ N ((le_max_left _ _).trans hN)))
    _ = η := ENNReal.add_thirds η

end Coupling

/-! ### The main result -/

/-- **Weak solutions are limits of the Euler scheme.** Let `(X, B)` be a weak solution of
`dX_t = F(X_t) dt + Sig^(1/2) dB_t` with `F(x) = -x/2 + H(x)`, and let `K_h` be the transition
kernel of the Euler scheme with step `h`. If `f` is bounded and continuous and `g` is bounded and
`ℱ_s`-measurable, then `𝔼[g ∫ f dK_{t/(N+1)}^(N+1)(X_s)] → 𝔼[g f(X_{s+t})]` as `N → ∞`. -/
theorem IsWeakSolution.tendsto_integral_eulerKernel [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {X B : ℝ≥0 → Ω → Vec d}
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B) (s t : ℝ≥0)
    (f : Vec d →ᵇ ℝ) {g : Ω → ℝ} (hg : Measurable[ℱ s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    Tendsto (fun N : ℕ ↦ ∫ ω, g ω *
        ∫ y, f y ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) (X s ω)) ∂P)
      atTop (𝓝 (∫ ω, g ω * f (X (s + t) ω) ∂P)) := by
  have hF := euler_aux_measurable_limitDrift (d := d) hα
  set Y : ℕ → Ω → Vec d := fun N ↦
    coupledEuler (limitDrift α) (sqrtMatrix Sig) X B s (t / ((N : ℝ≥0) + 1)) (N + 1)
  have hYm (N : ℕ) : Measurable (Y N) :=
    (measurable_coupledEuler h.brownian h.measurable hF (sqrtMatrix Sig) s _ (N + 1)).mono
      (ℱ.le _) le_rfl
  have h1 (N : ℕ) : ∫ ω, g ω * ∫ y, f y
      ∂((eulerKernel (limitDrift α) Sig ((t : ℝ) / ((N : ℝ) + 1)) ^ (N + 1)) (X s ω)) ∂P =
      ∫ ω, g ω * f (Y N ω) ∂P := by
    have h2 := integral_mul_coupledEuler (Sig := Sig) h.brownian h.measurable hF s
      (t / ((N : ℝ≥0) + 1)) f hg hgC (N + 1)
    push_cast at h2
    exact h2.symm
  simp_rw [h1]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h3 : TendstoInMeasure P (fun n ↦ Y (ns n)) atTop (X (s + t)) := fun ε hε ↦
    (h.tendstoInMeasure_coupledEuler hα hα1 hSig s t ε hε).comp hns
  obtain ⟨ms, -, hms⟩ := h3.exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ C * ‖f‖) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_⟩
  · exact ((hg.mono (ℱ.le s) le_rfl).mul
      (f.continuous.measurable.comp (hYm (ns (ms n))))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hgC ω) (f.norm_coe_le_norm _) (norm_nonneg _) ((abs_nonneg _).trans (hgC ω))
  · filter_upwards [hms] with ω hω
    exact ((f.continuous.tendsto _).comp hω).const_mul (g ω)

end RWSD
