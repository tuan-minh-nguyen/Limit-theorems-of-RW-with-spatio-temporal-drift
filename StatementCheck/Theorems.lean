module

public import StatementCheck.Definitions

/-! # Theorems 1.1, 1.2 and 1.3 in terms of Mathlib

The main theorems are stated here without any definition of this project, so that they can be
compared with the paper line by line. Every proof is an application of the corresponding theorem of
the library.

**Notation.** `EuclideanSpace ℝ (Fin d)` is the space `ℝ^d` with the Euclidean norm. Its coordinates
are indexed by `Fin d = {0, …, d-1}`, so that the index `i` of the paper is `i + 1` here.
`P[Z | 𝒢]` is the conditional expectation. `toEuclideanLin B x` is the product `B x` of a matrix and
a vector, `‖B‖` is the operator norm of a matrix, and `NormedSpace.exp` is the exponential, so that
`n^B = NormedSpace.exp (Real.log n • B)`. `multivariateGaussian 0 Ξ` is the law `N(0, Ξ)`, and
`TendstoInDistribution Y atTop id (fun _ ↦ P) γ` means that the random vectors `Y n` converge in
distribution to the law `γ` as `n → ∞`. -/

public section

open Filter Matrix MeasureTheory ProbabilityTheory RWSD
open scoped ComplexConjugate ENNReal Kronecker NNReal Nat Topology RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace StatementCheck

/-! ### The assumptions -/

section Assumptions

variable {Ω : Type*} {𝒜 : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Vec d}

theorem momentAssumption (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞) :
    MomentAssumption P X := by
  obtain ⟨p, hp, h⟩ := moment
  refine ⟨mean, p, hp, ?_⟩
  have h1 : ∀ n ω, ‖X n ω‖ₑ ^ p = ENNReal.ofReal (‖X n ω‖ ^ p) := fun n ω ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  simpa only [h1] using h

theorem eq_driftField {α : ℝ} {H : Vec d → Vec d} (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s)
    (H_zero : H 0 = 0) : H = driftField α := by
  funext s
  rcases eq_or_ne s 0 with rfl | hs
  · rw [H_zero, driftField_zero]
  · exact H_def s hs

end Assumptions

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1(a)** of the paper: above the critical line. -/
theorem theorem_1_1_a
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 2
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ ((n : ℝ) ^ β)⁻¹ • H (S n ω))
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun _ ↦ Sig i j)
    -- above the critical line
    (above : α < 2 * β - 1) :
    -- `S_n / √n` converges in distribution to `N(0, Sig)`
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • S n ω) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 Sig) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  exact tendstoInDistribution_above_critical hα hαβ hβ above (momentAssumption mean moment)
    ⟨posDef, drift, covariance⟩

/-- The predicate that `π` is a stationary distribution, written out in terms of Mathlib. -/
theorem stationary_iff {d : ℕ} {α : ℝ} {H : Vec d → Vec d}
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    {Sig : Matrix (Fin d) (Fin d) ℝ}
    {root : Matrix (Fin d) (Fin d) ℝ} (root_posSemidef : root.PosSemidef)
    (root_sq : root * root = Sig) {Stationary : Measure (Vec d) → Prop}
    (Stationary_def : ∀ π, Stationary π ↔
      ∃ (Ω' : Type) (𝒜' : MeasurableSpace Ω') (P' : Measure Ω') (𝒢 : Filtration ℝ≥0 𝒜')
        (Y B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧
        -- `B` is a standard Brownian motion with respect to the filtration `𝒢`
        (∀ t, Measurable[𝒢 t] (B t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ B t ω) ∧
        (∀ᵐ ω ∂P', B 0 ω = 0) ∧
        (∀ s t, s ≤ t → P'.map (fun ω ↦ B t ω - B s ω) =
          multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
        (∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝒢 s) P') ∧
        -- `Y` is adapted and continuous, and it solves the equation
        (∀ t, Measurable[𝒢 t] (Y t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ Y t ω) ∧
        (∀ᵐ ω ∂P', ∀ t : ℝ≥0, Y t ω = Y 0 ω +
          (∫ s in (0 : ℝ)..t, (-(1 / 2 : ℝ) • Y s.toNNReal ω + H (Y s.toNNReal ω))) +
            toEuclideanLin root (B t ω)) ∧
        -- `Y_t` has the law `π` for every `t ≥ 0`
        ∀ t, P'.map (Y t) = π)
    (π : Measure (Vec d)) :
    Stationary π ↔ IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π := by
  obtain rfl := eq_driftField H_def H_zero
  rw [Stationary_def, sqrtMatrix_eq root_posSemidef root_sq]
  constructor
  · rintro ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩, h9⟩
  · rintro ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩, h9⟩
    exact ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Theorem 1.1(b)** of the paper: on the critical line. -/
theorem theorem_1_1_b
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 2 with the parameters on the critical line
    (α β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hβ : β = (α + 1) / 2)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ ((n : ℝ) ^ β)⁻¹ • H (S n ω))
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun _ ↦ Sig i j)
    (d_pos : 1 ≤ d)
    -- the matrix `Sig^(1/2)`, and the stationary distributions of the stochastic differential
    -- equation `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t`
    (root : Matrix (Fin d) (Fin d) ℝ) (root_posSemidef : root.PosSemidef)
    (root_sq : root * root = Sig) (Stationary : Measure (EuclideanSpace ℝ (Fin d)) → Prop)
    (Stationary_def : ∀ π, Stationary π ↔
      ∃ (Ω' : Type) (𝒜' : MeasurableSpace Ω') (P' : Measure Ω') (𝒢 : Filtration ℝ≥0 𝒜')
        (Y B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧
        -- `B` is a standard Brownian motion with respect to the filtration `𝒢`
        (∀ t, Measurable[𝒢 t] (B t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ B t ω) ∧
        (∀ᵐ ω ∂P', B 0 ω = 0) ∧
        (∀ s t, s ≤ t → P'.map (fun ω ↦ B t ω - B s ω) =
          multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
        (∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝒢 s) P') ∧
        -- `Y` is adapted and continuous, and it solves the equation
        (∀ t, Measurable[𝒢 t] (Y t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ Y t ω) ∧
        (∀ᵐ ω ∂P', ∀ t : ℝ≥0, Y t ω = Y 0 ω +
          (∫ s in (0 : ℝ)..t, (-(1 / 2 : ℝ) • Y s.toNNReal ω + H (Y s.toNNReal ω))) +
            toEuclideanLin root (B t ω)) ∧
        -- `Y_t` has the law `π` for every `t ≥ 0`
        ∀ t, P'.map (Y t) = π) :
    -- there is exactly one stationary distribution, and `S_n / √n` converges to it in distribution
    ∃ (π : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure π), Stationary π ∧
      (∀ π', Stationary π' → π' = π) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • S n ω) atTop id (fun _ ↦ P) π := by
  have : NeZero d := ⟨by omega⟩
  have hiff := stationary_iff H_def H_zero root_posSemidef root_sq Stationary_def
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain ⟨π, hπ, h1, h2, -, h3⟩ := exists_tendstoInDistribution_on_critical hα hα1 hβ
    (momentAssumption mean moment) (hX := X_measurable) ⟨posDef, drift, covariance⟩
  refine ⟨π, hπ, (hiff π).2 h1, fun π' hπ' ↦ ?_, h3⟩
  have h4 := (hiff π').1 hπ'
  refine h2 π' ?_ h4
  obtain ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, hY, hlaw⟩ := h4
  rw [← hlaw 0]
  exact Measure.isProbabilityMeasure_map ((hY.measurable 0).mono (𝒢.le 0) le_rfl).aemeasurable

/-- **Theorem 1.1(b)** of the paper, the density in the case `d = 1`. -/
theorem theorem_1_1_b_density (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    (Sig : Matrix (Fin 1) (Fin 1) ℝ) (posDef : Sig.PosDef)
    -- the stationary distributions as in `theorem_1_1_b`
    (root : Matrix (Fin 1) (Fin 1) ℝ) (root_posSemidef : root.PosSemidef)
    (root_sq : root * root = Sig) (Stationary : Measure (EuclideanSpace ℝ (Fin 1)) → Prop)
    (Stationary_def : ∀ π, Stationary π ↔
      ∃ (Ω' : Type) (𝒜' : MeasurableSpace Ω') (P' : Measure Ω') (𝒢 : Filtration ℝ≥0 𝒜')
        (Y B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure P' ∧
        -- `B` is a standard Brownian motion with respect to the filtration `𝒢`
        (∀ t, Measurable[𝒢 t] (B t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ B t ω) ∧
        (∀ᵐ ω ∂P', B 0 ω = 0) ∧
        (∀ s t, s ≤ t → P'.map (fun ω ↦ B t ω - B s ω) =
          multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
        (∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝒢 s) P') ∧
        -- `Y` is adapted and continuous, and it solves the equation
        (∀ t, Measurable[𝒢 t] (Y t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ Y t ω) ∧
        (∀ᵐ ω ∂P', ∀ t : ℝ≥0, Y t ω = Y 0 ω +
          (∫ s in (0 : ℝ)..t, (-(1 / 2 : ℝ) • Y s.toNNReal ω + H (Y s.toNNReal ω))) +
            toEuclideanLin root (B t ω)) ∧
        -- `Y_t` has the law `π` for every `t ≥ 0`
        ∀ t, P'.map (Y t) = π)
    (π : Measure (EuclideanSpace ℝ (Fin 1))) (hπ : Stationary π) :
    -- `π` has the density `p(x) = C exp(-Sig⁻¹ (x²/2 - 2/(α+1) |x|^(α+1)))`
    ∃ C : ℝ, 0 < C ∧ π.map (fun x ↦ x 0) = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      (C * Real.exp (-(Sig 0 0)⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1)))) := by
  have h1 := (stationary_iff H_def H_zero root_posSemidef root_sq Stationary_def π).1 hπ
  have hprob : IsProbabilityMeasure π := by
    obtain ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, hY, hlaw⟩ := h1
    rw [← hlaw 0]
    exact Measure.isProbabilityMeasure_map ((hY.measurable 0).mono (𝒢.le 0) le_rfl).aemeasurable
  have h2 := h1.map_eq_withDensity_of_isProbabilityMeasure hα hα1 posDef
  simp only [← neg_mul] at h2
  refine ⟨_, lt_of_le_of_ne (inv_nonneg.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) ?_, h2⟩
  -- otherwise the density would vanish
  intro h3
  have h4 : IsProbabilityMeasure (π.map fun x ↦ x 0) := Measure.isProbabilityMeasure_map
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.aemeasurable
  rw [h2, ← h3] at h4
  simpa using h4.measure_univ

/-- **Theorem 1.1(c)** of the paper: below the critical line. -/
theorem theorem_1_1_c
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 2 with the parameters below the critical line
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) (below : 2 * β - 1 < α)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ ((n : ℝ) ^ β)⁻¹ • H (S n ω))
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun _ ↦ Sig i j)
    (d_pos : 1 ≤ d)
    -- the numbers `γ` and `r`
    (γ r : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (r_def : r = γ ^ (-1 / (1 - α))) :
    -- `n^(-γ) ‖S_n‖ → r` almost surely, and the distance of `n^(-γ) S_n` to the sphere of radius
    -- `r` tends to zero
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-γ) * ‖S n ω‖) atTop (𝓝 r)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.infDist ((n : ℝ) ^ (-γ) • S n ω)
        {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r}) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have hm := momentAssumption mean moment
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  rw [neg_div] at r_def
  subst γ_def r_def
  refine ⟨ae_tendsto_below_critical hα hαβ hβ below hm h, ?_⟩
  have h1 : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = ((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))} =
      Metric.sphere 0 (((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))) := by
    ext x
    simp
  rw [h1]
  exact ae_tendsto_infDist_sphere_below_critical hα hαβ hβ below hm h

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2(a)** of the paper: the subcritical case. -/
theorem theorem_1_2_a
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the subcritical case
    (subcritical : lmax < 1 / 2) :
    -- the Lyapunov equation has exactly one solution `Ξ`, and `S_n / √n → N(0, Ξ)` in distribution
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ,
      (∀ Ξ', ((1 / 2 : ℝ) • 1 - A) * Ξ' + Ξ' * ((1 / 2 : ℝ) • 1 - Aᵀ) = Sig ↔ Ξ' = Ξ) ∧
      Ξ.PosDef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • S n ω) atTop id (fun _ ↦ P)
        (multivariateGaussian 0 Ξ) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  obtain ⟨Ξ, h1, h2, h3, h4⟩ := exists_tendstoInDistribution_subcritical (hX := X_measurable)
    (momentAssumption mean moment)
    ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩ subcritical
  exact ⟨Ξ, fun Ξ' ↦ ⟨h3 Ξ', fun h ↦ h ▸ h2⟩, h1, h4⟩

/-- **Theorem 1.2(b)** of the paper: the supercritical case. -/
theorem theorem_1_2_b
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the supercritical case
    (supercritical : 1 / 2 < lmin) :
    ∃ W : Ω → EuclideanSpace ℝ (Fin d), Measurable W ∧ MemLp W 2 P ∧
      -- `W` is not degenerate
      (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < Var[fun ω ↦ ⟪v, W ω⟫; P]) ∧
      -- `n^(-A) S_n → W` almost surely and in `L²`
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        toEuclideanLin (NormedSpace.exp (Real.log n • (-A))) (S n ω)) atTop (𝓝 (W ω))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        toEuclideanLin (NormedSpace.exp (Real.log n • (-A))) (S n ω) - W ω) 2 P) atTop (𝓝 0) ∧
      -- `(S_n - n^A W) / √n → N(0, -Ξ)` in distribution, where `Ξ` solves the Lyapunov equation
      ∃ Ξ : Matrix (Fin d) (Fin d) ℝ,
        (∀ Ξ', ((1 / 2 : ℝ) • 1 - A) * Ξ' + Ξ' * ((1 / 2 : ℝ) • 1 - Aᵀ) = Sig ↔ Ξ' = Ξ) ∧
        (-Ξ).PosDef ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ •
          (S n ω - toEuclideanLin (NormedSpace.exp (Real.log n • A)) (W ω))) atTop id (fun _ ↦ P)
          (multivariateGaussian 0 (-Ξ)) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  obtain ⟨W, h1, h2, h3, h4, h5, Ξ, h6, h7, h8, h9⟩ := exists_tendsto_supercritical
    (hX := X_measurable) (momentAssumption mean moment)
    ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩ supercritical
  exact ⟨W, h1, h2, h3, h4, h5, Ξ, fun Ξ' ↦ ⟨h8 Ξ', fun h ↦ h ▸ h7⟩, h6, h9⟩

/-- The formula `vec(Ξ) = (I ⊗ B + B ⊗ I)⁻¹ vec(Sig)` with `B = I/2 - A` for the solution of the
Lyapunov equation, which follows Theorem 1.2 in the paper. Here `vec` stacks the columns of a
matrix. -/
theorem vec_lyapunov_solution {d : ℕ} (A Sig : Matrix (Fin d) (Fin d) ℝ) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (sub_or_super : lmax < 1 / 2 ∨ 1 / 2 < lmin)
    (B : Matrix (Fin d) (Fin d) ℝ) (B_def : B = (1 / 2 : ℝ) • 1 - A) :
    IsUnit (1 ⊗ₖ B + B ⊗ₖ 1) ∧ ∀ Ξ : Matrix (Fin d) (Fin d) ℝ,
      ((1 / 2 : ℝ) • 1 - A) * Ξ + Ξ * ((1 / 2 : ℝ) • 1 - Aᵀ) = Sig →
        vec Ξ = (1 ⊗ₖ B + B ⊗ₖ 1)⁻¹ *ᵥ vec Sig := by
  subst B_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  have h0 : ∀ Δ : Matrix (Fin d) (Fin d) ℝ, lyapunov A Δ = 0 → Δ = 0 := fun Δ hΔ ↦
    sub_or_super.elim (fun h ↦ eq_zero_of_lyapunov_eq_zero_of_re_lt (re_lt_of_lambdaMax_lt h) hΔ)
      fun h ↦ eq_zero_of_lyapunov_eq_zero_of_lt_re (lt_re_of_lt_lambdaMin h) hΔ
  obtain ⟨h1, h2⟩ := vec_eq_inv_mulVec_of_lyapunov h0
  exact ⟨h1, fun Ξ hΞ ↦ h2 Ξ Sig hΞ⟩

/-- The matrix `𝒱` of Theorem 1.2(c) in the library. -/
theorem jordanCov_eq {d : ℕ} {K V : Matrix (Fin d) (Fin d) ℂ} {last : Fin d}
    (last_def : (last : ℕ) + 1 = d) (V_def : ∀ i j : Fin d, V i j =
      (-1) ^ ((i + 1 : ℕ) + (j + 1)) / ((d - (i + 1))! * (d - (j + 1))! *
        (2 * d - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) * K last last) : V = jordanCov K := by
  ext i j
  have h1 : ∀ i : Fin d, blockLast i = last := fun i ↦ by
    ext
    simp only [blockLast]
    omega
  have h2 : ∀ i : Fin d, coIndex i = d - (i + 1) := fun i ↦ by
    simp only [coIndex]
    omega
  have h3 : ∀ i : Fin d, ((d - (i + 1) : ℕ) : ℂ) = d - ((i : ℕ) + 1) := fun i ↦ by
    rw [Nat.cast_sub i.isLt]
    push_cast
    ring
  rw [V_def, jordanCov, h1, h1, h2, h2, h3, h3]
  congr 2
  · rw [show (i + 1 : ℕ) + (j + 1) = (i + j) + 2 by ring, pow_add]
    simp
  · ring

/-- The Jordan block in the library. -/
theorem jordanBlock_eq {k : ℕ} {lam : ℂ} {N : Matrix (Fin k) (Fin k) ℂ}
    (N_def : ∀ i j, N i j = if (i : ℕ) + 1 = j then 1 else 0) :
    lam • 1 + N = jordanBlock k lam := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, N_def, jordanBlock, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The exponents of the logarithm in the library. -/
theorem coIndex_add_half {k : ℕ} (i : Fin k) :
    (coIndex i : ℝ) + 1 / 2 = (k : ℝ) - (i + 1) + 1 / 2 := by
  have h1 : coIndex i + (i + 1) = k := by
    simp only [coIndex]
    omega
  have h2 : (coIndex i : ℝ) + (i + 1) = k := by exact_mod_cast h1
  linarith

/-- **Theorem 1.2(c)** of the paper: the critical case. The matrices `D n` are complex in general,
and `N(0, Q V Q*)` is the law of a centred Gaussian vector `Z` in `ℂ^d` with `𝔼[Z Z*] = Q V Q*`. If
the vectors are not real, then this does not determine the law of `Z`. Therefore we also give the
matrix `𝔼[Z Zᵀ] = Q V' Qᵀ`, which does not occur in the paper. -/
theorem theorem_1_2_c
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the Jordan form `A = Q (lam I + N) Q⁻¹` with `Re lam = 1/2`
    (lam : ℂ) (lam_re : lam.re = 1 / 2) (Q : Matrix (Fin d) (Fin d) ℂ) (Q_isUnit : IsUnit Q)
    (N : Matrix (Fin d) (Fin d) ℂ) (N_def : ∀ i j, N i j = if (i : ℕ) + 1 = j then 1 else 0)
    (jordan : A.map (algebraMap ℝ ℂ) = Q * (lam • 1 + N) * Q⁻¹)
    -- the matrices `D_n = Q diag((log n)^(d - 1/2), …, (log n)^(1/2)) Q⁻¹`
    (D : ℕ → Matrix (Fin d) (Fin d) ℂ) (D_def : ∀ n : ℕ, D n =
      Q * diagonal (fun i : Fin d ↦ ((Real.log n ^ ((d : ℝ) - (i + 1) + 1 / 2) : ℝ) : ℂ)) * Q⁻¹)
    -- the matrix `𝒱`; the last index is `last`
    (last : Fin d) (last_def : (last : ℕ) + 1 = d) (V : Matrix (Fin d) (Fin d) ℂ)
    (V_def : ∀ i j : Fin d, V i j = (-1) ^ ((i + 1 : ℕ) + (j + 1)) /
      ((d - (i + 1))! * (d - (j + 1))! * (2 * d - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) *
        (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹ᴴ) last last)
    -- the matrix `𝒱'`, which is defined like `𝒱` with `(Q⁻¹)ᵀ` instead of `(Q⁻¹)*`
    (V' : Matrix (Fin d) (Fin d) ℂ)
    (V'_def : ∀ i j : Fin d, V' i j = (-1) ^ ((i + 1 : ℕ) + (j + 1)) /
      ((d - (i + 1))! * (d - (j + 1))! * (2 * d - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) *
        (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹ᵀ) last last) :
    -- `D_n⁻¹ n^(-A) S_n` converges in distribution to `γ = N(0, Q V Q*)`
    ∃ (γ : Measure (EuclideanSpace ℂ (Fin d))) (_ : IsProbabilityMeasure γ),
      IsGaussian γ ∧ ∫ z, z ∂γ = 0 ∧ (∀ i j, ∫ z, z i * conj (z j) ∂γ = (Q * V * Qᴴ) i j) ∧
      (∀ i j, ∫ z, z i * z j ∂γ = (Q * V' * Qᵀ) i j) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (((D n)⁻¹ *
        (NormedSpace.exp (Real.log n • (-A))).map (algebraMap ℝ ℂ)) *ᵥ fun j ↦ (S n ω j : ℂ)))
        atTop id (fun _ ↦ P) γ := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  rw [jordanBlock_eq N_def] at jordan
  obtain ⟨γ, hγ, h1, h2⟩ := exists_tendstoInDistribution_critical_complex (hX := X_measurable)
    (momentAssumption mean moment)
    ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩ lam_re Q_isUnit
    jordan (D := D) fun n ↦ by
      rw [D_def, jordanScale]
      simp only [coIndex_add_half]
  refine ⟨γ, hγ, h1.isGaussian, h1.integral_eq_zero, fun i j ↦ ?_, fun i j ↦ ?_, h2⟩
  · rw [h1.covariance, jordanCov_eq last_def V_def]
  · rw [h1.pseudoCovariance, jordanCov_eq last_def V'_def]

/-- **Theorem 1.2(c)** of the paper in the case that the matrices `D n` are real. -/
theorem theorem_1_2_c_real
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the Jordan form `A = Q (lam I + N) Q⁻¹` with `Re lam = 1/2`
    (lam : ℂ) (lam_re : lam.re = 1 / 2) (Q : Matrix (Fin d) (Fin d) ℂ) (Q_isUnit : IsUnit Q)
    (N : Matrix (Fin d) (Fin d) ℂ) (N_def : ∀ i j, N i j = if (i : ℕ) + 1 = j then 1 else 0)
    (jordan : A.map (algebraMap ℝ ℂ) = Q * (lam • 1 + N) * Q⁻¹)
    -- the matrices `D_n = Q diag((log n)^(d - 1/2), …, (log n)^(1/2)) Q⁻¹` are real
    (D : ℕ → Matrix (Fin d) (Fin d) ℝ) (D_def : ∀ n : ℕ, (D n).map (algebraMap ℝ ℂ) =
      Q * diagonal (fun i : Fin d ↦ ((Real.log n ^ ((d : ℝ) - (i + 1) + 1 / 2) : ℝ) : ℂ)) * Q⁻¹)
    -- the matrix `𝒱`; the last index is `last`
    (last : Fin d) (last_def : (last : ℕ) + 1 = d) (V : Matrix (Fin d) (Fin d) ℂ)
    (V_def : ∀ i j : Fin d, V i j = (-1) ^ ((i + 1 : ℕ) + (j + 1)) /
      ((d - (i + 1))! * (d - (j + 1))! * (2 * d - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) *
        (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹ᴴ) last last) :
    -- `Ξ = Q V Q*` is a real matrix, and `D_n⁻¹ n^(-A) S_n → N(0, Ξ)` in distribution
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.map (algebraMap ℝ ℂ) = Q * V * Qᴴ ∧ Ξ.PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        toEuclideanLin ((D n)⁻¹ * NormedSpace.exp (Real.log n • (-A))) (S n ω)) atTop id (fun _ ↦ P)
        (multivariateGaussian 0 Ξ) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  rw [jordanBlock_eq N_def] at jordan
  obtain ⟨Ξ, h1, h2, h3⟩ := exists_tendstoInDistribution_critical (hX := X_measurable)
    (momentAssumption mean moment)
    ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩ lam_re Q_isUnit
    jordan (D := D) fun n ↦ by
      rw [D_def, jordanScale]
      simp only [coIndex_add_half]
  exact ⟨Ξ, by rw [h2, jordanCov_eq last_def V_def], h1, h3⟩

/-! ### Theorem 1.3 -/

/-- The matrix `𝒱` of Theorem 1.3 in the library. -/
theorem criticalMatrix_eq {R : ℕ} {m : Fin R → ℕ} {lam lam' : Fin R → ℂ}
    {T V : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ}
    (V_def : ∀ r s (i last_r : Fin (m r)) (j last_s : Fin (m s)), (last_r : ℕ) + 1 = m r →
      (last_s : ℕ) + 1 = m s → lam r = lam' s →
        V ⟨r, i⟩ ⟨s, j⟩ = (-1) ^ (m r + m s - (i + 1) - (j + 1)) /
          ((m r - (i + 1))! * (m s - (j + 1))! *
            (m r + m s - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) * T ⟨r, last_r⟩ ⟨s, last_s⟩)
    (V_zero : ∀ r s (i : Fin (m r)) (j : Fin (m s)), lam r ≠ lam' s → V ⟨r, i⟩ ⟨s, j⟩ = 0) :
    V = criticalMatrix m lam lam' T := by
  ext ⟨r, i⟩ ⟨s, j⟩
  by_cases h : lam r = lam' s
  · have h1 : ∀ {k : ℕ} (i : Fin k), (blockLast i : ℕ) + 1 = k := fun {k} i ↦ by
      have := i.isLt
      simp only [blockLast]
      omega
    have h2 : ∀ {k : ℕ} (i : Fin k), coIndex i = k - (i + 1) := fun {k} i ↦ by
      simp only [coIndex]
      omega
    have h3 : ∀ {k : ℕ} (i : Fin k), ((k - (i + 1) : ℕ) : ℂ) = k - ((i : ℕ) + 1) :=
      fun {k} i ↦ by
        rw [Nat.cast_sub i.isLt]
        push_cast
        ring
    rw [V_def r s i (blockLast i) j (blockLast j) (h1 i) (h1 j) h]
    simp only [criticalMatrix, h, if_true]
    rw [h2, h2, h3, h3]
    congr 2
    · congr 1
      have := i.isLt
      have := j.isLt
      omega
    · ring
  · rw [V_zero r s i j h]
    simp only [criticalMatrix, h, if_false]

theorem mul_mul_transpose_eq {κ : Type*} {d : ℕ} (B : Matrix κ (Fin d) ℝ)
    (P Sig : Matrix (Fin d) (Fin d) ℝ) : B * P * Sig * (B * P)ᵀ = B * P * Sig * Pᵀ * Bᵀ := by
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem half_sub_mul_add {κ : Type*} [Fintype κ] [DecidableEq κ] (M Ξ : Matrix κ κ ℝ) :
    ((1 / 2 : ℝ) • 1 - M) * Ξ + Ξ * ((1 / 2 : ℝ) • 1 - M)ᵀ = lyapunov M Ξ := by
  rw [lyapunov, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]

theorem sub_half_mul_add {κ : Type*} [Fintype κ] [DecidableEq κ] (M Ξ : Matrix κ κ ℝ) :
    (M - (1 / 2 : ℝ) • 1) * Ξ + Ξ * (M - (1 / 2 : ℝ) • 1)ᵀ = -lyapunov M Ξ := by
  rw [← half_sub_mul_add, ← neg_sub ((1 / 2 : ℝ) • (1 : Matrix κ κ ℝ)) M, Matrix.transpose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_add]

/-- The Jordan form in the library. -/
theorem isCriticalJordanForm {R : ℕ} {m : Fin R → ℕ} {lam : Fin R → ℂ}
    (lam_re : ∀ r, (lam r).re = 1 / 2) {N : ∀ r, Matrix (Fin (m r)) (Fin (m r)) ℂ}
    (N_def : ∀ r i j, N r i j = if (i : ℕ) + 1 = j then 1 else 0)
    {Ac : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℝ}
    {Q : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ} (Q_isUnit : IsUnit Q)
    (jordan : Ac.map (algebraMap ℝ ℂ) = Q * blockDiagonal' (fun r ↦ lam r • 1 + N r) * Q⁻¹) :
    IsCriticalJordanForm Ac m lam Q Q⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 Q_isUnit
  refine ⟨Matrix.mul_nonsing_inv Q hdet, Matrix.nonsing_inv_mul Q hdet, ?_, lam_re⟩
  rw [jordan, jordanMatrix]
  simp only [jordanBlock_eq (N_def _)]

/-- **Theorem 1.3** of the paper. The matrices `D n` are complex in general, and the limit is the
law of a centred Gaussian vector `(Zs, Zc, Zu)` with values in `ℝ^s × ℂ^c × ℝ^u` whose covariance
matrix is `diag(Ξs, Q V Q*, Ξu)`. As in Theorem 1.2(c) we also give the matrix
`𝔼[Zc Zcᵀ] = Q V' Qᵀ`. -/
theorem theorem_1_3
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the subspaces `E_s`, `E_c` and `E_u` are the sums of the real generalised eigenspaces `E(z)`
    -- for the eigenvalues `z` of `A` with `Re z < 1/2`, `Re z = 1/2` and `Re z > 1/2`, where `E(z)`
    -- consists of the vectors `x ∈ ℝ^d` with `((A - z) (A - z̄))^d x = 0`
    (E : Set ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (E_def : ∀ s, E s = ⨆ (z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (_ : z.re ∈ s),
      LinearMap.ker (toEuclideanLin (((A - z.re • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 +
        z.im ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d)))
    -- the projections for the decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u`
    (Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ) (P_add : Ps + Pc + Pu = 1)
    (Ps_mem : ∀ x, toEuclideanLin Ps x ∈ E (Set.Iio (1 / 2)))
    (Pc_mem : ∀ x, toEuclideanLin Pc x ∈ E {1 / 2})
    (Pu_mem : ∀ x, toEuclideanLin Pu x ∈ E (Set.Ioi (1 / 2)))
    -- orthonormal bases of the subspaces, as the rows of the matrices `Bs`, `Bc` and `Bu`; the
    -- basis of `E_c` is indexed by the pairs `(r, i)` with `1 ≤ r ≤ R` and `1 ≤ i ≤ m_r`
    {ιs ιu : Type*} [Fintype ιs] [DecidableEq ιs] [Fintype ιu] [DecidableEq ιu]
    {R : ℕ} (m : Fin R → ℕ) (bs : OrthonormalBasis ιs ℝ (E (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis (Σ r, Fin (m r)) ℝ (E {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (E (Set.Ioi (1 / 2))))
    (Bs : Matrix ιs (Fin d) ℝ) (Bs_def : ∀ i j, Bs i j = (bs i : EuclideanSpace ℝ (Fin d)) j)
    (Bc : Matrix (Σ r, Fin (m r)) (Fin d) ℝ)
    (Bc_def : ∀ i j, Bc i j = (bc i : EuclideanSpace ℝ (Fin d)) j)
    (Bu : Matrix ιu (Fin d) ℝ) (Bu_def : ∀ i j, Bu i j = (bu i : EuclideanSpace ℝ (Fin d)) j)
    -- the restrictions of `A` in these bases, and the Jordan form `A_c = Q J_c Q⁻¹`
    (As : Matrix ιs ιs ℝ) (As_def : As = Bs * A * Bsᵀ)
    (Ac : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℝ) (Ac_def : Ac = Bc * A * Bcᵀ)
    (Au : Matrix ιu ιu ℝ) (Au_def : Au = Bu * A * Buᵀ)
    (lam : Fin R → ℂ) (lam_re : ∀ r, (lam r).re = 1 / 2)
    (N : ∀ r, Matrix (Fin (m r)) (Fin (m r)) ℂ)
    (N_def : ∀ r i j, N r i j = if (i : ℕ) + 1 = j then 1 else 0)
    (Q : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) (Q_isUnit : IsUnit Q)
    (jordan : Ac.map (algebraMap ℝ ℂ) = Q * blockDiagonal' (fun r ↦ lam r • 1 + N r) * Q⁻¹)
    -- the matrices `D_n = Q ⊕_r diag((log n)^(m_r - 1/2), …, (log n)^(1/2)) Q⁻¹`
    (D : ℕ → Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) (D_def : ∀ n : ℕ, D n =
      Q * diagonal (fun q ↦ ((Real.log n ^ ((m q.1 : ℝ) - (q.2 + 1) + 1 / 2) : ℝ) : ℂ)) * Q⁻¹)
    -- the matrices `Σ̃` and `𝒱`; the last index of the block `r` is `last r`
    (T : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (T_def : T = Q⁻¹ * (Bc * Pc * Sig * Pcᵀ * Bcᵀ).map (algebraMap ℝ ℂ) * Q⁻¹ᴴ)
    (V : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (V_def : ∀ r s (i last_r : Fin (m r)) (j last_s : Fin (m s)), (last_r : ℕ) + 1 = m r →
      (last_s : ℕ) + 1 = m s → lam r = lam s →
        V ⟨r, i⟩ ⟨s, j⟩ = (-1) ^ (m r + m s - (i + 1) - (j + 1)) /
          ((m r - (i + 1))! * (m s - (j + 1))! *
            (m r + m s - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) * T ⟨r, last_r⟩ ⟨s, last_s⟩)
    (V_zero : ∀ r s (i : Fin (m r)) (j : Fin (m s)), lam r ≠ lam s → V ⟨r, i⟩ ⟨s, j⟩ = 0)
    -- the matrices `Σ̃'` and `𝒱'`, which are defined like `Σ̃` and `𝒱` with `(Q⁻¹)ᵀ` instead of
    -- `(Q⁻¹)*` and with the conjugate of `lam s` instead of `lam s`
    (T' : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (T'_def : T' = Q⁻¹ * (Bc * Pc * Sig * Pcᵀ * Bcᵀ).map (algebraMap ℝ ℂ) * Q⁻¹ᵀ)
    (V' : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (V'_def : ∀ r s (i last_r : Fin (m r)) (j last_s : Fin (m s)), (last_r : ℕ) + 1 = m r →
      (last_s : ℕ) + 1 = m s → lam r = conj (lam s) →
        V' ⟨r, i⟩ ⟨s, j⟩ = (-1) ^ (m r + m s - (i + 1) - (j + 1)) /
          ((m r - (i + 1))! * (m s - (j + 1))! *
            (m r + m s - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) * T' ⟨r, last_r⟩ ⟨s, last_s⟩)
    (V'_zero : ∀ r s (i : Fin (m r)) (j : Fin (m s)), lam r ≠ conj (lam s) →
      V' ⟨r, i⟩ ⟨s, j⟩ = 0) :
    ∃ (Wu : Ω → EuclideanSpace ℝ (Fin d)) (Ξs : Matrix ιs ιs ℝ) (Ξu : Matrix ιu ιu ℝ)
      (γ : Measure (EuclideanSpace ℝ ιs × EuclideanSpace ℂ (Σ r, Fin (m r)) × EuclideanSpace ℝ ιu))
      (_ : IsProbabilityMeasure γ),
      -- `n^(-A) Pu S_n → Wu` almost surely
      Measurable Wu ∧ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        toEuclideanLin (NormedSpace.exp (Real.log n • (-A))) (toEuclideanLin Pu (S n ω))) atTop
          (𝓝 (Wu ω))) ∧
      -- `Ξs` and `Ξu` are the unique solutions of the Lyapunov equations
      (∀ Ξ, ((1 / 2 : ℝ) • 1 - As) * Ξ + Ξ * ((1 / 2 : ℝ) • 1 - As)ᵀ =
        Bs * Ps * Sig * Psᵀ * Bsᵀ ↔ Ξ = Ξs) ∧
      (∀ Ξ, (Au - (1 / 2 : ℝ) • 1) * Ξ + Ξ * (Au - (1 / 2 : ℝ) • 1)ᵀ =
        Bu * Pu * Sig * Puᵀ * Buᵀ ↔ Ξ = Ξu) ∧
      -- `γ` is the centred Gaussian law with the covariance matrix `diag(Ξs, Q V Q*, Ξu)`
      IsGaussian γ ∧ ∫ z, z ∂γ = 0 ∧
      (∀ i j, ∫ z, z.1 i * z.1 j ∂γ = Ξs i j) ∧
      (∀ i j, ∫ z, z.2.1 i * conj (z.2.1 j) ∂γ = (Q * V * Qᴴ) i j) ∧
      (∀ i j, ∫ z, z.2.1 i * z.2.1 j ∂γ = (Q * V' * Qᵀ) i j) ∧
      (∀ i j, ∫ z, z.2.2 i * z.2.2 j ∂γ = Ξu i j) ∧
      (∀ i j, ∫ z, (z.1 i : ℂ) * z.2.1 j ∂γ = 0) ∧ (∀ i j, ∫ z, z.1 i * z.2.2 j ∂γ = 0) ∧
      (∀ i j, ∫ z, z.2.1 i * (z.2.2 j : ℂ) ∂γ = 0) ∧
      -- the joint convergence in distribution
      TendstoInDistribution (fun (n : ℕ) ω ↦
        ((√n)⁻¹ • toEuclideanLin (Bs * Ps) (S n ω),
          WithLp.toLp 2 (((D n)⁻¹ *
            (NormedSpace.exp (Real.log n • (-Ac))).map (algebraMap ℝ ℂ)) *ᵥ
              fun j ↦ (toEuclideanLin (Bc * Pc) (S n ω) j : ℂ)),
          (√n)⁻¹ • (toEuclideanLin (Bu * Pu) (S n ω) -
            toEuclideanLin (NormedSpace.exp (Real.log n • Au)) (toEuclideanLin Bu (Wu ω)))))
        atTop id (fun _ ↦ P) γ := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  obtain rfl : E = spectralSubspace A :=
    funext fun s ↦ (E_def s).trans (spectralSubspace_eq A s).symm
  obtain rfl : Bs = basisMatrix bs := Matrix.ext Bs_def
  obtain rfl : Bc = basisMatrix bc := Matrix.ext Bc_def
  obtain rfl : Bu = basisMatrix bu := Matrix.ext Bu_def
  subst As_def Ac_def Au_def T_def T'_def
  have hJ := isCriticalJordanForm lam_re N_def Q_isUnit jordan
  obtain ⟨W, Ξs, Ξu, γ, hγ, h1, -, h2, h3, h4, h5, h6, h7, h9, h8⟩ :=
    exists_tendstoInDistribution_spectral_complex (hX := X_measurable)
      (momentAssumption mean moment)
      ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩
      ⟨Ps_mem, Pc_mem, Pu_mem, P_add⟩ bs bc bu hJ (D := D) fun n ↦ by
        rw [D_def, logScale]
        simp only [coIndex_add_half]
  rw [mul_mul_transpose_eq] at h3 h4 h5 h6 h7
  rw [← criticalMatrix_eq V_def V_zero] at h7
  rw [mul_mul_transpose_eq, ← criticalMatrix_eq V'_def V'_zero] at h9
  refine ⟨W, Ξs, Ξu, γ, hγ, h1, h2, fun Ξ ↦ ?_, fun Ξ ↦ ?_, h7.isGaussian, h7.integral_eq_zero,
    h7.stable, h7.center, h9, h7.unstable, h7.stable_center, h7.stable_unstable,
    h7.center_unstable, h8⟩
  · rw [half_sub_mul_add]
    exact ⟨h4 Ξ, fun h ↦ h ▸ h3⟩
  · rw [sub_half_mul_add, neg_eq_iff_eq_neg]
    exact ⟨h6 Ξ, fun h ↦ h ▸ h5⟩

/-- **Theorem 1.3** of the paper in the case that the matrices `D n` are real. The limit is the
normal law with the covariance matrix `diag(Ξs, Ξc, Ξu)`, where `Ξc = Q V Q*`. -/
theorem theorem_1_3_real
    -- the increments `X_1, X_2, …`, the walk `S_n` and the `σ`-algebras `ℱ_n = σ(X_1, …, X_n)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (X_measurable : ∀ n, Measurable (X n))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S_def : ∀ n ω, S n ω = ∑ k ∈ Finset.Icc 1 n, X k ω)
    (ℱ : ℕ → MeasurableSpace Ω)
    (ℱ_def : ∀ n, ℱ n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance)
    -- Assumption 1
    (mean : ∫ ω, X 1 ω ∂P = 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖X n ω‖ ^ p) ∂P) < ∞)
    -- Assumption 3, where `lmin` and `lmax` are the numbers `λ_min(A)` and `λ_max(A)`
    (A Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (drift : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • toEuclideanLin A (S n ω))
    (ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℰ_measurable : ∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j)
    (covariance : ∀ n ≥ 1, ∀ i j,
      P[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[P] fun ω ↦ Sig i j + ℰ n ω i j)
    (ℰ_tendsto : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂P) atTop (𝓝 0))
    -- the subspaces `E_s`, `E_c` and `E_u` are the sums of the real generalised eigenspaces `E(z)`
    -- for the eigenvalues `z` of `A` with `Re z < 1/2`, `Re z = 1/2` and `Re z > 1/2`, where `E(z)`
    -- consists of the vectors `x ∈ ℝ^d` with `((A - z) (A - z̄))^d x = 0`
    (E : Set ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (E_def : ∀ s, E s = ⨆ (z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (_ : z.re ∈ s),
      LinearMap.ker (toEuclideanLin (((A - z.re • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 +
        z.im ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d)))
    -- the projections for the decomposition `ℝ^d = E_s ⊕ E_c ⊕ E_u`
    (Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ) (P_add : Ps + Pc + Pu = 1)
    (Ps_mem : ∀ x, toEuclideanLin Ps x ∈ E (Set.Iio (1 / 2)))
    (Pc_mem : ∀ x, toEuclideanLin Pc x ∈ E {1 / 2})
    (Pu_mem : ∀ x, toEuclideanLin Pu x ∈ E (Set.Ioi (1 / 2)))
    -- orthonormal bases of the subspaces, as the rows of the matrices `Bs`, `Bc` and `Bu`; the
    -- basis of `E_c` is indexed by the pairs `(r, i)` with `1 ≤ r ≤ R` and `1 ≤ i ≤ m_r`
    {ιs ιu : Type*} [Fintype ιs] [DecidableEq ιs] [Fintype ιu] [DecidableEq ιu]
    {R : ℕ} (m : Fin R → ℕ) (bs : OrthonormalBasis ιs ℝ (E (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis (Σ r, Fin (m r)) ℝ (E {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (E (Set.Ioi (1 / 2))))
    (Bs : Matrix ιs (Fin d) ℝ) (Bs_def : ∀ i j, Bs i j = (bs i : EuclideanSpace ℝ (Fin d)) j)
    (Bc : Matrix (Σ r, Fin (m r)) (Fin d) ℝ)
    (Bc_def : ∀ i j, Bc i j = (bc i : EuclideanSpace ℝ (Fin d)) j)
    (Bu : Matrix ιu (Fin d) ℝ) (Bu_def : ∀ i j, Bu i j = (bu i : EuclideanSpace ℝ (Fin d)) j)
    -- the restrictions of `A` in these bases, and the Jordan form `A_c = Q J_c Q⁻¹`
    (As : Matrix ιs ιs ℝ) (As_def : As = Bs * A * Bsᵀ)
    (Ac : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℝ) (Ac_def : Ac = Bc * A * Bcᵀ)
    (Au : Matrix ιu ιu ℝ) (Au_def : Au = Bu * A * Buᵀ)
    (lam : Fin R → ℂ) (lam_re : ∀ r, (lam r).re = 1 / 2)
    (N : ∀ r, Matrix (Fin (m r)) (Fin (m r)) ℂ)
    (N_def : ∀ r i j, N r i j = if (i : ℕ) + 1 = j then 1 else 0)
    (Q : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) (Q_isUnit : IsUnit Q)
    (jordan : Ac.map (algebraMap ℝ ℂ) = Q * blockDiagonal' (fun r ↦ lam r • 1 + N r) * Q⁻¹)
    -- the matrices `D_n = Q ⊕_r diag((log n)^(m_r - 1/2), …, (log n)^(1/2)) Q⁻¹` are real
    (D : ℕ → Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℝ)
    (D_def : ∀ n : ℕ, (D n).map (algebraMap ℝ ℂ) =
      Q * diagonal (fun q ↦ ((Real.log n ^ ((m q.1 : ℝ) - (q.2 + 1) + 1 / 2) : ℝ) : ℂ)) * Q⁻¹)
    -- the matrices `Σ̃` and `𝒱`; the last index of the block `r` is `last r`
    (T : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (T_def : T = Q⁻¹ * (Bc * Pc * Sig * Pcᵀ * Bcᵀ).map (algebraMap ℝ ℂ) * Q⁻¹ᴴ)
    (V : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ)
    (V_def : ∀ r s (i last_r : Fin (m r)) (j last_s : Fin (m s)), (last_r : ℕ) + 1 = m r →
      (last_s : ℕ) + 1 = m s → lam r = lam s →
        V ⟨r, i⟩ ⟨s, j⟩ = (-1) ^ (m r + m s - (i + 1) - (j + 1)) /
          ((m r - (i + 1))! * (m s - (j + 1))! *
            (m r + m s - ((i : ℕ) + 1) - ((j : ℕ) + 1) + 1)) * T ⟨r, last_r⟩ ⟨s, last_s⟩)
    (V_zero : ∀ r s (i : Fin (m r)) (j : Fin (m s)), lam r ≠ lam s → V ⟨r, i⟩ ⟨s, j⟩ = 0) :
    ∃ (Wu : Ω → EuclideanSpace ℝ (Fin d)) (Ξs : Matrix ιs ιs ℝ)
      (Ξc : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℝ) (Ξu : Matrix ιu ιu ℝ),
      -- `n^(-A) Pu S_n → Wu` almost surely
      Measurable Wu ∧ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        toEuclideanLin (NormedSpace.exp (Real.log n • (-A))) (toEuclideanLin Pu (S n ω))) atTop
          (𝓝 (Wu ω))) ∧
      -- the matrices `Ξs`, `Ξc` and `Ξu`
      (∀ Ξ, ((1 / 2 : ℝ) • 1 - As) * Ξ + Ξ * ((1 / 2 : ℝ) • 1 - As)ᵀ =
        Bs * Ps * Sig * Psᵀ * Bsᵀ ↔ Ξ = Ξs) ∧
      Ξc.map (algebraMap ℝ ℂ) = Q * V * Qᴴ ∧
      (∀ Ξ, (Au - (1 / 2 : ℝ) • 1) * Ξ + Ξ * (Au - (1 / 2 : ℝ) • 1)ᵀ =
        Bu * Pu * Sig * Puᵀ * Buᵀ ↔ Ξ = Ξu) ∧
      (fromBlocks Ξs 0 0 (fromBlocks Ξc 0 0 Ξu)).PosSemidef ∧
      -- the joint convergence in distribution
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Sum.elim
        ((√n)⁻¹ • toEuclideanLin (Bs * Ps) (S n ω)).ofLp (Sum.elim
          (toEuclideanLin ((D n)⁻¹ * NormedSpace.exp (Real.log n • (-Ac)) * (Bc * Pc)) (S n ω)).ofLp
          ((√n)⁻¹ • (toEuclideanLin (Bu * Pu) (S n ω) -
            toEuclideanLin (NormedSpace.exp (Real.log n • Au))
              (toEuclideanLin Bu (Wu ω)))).ofLp)))
        atTop id (fun _ ↦ P)
        (multivariateGaussian 0 (fromBlocks Ξs 0 0 (fromBlocks Ξc 0 0 Ξu))) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  obtain rfl := lambdaMin_eq lmin_def
  obtain rfl := lambdaMax_eq lmax_def
  obtain rfl : E = spectralSubspace A :=
    funext fun s ↦ (E_def s).trans (spectralSubspace_eq A s).symm
  obtain rfl : Bs = basisMatrix bs := Matrix.ext Bs_def
  obtain rfl : Bc = basisMatrix bc := Matrix.ext Bc_def
  obtain rfl : Bu = basisMatrix bu := Matrix.ext Bu_def
  subst As_def Ac_def Au_def T_def
  have hJ := isCriticalJordanForm lam_re N_def Q_isUnit jordan
  obtain ⟨W, Ξs, Ξc, Ξu, h1, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_tendstoInDistribution_spectral (hX := X_measurable) (momentAssumption mean moment)
      ⟨lmin_pos, lmax_lt, posDef, drift, ℰ, ℰ_measurable, covariance, ℰ_tendsto⟩
      ⟨Ps_mem, Pc_mem, Pu_mem, P_add⟩ bs bc bu hJ (D := D) fun n ↦ by
        rw [D_def, logScale]
        simp only [coIndex_add_half]
  rw [mul_mul_transpose_eq] at h3 h4 h5 h6 h7
  rw [← criticalMatrix_eq V_def V_zero] at h5
  refine ⟨W, Ξs, Ξc, Ξu, h1, h2, fun Ξ ↦ ?_, h5, fun Ξ ↦ ?_, h8, h9⟩
  · rw [half_sub_mul_add]
    exact ⟨h4 Ξ, fun h ↦ h ▸ h3⟩
  · rw [sub_half_mul_add, neg_eq_iff_eq_neg]
    exact ⟨h7 Ξ, fun h ↦ h ▸ h6⟩

end StatementCheck
