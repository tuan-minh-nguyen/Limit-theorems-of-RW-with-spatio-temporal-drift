module

public import RWSD.Nonlinear.StepPath
public import StatementCheck.Theorems

/-! # The lemmas of the paper in terms of Mathlib

The lemmas and propositions that are used in the proofs of the main theorems are stated here without
any definition of this project; see `Theorems.lean` for the notation. Every proof is an application
of the corresponding results of the library.

The Skorokhod space `D([0, T], ℝ^d)` is not available in Mathlib. For this reason its points and its
topology are written out in Lemmas 2.4 and 2.7: we take any topological space whose points are the
functions on `[0, T]` that are right-continuous and have left limits, and whose open sets are those
of Skorokhod's distance.

Some hypotheses of the paper are not needed in the proofs. They are kept in the statements, and the
linter for unused variables is switched off. -/

set_option linter.unusedVariables false

public section

open Filter Matrix MeasureTheory ProbabilityTheory RWSD
open scoped ComplexConjugate ENNReal NNReal Topology RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace StatementCheck

/-! ### Section 2.1: above the critical line -/

/-- **Lemma 2.1** of the paper. -/
theorem lemma_2_1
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
    (above : α < 2 * β - 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖S n ω‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  filter_upwards [h.ae_norm_walk_le_above hα (by linarith) above (momentAssumption mean moment) hε]
    with ω ⟨C, hC0, hC⟩
  refine ⟨C + 1, by linarith, fun n hn ↦ (hC n hn).trans ?_⟩
  gcongr
  linarith

/-! ### Section 2.2: on the critical line -/

/-- **Lemma 2.2** of the paper. `Solution P' 𝒢 Y` means that `Y` is a weak solution of the
stochastic differential equation `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` under the
probability measure `P'` with respect to the filtration `𝒢`. The function `P_t f` of the paper is
`x ↦ ∫ y, f y ∂(Q t x)`. -/
theorem lemma_2_2 {d : ℕ} (d_pos : 1 ≤ d) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H_def : ∀ s, s ≠ 0 → H s = ‖s‖ ^ (α - 1) • s) (H_zero : H 0 = 0)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef)
    (root : Matrix (Fin d) (Fin d) ℝ) (root_posSemidef : root.PosSemidef)
    (root_sq : root * root = Sig)
    (Solution : ∀ {Ω' : Type} {𝒜' : MeasurableSpace Ω'},
      Measure Ω' → Filtration ℝ≥0 𝒜' → (ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) → Prop)
    (Solution_def : ∀ {Ω' : Type} {𝒜' : MeasurableSpace Ω'} (P' : Measure Ω')
      (𝒢 : Filtration ℝ≥0 𝒜') (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), Solution P' 𝒢 Y ↔
      IsProbabilityMeasure P' ∧ ∃ B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
        -- `B` is a standard Brownian motion with respect to the filtration `𝒢`
        (∀ t, Measurable[𝒢 t] (B t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ B t ω) ∧
        (∀ᵐ ω ∂P', B 0 ω = 0) ∧
        (∀ s t, s ≤ t → P'.map (fun ω ↦ B t ω - B s ω) =
          multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
        (∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝒢 s) P') ∧
        -- `Y` is adapted and continuous, and it solves the equation
        (∀ t, Measurable[𝒢 t] (Y t)) ∧ (∀ᵐ ω ∂P', Continuous fun t ↦ Y t ω) ∧
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, Y t ω = Y 0 ω +
          (∫ s in (0 : ℝ)..t, (-(1 / 2 : ℝ) • Y s.toNNReal ω + H (Y s.toNNReal ω))) +
            toEuclideanLin root (B t ω)) :
    -- for every initial law there is a global weak solution
    (∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
      ∃ (Ω' : Type) (𝒜' : MeasurableSpace Ω') (P' : Measure Ω') (𝒢 : Filtration ℝ≥0 𝒜')
        (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), Solution P' 𝒢 Y ∧ P'.map (Y 0) = ν) ∧
    -- the law of the solution is determined by the initial law
    (∀ (Ω₁ Ω₂ : Type) (𝒜₁ : MeasurableSpace Ω₁) (𝒜₂ : MeasurableSpace Ω₂) (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (𝒢₁ : Filtration ℝ≥0 𝒜₁) (𝒢₂ : Filtration ℝ≥0 𝒜₂)
      (Y₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)) (Y₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)),
        Solution P₁ 𝒢₁ Y₁ → Solution P₂ 𝒢₂ Y₂ → P₁.map (Y₁ 0) = P₂.map (Y₂ 0) →
          P₁.map (fun ω t ↦ Y₁ t ω) = P₂.map (fun ω t ↦ Y₂ t ω)) ∧
    -- the Markov semigroup: `Q t x` is the law of `Y_t` for the solution with `Y_0 = x`
    ∃ Q : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      (∀ t, IsMarkovKernel (Q t)) ∧ Q 0 = Kernel.id ∧ (∀ s t, Q (s + t) = Q t ∘ₖ Q s) ∧
      (∀ (Ω' : Type) (𝒜' : MeasurableSpace Ω') (P' : Measure Ω') (𝒢 : Filtration ℝ≥0 𝒜')
        (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), Solution P' 𝒢 Y →
          (∀ x, P'.map (Y 0) = Measure.dirac x → ∀ t, P'.map (Y t) = Q t x) ∧
          -- the Markov property
          ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ), Measurable f → (∀ y, |f y| ≤ K) → ∀ s t,
            P'[fun ω ↦ f (Y (s + t) ω) | 𝒢 s] =ᵐ[P'] fun ω ↦ ∫ y, f y ∂(Q t (Y s ω))) ∧
      -- the unique stationary distribution, and the exponential ergodicity
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ (∀ t, Q t ∘ₘ π = π) ∧
        (∀ π' : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π' →
          (∀ t, Q t ∘ₘ π' = π') → π' = π) ∧
        ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
          ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ), Measurable f → (∀ y, |f y| ≤ K) →
            ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0),
              |∫ y, f y ∂(Q t x) - ∫ y, f y ∂π| ≤
                C * Real.exp (-lam * t) * (1 + ‖x‖ ^ 2) * K := by
  have : NeZero d := ⟨by omega⟩
  obtain rfl := eq_driftField H_def H_zero
  -- the solutions in the library
  have hsol : ∀ {Ω' : Type} {𝒜' : MeasurableSpace Ω'} (P' : Measure Ω')
      (𝒢 : Filtration ℝ≥0 𝒜') (Y : ℝ≥0 → Ω' → Vec d), Solution P' 𝒢 Y ↔
        IsProbabilityMeasure P' ∧ ∃ B : ℝ≥0 → Ω' → Vec d,
          IsWeakSolution P' 𝒢 (limitDrift α) (sqrtMatrix Sig) Y B := by
    intro Ω' 𝒜' P' 𝒢 Y
    rw [Solution_def, sqrtMatrix_eq root_posSemidef root_sq]
    refine and_congr_right fun _ ↦ exists_congr fun B ↦ ?_
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hex := hasWeakSolution_limitDrift (d := d) hα hα1 posDef
  refine ⟨fun ν hν ↦ ?_, fun Ω₁ Ω₂ 𝒜₁ 𝒜₂ P₁ P₂ 𝒢₁ 𝒢₂ Y₁ Y₂ h1 h2 h0 ↦ ?_, ?_⟩
  · obtain ⟨Ω', 𝒜', P', 𝒢, Y, B, hP, hY, h0⟩ := hex ν hν
    exact ⟨Ω', 𝒜', P', 𝒢, Y, (hsol P' 𝒢 Y).2 ⟨hP, B, hY⟩, h0⟩
  · obtain ⟨hP₁, B₁, hY₁⟩ := (hsol P₁ 𝒢₁ Y₁).1 h1
    obtain ⟨hP₂, B₂, hY₂⟩ := (hsol P₂ 𝒢₂ Y₂).1 h2
    exact hY₁.map_eq_of_limitDrift hα hα1 posDef hY₂ h0
  · obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 posDef hex
    obtain ⟨π, hπ, hinv, huniq, -, C, lam, hC, hlam, herg⟩ :=
      hQ.exists_invariant hα hα1 posDef hex
    refine ⟨Q, hQ.isMarkovKernel, hQ.zero_eq_id hα hα1 posDef hex,
      hQ.add_eq_comp hα hα1 posDef hex, fun Ω' 𝒜' P' 𝒢 Y hY ↦ ?_, π, hπ, fun t ↦ hinv t,
      fun π' hπ' h' ↦ huniq π' hπ' (h' 1), C, lam, hC, hlam, fun f K hf hK x t ↦ ?_⟩
    · obtain ⟨hP, B, hY'⟩ := (hsol P' 𝒢 Y).1 hY
      exact ⟨fun x hx ↦ hQ.map_eq_of_map_zero_eq_dirac hα hα1 posDef hY' hx,
        fun f K hf hK s t ↦ hQ.condExp_eq hα hα1 posDef hY' s t hf hK⟩
    · have h1 := herg t x f hf K hK
      rwa [← neg_mul] at h1

/-- **Lemma 2.3** of the paper. -/
theorem lemma_2_3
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω) :
    ⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖G n ω‖ ^ 2) ∂P < ∞ := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hm := momentAssumption mean moment
  obtain ⟨K, hK0, hK⟩ := exists_integral_norm_sq_rescaled_le hα hα1 hβ hm (h.isDrift hm)
  refine lt_of_le_of_lt (iSup₂_le fun n _ ↦ ?_) (ENNReal.ofReal_lt_top (r := K))
  have h1 : ∀ ω, G n ω = rescaled (1 / 2) X n ω := fun ω ↦ by
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hm.memLp_two_rescaled X_measurable _ n).integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hK n)

/-- The index `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}` in the library. -/
theorem eq_lastIndex {m : ℕ → ℝ → ℕ}
    (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ clock k - clock n ≤ s} (m n s)) (n : ℕ) (s : ℝ)
    (hs : 0 ≤ s) : m n s = lastIndex n s :=
  (m_def n s hs).unique ⟨⟨le_lastIndex n hs, clock_lastIndex_sub_le n hs⟩,
    fun k hk ↦ (le_lastIndex_iff hk.1 hs).2 hk.2⟩

/-- **Lemma 2.4** of the paper: the processes `t ↦ G_(m(n,t))`, `0 ≤ t ≤ T`, are random elements of
the Skorokhod space `D([0, T], ℝ^d)`, and their laws are tight. -/
theorem lemma_2_4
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω)
    -- `t_n = 1 + 1/2 + ⋯ + 1/n` and `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}`
    (t : ℕ → ℝ) (t_def : ∀ n, t n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ))
    (m : ℕ → ℝ → ℕ) (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ t k - t n ≤ s} (m n s))
    (T : ℝ) (hT : 0 < T)
    -- the Skorokhod space `D = D([0, T], ℝ^d)`: its points are the functions on `[0, T]` that are
    -- right-continuous and have left limits, and its topology is that of Skorokhod's distance
    -- `inf_λ max (sup_t |λ(t) - t|, sup_t ‖x(λ(t)) - y(t)‖)`
    {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    (eval : D → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d))
    (eval_injective : Function.Injective eval)
    (range_eval : Set.range eval = {x | ∀ t, ContinuousWithinAt x (Set.Ici t) t ∧
      ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)})
    (isOpen_def : ∀ O : Set D, IsOpen O ↔ ∀ x ∈ O, ∃ ε : ℝ, 0 < ε ∧ ∀ y,
      (∃ lam : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
        ∀ t, dist (eval x (lam t)) (eval y t) ≤ ε) → y ∈ O)
    -- the process `Ḡ^(n)(t) = G_(m(n,t))`, `0 ≤ t ≤ T`
    (Gbar : ℕ → Ω → D) (Gbar_def : ∀ n ω t, eval (Gbar n ω) t = G (m n t) ω) :
    (∀ n, Measurable (Gbar n)) ∧ IsTightMeasureSet {μ | ∃ n ≥ 1, μ = P.map (Gbar n)} := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hD := h.diffusionScheme hα hα1 hβ (momentAssumption mean moment)
  obtain rfl : G = rescaled (1 / 2) X := by
    funext n ω
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  obtain rfl : t = clock := by
    funext n
    simp only [t_def, clock, one_div]
  have hm := eq_lastIndex m_def
  -- `D` and the Skorokhod space of the library are homeomorphic
  obtain ⟨e, he⟩ := exists_homeomorph_skorokhodSpace eval_injective range_eval isOpen_def
  have hG : ∀ n ω, e (Gbar n ω) = stepPath T n fun j ↦ rescaled (1 / 2) X j ω := fun n ω ↦
    SkorokhodSpace.ext fun s ↦ by rw [he, Gbar_def, hm n s s.2.1, stepPath_apply]
  have hmeas : ∀ n, Measurable (Gbar n) := fun n ↦ by
    have h1 := e.symm.continuous.measurable.comp (hD.measurable_stepPath T n)
    refine (congrArg Measurable (funext fun ω ↦ ?_)).mp h1
    rw [Function.comp_apply, ← hG, e.symm_apply_apply]
  refine ⟨hmeas, isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (hD.isTight_stepPath hα hα1 T) ε hε
  have hK' : IsClosed (closure K) := isClosed_closure
  refine ⟨e ⁻¹' closure K, e.isCompact_preimage.2 hK.closure, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [Measure.map_apply (hmeas n) (hK'.preimage e.continuous).measurableSet.compl]
  refine le_trans (le_of_eq ?_) ((measure_mono (Set.compl_subset_compl.2 subset_closure)).trans
    (hKε _ ⟨n, hn, rfl⟩))
  rw [Measure.map_apply (hD.measurable_stepPath T n) hK'.measurableSet.compl]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_compl_iff, hG]

/-- The conditions (i) and (ii) of Aldous' criterion in the proof of Lemma 2.4 of the paper for the
processes `s ↦ G_(m(n,s))`, `0 ≤ s ≤ T`. In (ii) the `σ`-algebras `𝒢_s = σ(G_(m(n,u)) : 0 ≤ u ≤ s)`
are those generated by the process. -/
theorem lemma_2_4_conditions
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω)
    -- `t_n = 1 + 1/2 + ⋯ + 1/n` and `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}`
    (t : ℕ → ℝ) (t_def : ∀ n, t n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ))
    (m : ℕ → ℝ → ℕ) (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ t k - t n ≤ s} (m n s))
    -- the process `s ↦ G_(m(n,s))`
    (Gbar : ℕ → ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Gbar_def : ∀ n s ω, Gbar n s ω = G (m n s) ω)
    (T : ℝ) (hT : 0 < T) :
    -- condition (i)
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ⨆ n ≥ 1, P {ω | ∃ s ∈ Set.Icc 0 T, R < ‖Gbar n s ω‖} <
      ENNReal.ofReal ε) ∧
    -- condition (ii)
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ > 0, ∀ (τ : ℕ → Ω → ℝ) (θ : ℕ → ℝ),
      (∀ n, ∀ s ∈ Set.Icc 0 T, MeasurableSet[⨆ u ∈ Set.Icc 0 s,
        MeasurableSpace.comap (Gbar n u) inferInstance] {ω | τ n ω ≤ s}) →
      (∀ n ω, 0 ≤ τ n ω) → (∀ n, 0 ≤ θ n) → (∀ n, θ n ≤ δ) → (∀ n ω, τ n ω + θ n ≤ T) →
        limsup (fun n ↦ P {ω | ε < ‖Gbar n (τ n ω + θ n) ω - Gbar n (τ n ω) ω‖}) atTop ≤
          ENNReal.ofReal η := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hD := h.diffusionScheme hα hα1 hβ (momentAssumption mean moment)
  obtain rfl : G = rescaled (1 / 2) X := by
    funext n ω
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  obtain rfl : t = clock := by
    funext n
    simp only [t_def, clock, one_div]
  have hm := eq_lastIndex m_def
  have hG : ∀ n s, 0 ≤ s → Gbar n s = rescaled (1 / 2) X (lastIndex n s) := fun n s hs ↦ by
    funext ω
    rw [Gbar_def, hm n s hs]
  refine ⟨fun ε hε ↦ ?_, fun ε η hε hη ↦ ?_⟩
  · obtain ⟨R, -, hR⟩ := hD.exists_measureReal_step_gt_le hα hα1 hT.le (half_pos hε)
    refine ⟨R, lt_of_le_of_lt (iSup₂_le fun n hn ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))⟩
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (hR n hn))
    rintro ω ⟨s, hs, hω⟩
    exact ⟨s, hs, by rwa [hG n s hs.1] at hω⟩
  · obtain ⟨δ, hδ, hev⟩ := hD.exists_measureReal_step_le hα hα1 hT.le hε hη
    refine ⟨δ, hδ, fun τ θ hτ hτ0 hθ0 hθ hτT ↦ limsup_le_of_le (by isBoundedDefault) ?_⟩
    filter_upwards [hev] with n hn
    have h1 : ∀ s ∈ Set.Icc 0 T, MeasurableSet[⨆ u ∈ Set.Icc 0 s, MeasurableSpace.comap
        (rescaled (1 / 2) X (lastIndex n u)) inferInstance] {ω | τ n ω ≤ s} := by
      intro s hs
      have h2 := hτ n s hs
      have h3 : (⨆ u ∈ Set.Icc 0 s, MeasurableSpace.comap (Gbar n u) inferInstance) =
          ⨆ u ∈ Set.Icc 0 s, MeasurableSpace.comap (rescaled (1 / 2) X (lastIndex n u))
            (inferInstance : MeasurableSpace (Vec d)) :=
        iSup_congr fun u ↦ iSup_congr fun hu ↦ by rw [hG n u hu.1]
      rwa [h3] at h2
    have h4 := hn (τ n) (θ n) (hτ0 n) (hθ0 n) (hθ n) (hτT n) h1
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h4)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hG n _ (hτ0 n ω), hG n _ (add_nonneg (hτ0 n ω) (hθ0 n))]

/-- **Lemma 2.5** of the paper. The jump of the process `s ↦ G_(m(n,s))` at the time `s` is the
difference of its value and its left limit; for `s = 0` there is no jump. -/
theorem lemma_2_5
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω)
    -- `t_n = 1 + 1/2 + ⋯ + 1/n` and `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}`
    (t : ℕ → ℝ) (t_def : ∀ n, t n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ))
    (m : ℕ → ℝ → ℕ) (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ t k - t n ≤ s} (m n s))
    -- the process `s ↦ G_(m(n,s))`
    (Gbar : ℕ → ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Gbar_def : ∀ n s ω, Gbar n s ω = G (m n s) ω)
    (T : ℝ) (hT : 0 < T)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ s ∈ Set.Ioc 0 T,
      ε < ‖Gbar n s ω - Function.leftLim (fun u ↦ Gbar n u ω) s‖}) atTop (𝓝 0) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hD := h.diffusionScheme hα hα1 hβ (momentAssumption mean moment)
  obtain rfl : G = rescaled (1 / 2) X := by
    funext n ω
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  obtain rfl : t = clock := by
    funext n
    simp only [t_def, clock, one_div]
  have hm := eq_lastIndex m_def
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hD.tendsto_small_jumps hα hα1 hT.le hε) (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  rintro ω ⟨s, hs, hω⟩
  simp only [Gbar_def] at hω
  rcases sub_leftLim_lastIndex (fun j ↦ rescaled (1 / 2) X j ω) n (m := m n) (hm n) hs.1 with
    h1 | ⟨j, hj, hjs, h1⟩
  · rw [h1, norm_zero] at hω
    exact absurd hω (not_lt.2 hε.le)
  · rw [h1] at hω
    exact ⟨j, hj, hjs.trans_le hs.2, hω⟩

/-- **Lemma 2.6** of the paper. Here `ℒ φ = ⟨∇φ, F⟩ + (1/2) tr(Sig ∇²φ)` with the drift
`F(x) = -x/2 + H(x)`. -/
theorem lemma_2_6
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω)
    -- `t_n = 1 + 1/2 + ⋯ + 1/n` and `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}`
    (t : ℕ → ℝ) (t_def : ∀ n, t n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ))
    (m : ℕ → ℝ → ℕ) (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ t k - t n ≤ s} (m n s))
    -- the process `s ↦ G_(m(n,s))`
    (Gbar : ℕ → ℝ → Ω → EuclideanSpace ℝ (Fin d)) (Gbar_def : ∀ n s ω, Gbar n s ω = G (m n s) ω)
    (T : ℝ) (hT : 0 < T)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (L_def : ∀ x, L x = fderiv ℝ φ x (-(1 / 2 : ℝ) • x + H x) + 1 / 2 * ∑ a, ∑ b, Sig a b *
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) :
    Tendsto (fun n ↦ ∫⁻ ω, ⨆ s ∈ Set.Icc 0 T, ENNReal.ofReal
      |∑ j ∈ Finset.Ico n (m n s), (P[fun ω ↦ φ (G (j + 1) ω) - φ (G j ω) | ℱ j]) ω -
        ∫ u in (0 : ℝ)..s, L (Gbar n u ω)| ∂P) atTop (𝓝 0) := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hD := h.diffusionScheme hα hα1 hβ (momentAssumption mean moment)
  obtain rfl : G = rescaled (1 / 2) X := by
    funext n ω
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  obtain rfl : t = clock := by
    funext n
    simp only [t_def, clock, one_div]
  have hm := eq_lastIndex m_def
  obtain rfl : L = generator α Sig φ := by
    funext x
    rw [L_def]
    rfl
  refine (hD.tendsto_generator hα hα1 hφ hφc hT.le).congr fun n ↦ lintegral_congr fun ω ↦
    iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
  rw [← Real.enorm_eq_ofReal_abs, hm n s hs.1]
  congr 2
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hu
  simp only [Gbar_def, hm n u hu.1]

/-- **Lemma 2.7** of the paper: if `G_n` converges weakly to `ν` along the subsequence `n = θ k`,
then the processes `t ↦ G_(m(n,t))`, `0 ≤ t ≤ T`, with `n = θ k` converge weakly in the Skorokhod
space `D([0, T], ℝ^d)` to the weak solution `Y` of the stochastic differential equation with the
initial law `ν`. The solution is unique in law by Lemma 2.2. -/
theorem lemma_2_7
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
    (G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (G_def : ∀ n ω, G n ω = (√n)⁻¹ • S n ω)
    -- `t_n = 1 + 1/2 + ⋯ + 1/n` and `m(n, s) = max {k ≥ n : t_k - t_n ≤ s}`
    (t : ℕ → ℝ) (t_def : ∀ n, t n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ))
    (m : ℕ → ℝ → ℕ) (m_def : ∀ n s, 0 ≤ s → IsGreatest {k | n ≤ k ∧ t k - t n ≤ s} (m n s))
    (T : ℝ) (hT : 0 < T)
    -- the Skorokhod space `D = D([0, T], ℝ^d)`: its points are the functions on `[0, T]` that are
    -- right-continuous and have left limits, and its topology is that of Skorokhod's distance
    -- `inf_λ max (sup_t |λ(t) - t|, sup_t ‖x(λ(t)) - y(t)‖)`
    {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    (eval : D → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d))
    (eval_injective : Function.Injective eval)
    (range_eval : Set.range eval = {x | ∀ t, ContinuousWithinAt x (Set.Ici t) t ∧
      ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)})
    (isOpen_def : ∀ O : Set D, IsOpen O ↔ ∀ x ∈ O, ∃ ε : ℝ, 0 < ε ∧ ∀ y,
      (∃ lam : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
        ∀ t, dist (eval x (lam t)) (eval y t) ≤ ε) → y ∈ O)
    -- the process `Ḡ^(n)(t) = G_(m(n,t))`, `0 ≤ t ≤ T`
    (Gbar : ℕ → Ω → D) (Gbar_def : ∀ n ω t, eval (Gbar n ω) t = G (m n t) ω)
    -- the subsequence of `(G_n)` that converges weakly to `ν`
    (θ : ℕ → ℕ) (hθ : StrictMono θ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsProbabilityMeasure ν)
    (weak : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun k ↦ ∫ ω, f (G (θ k) ω) ∂P) atTop (𝓝 (∫ x, f x ∂ν)))
    -- the solution of `dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t` with `Y_0 ∼ ν`, and its path
    -- `(Y_t)`, `0 ≤ t ≤ T`, as a random element of `D`
    (root : Matrix (Fin d) (Fin d) ℝ) (root_posSemidef : root.PosSemidef)
    (root_sq : root * root = Sig)
    {Ω' : Type*} {𝒜' : MeasurableSpace Ω'} (P' : Measure Ω') [IsProbabilityMeasure P']
    (𝒢 : Filtration ℝ≥0 𝒜') (Y B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (B_measurable : ∀ t, Measurable[𝒢 t] (B t)) (B_continuous : ∀ᵐ ω ∂P', Continuous fun t ↦ B t ω)
    (B_zero : ∀ᵐ ω ∂P', B 0 ω = 0)
    (B_law : ∀ s t, s ≤ t → P'.map (fun ω ↦ B t ω - B s ω) =
      multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (B_indep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝒢 s) P')
    (Y_measurable : ∀ t, Measurable[𝒢 t] (Y t)) (Y_continuous : ∀ᵐ ω ∂P', Continuous fun t ↦ Y t ω)
    (Y_eq : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, Y t ω = Y 0 ω +
      (∫ s in (0 : ℝ)..t, (-(1 / 2 : ℝ) • Y s.toNNReal ω + H (Y s.toNNReal ω))) +
        toEuclideanLin root (B t ω))
    (Y_zero : P'.map (Y 0) = ν)
    (Ybar : Ω' → D) (Ybar_def : ∀ᵐ ω ∂P', ∀ t, eval (Ybar ω) t = Y (t : ℝ).toNNReal ω) :
    TendstoInDistribution (fun k ↦ Gbar (θ k)) atTop Ybar (fun _ ↦ P) P' := by
  have : NeZero d := ⟨by omega⟩
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hD := h.diffusionScheme hα hα1 hβ (momentAssumption mean moment)
  obtain rfl : G = rescaled (1 / 2) X := by
    funext n ω
    rw [G_def, rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  obtain rfl : t = clock := by
    funext n
    simp only [t_def, clock, one_div]
  have hm := eq_lastIndex m_def
  -- `D` and the Skorokhod space of the library are homeomorphic
  obtain ⟨e, he⟩ := exists_homeomorph_skorokhodSpace eval_injective range_eval isOpen_def
  have hG : ∀ n ω, e (Gbar n ω) = stepPath T n fun j ↦ rescaled (1 / 2) X j ω := fun n ω ↦
    SkorokhodSpace.ext fun s ↦ by rw [he, Gbar_def, hm n s s.2.1, stepPath_apply]
  have hY : IsWeakSolution P' 𝒢 (limitDrift α) (sqrtMatrix Sig) Y B := by
    rw [sqrtMatrix_eq root_posSemidef root_sq]
    exact ⟨⟨B_measurable, B_continuous, B_zero, B_law, B_indep⟩, Y_measurable, Y_continuous, Y_eq⟩
  have h1 := (hD.tendstoInDistribution_stepPath hα hα1 posDef hθ.tendsto_atTop weak hY Y_zero
    (Z := fun ω ↦ e (Ybar ω)) (by simpa only [he] using Ybar_def)).continuous_comp e.symm.continuous
  refine h1.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · rw [Function.comp_apply, ← hG, e.symm_apply_apply]
  · rw [Function.comp_apply, e.symm_apply_apply]

/-! ### Section 2.3: below the critical line -/

/-- **Lemma 2.8** of the paper. -/
theorem lemma_2_8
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
    (γ : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖(n : ℝ) ^ (-γ) • S n ω‖ ≤ C * (n : ℝ) ^ ε := by
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  subst γ_def
  filter_upwards [h.ae_norm_walk_le_below hα (by linarith) below (momentAssumption mean moment) hε]
    with ω ⟨C, hC0, hC⟩
  refine ⟨C + 1, by linarith, fun n hn ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (hC n hn).trans ?_
  gcongr
  linarith

/-- On the event `{σ_{m,ε} = ∞}` the sequence `V_n` satisfies the recursion of the library. -/
theorem ae_pathRecursion {Ω : Type*} {𝒜 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)}
    {α β γ : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (γ_def : γ = (1 - β) / (1 - α)) (hm : MomentAssumption P X)
    (h : NonlinearAssumption P (history X hX) X α β Sig) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < min (1 / 2) (γ - 1 / 2)) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ * (n : ℝ) ^ (-ε) < m) →
      PathRecursion (radialDrift α γ) (fun n ↦ ‖rescaled γ X n ω‖ ^ 2)
        fun n ↦ pathNoise α β γ X n ω := by
  have h1α : 0 < 1 - α := by linarith
  have hγ1 : γ ≤ 1 := by
    rw [γ_def, div_le_one h1α]
    linarith
  have hγ' : γ * (1 - α) = 1 - β := by
    rw [γ_def, div_mul_cancel₀ _ h1α.ne']
  have h1 := hε'.trans_le (min_le_left _ _)
  have h2 := hε'.trans_le (min_le_right _ _)
  filter_upwards [ae_exists_tendsto_pathNoise hα (by linarith) hγ1 hε h1 h2 hm (h.isDrift hm)
    (Nat.cast_nonneg m)] with ω hω hσ
  have h3 : ∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ ≤ m * (n : ℝ) ^ ε := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := (hσ n hn).le
    rwa [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)] at h4
  exact pathRecursion_norm_sq hα (by linarith) (by linarith) hγ1 hγ' hε h1 h3 (hω h3)

theorem measurable_sub_sum {Ω : Type*} {𝒢 : MeasurableSpace Ω} {V : ℕ → Ω → ℝ} {h : ℝ → ℝ}
    (hh : Measurable h) {n : ℕ} (hV : ∀ k ≤ n, Measurable (V k)) (hn : 1 ≤ n) :
    Measurable fun ω ↦
      V n ω - (V 1 ω + ∑ k ∈ Finset.Ico 1 n, 1 / ((k : ℝ) + 1) * h (V k ω)) :=
  (hV n le_rfl).sub ((hV 1 hn).add (Finset.measurable_fun_sum _ fun k hk ↦
    (hh.comp (hV k (Finset.mem_Ico.1 hk).2.le)).const_mul _))

/-- **Lemma 2.9** of the paper. The stopping time is `σ = inf {n ≥ 1 : ‖G_n‖ n^(-ε) ≥ m}`. -/
theorem lemma_2_9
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
    -- `γ`, `G_n = n^(-γ) S_n`, `V_n = ‖G_n‖²`, and `h(v) = 2 v^((α+1)/2) - 2 γ v`
    (γ : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G_def : ∀ n ω, G n ω = (n : ℝ) ^ (-γ) • S n ω) (V : ℕ → Ω → ℝ)
    (V_def : ∀ n ω, V n ω = ‖G n ω‖ ^ 2) (h : ℝ → ℝ)
    (h_def : ∀ v, h v = 2 * v ^ ((α + 1) / 2) - 2 * γ * v)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < min (1 / 2) (γ - 1 / 2))
    (σ : Ω → ℕ∞)
    (σ_def : ∀ ω, σ ω = ⨅ (n : ℕ) (_ : 1 ≤ n ∧ (m : ℝ) ≤ ‖G n ω‖ * (n : ℝ) ^ (-ε)), (n : ℕ∞)) :
    ∃ Q : ℕ → Ω → ℝ, (∀ n ≥ 1, Measurable[ℱ n] (Q n)) ∧
      (∀ n ≥ 1, ∀ ω, V n ω = V 1 ω + ∑ k ∈ Finset.Ico 1 n, 1 / ((k : ℝ) + 1) * h (V k ω) + Q n ω) ∧
      ∀ᵐ ω ∂P, ∃ q : ℝ, Tendsto (fun n : ℕ ↦ Q (min (n : ℕ∞) (σ ω)).toNat ω) atTop (𝓝 q) := by
  have hG : ∀ n ω, G n ω = rescaled γ X n ω := fun n ω ↦ by rw [G_def, S_def]; rfl
  obtain rfl : V = fun n ω ↦ ‖rescaled γ X n ω‖ ^ 2 := by
    funext n ω
    rw [V_def, hG]
  obtain rfl : h = radialDrift α γ := funext h_def
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have hN : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  have hm := momentAssumption mean moment
  set V : ℕ → Ω → ℝ := fun n ω ↦ ‖rescaled γ X n ω‖ ^ 2 with hV
  refine ⟨fun n ω ↦ V n ω - (V 1 ω + ∑ k ∈ Finset.Ico 1 n, 1 / ((k : ℝ) + 1) *
    radialDrift α γ (V k ω)), fun n hn ↦ ?_, fun n _ ω ↦ by ring, ?_⟩
  · -- measurability
    refine measurable_sub_sum (𝒢 := history X X_measurable n) (V := V)
      (continuous_radialDrift hα γ).measurable (fun k hk ↦ ?_) hn
    exact (measurable_norm.comp ((measurable_rescaled_history X_measurable γ k).mono
      ((history X X_measurable).mono hk) le_rfl)).pow_const 2
  · -- convergence of the stopped process
    filter_upwards [ae_pathRecursion hα hαβ hβ γ_def hm hN m hε hε'] with ω hω
    by_cases hσ : σ ω = ⊤
    · -- the event `{σ = ∞}`
      have h1 : ∀ n : ℕ, 1 ≤ n → ‖rescaled γ X n ω‖ * (n : ℝ) ^ (-ε) < m := by
        intro n hn
        by_contra h2
        have h3 : σ ω ≤ n := by
          rw [σ_def]
          exact iInf₂_le n ⟨hn, by rw [hG]; exact not_lt.1 h2⟩
        rw [hσ] at h3
        exact absurd h3 (by simp)
      obtain ⟨q, hq⟩ := (hω h1).exists_tendsto
      have h2 : ∀ n ≥ 1, V n ω - (V 1 ω + ∑ k ∈ Finset.Ico 1 n, 1 / ((k : ℝ) + 1) *
          radialDrift α γ (V k ω)) = pathNoise α β γ X n ω - pathNoise α β γ X 1 ω := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have h3 := (hω h1).recursion n hn
          rw [Finset.sum_Ico_succ_top hn]
          simp only [hV, one_div] at h3 ih ⊢
          linarith
      refine ⟨q - pathNoise α β γ X 1 ω, (hq.sub_const _).congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hσ, min_eq_left le_top, ENat.toNat_natCast]
      exact (h2 n hn).symm
    · -- on `{σ < ∞}` the stopped process is constant after the time `σ`
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hσ
      have h1 : Tendsto (fun _ : ℕ ↦ V s ω - (V 1 ω + ∑ k ∈ Finset.Ico 1 s, 1 / ((k : ℝ) + 1) *
          radialDrift α γ (V k ω))) atTop (𝓝 _) := tendsto_const_nhds
      refine ⟨_, h1.congr' ?_⟩
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [← hs, min_eq_right (by exact_mod_cast hn), ENat.toNat_natCast]

/-- **Lemma 2.10** of the paper. The event `{σ_{m,ε} = ∞}` consists of the `ω` with
`‖G_n‖ n^(-ε) < m` for all `n ≥ 1`. -/
theorem lemma_2_10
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
    -- `γ`, `G_n = n^(-γ) S_n`, `V_n = ‖G_n‖²`, and `h(v) = 2 v^((α+1)/2) - 2 γ v`
    (γ : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G_def : ∀ n ω, G n ω = (n : ℝ) ^ (-γ) • S n ω) (V : ℕ → Ω → ℝ)
    (V_def : ∀ n ω, V n ω = ‖G n ω‖ ^ 2) (h : ℝ → ℝ)
    (h_def : ∀ v, h v = 2 * v ^ ((α + 1) / 2) - 2 * γ * v)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < min (1 / 2) (γ - 1 / 2)) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, 1 ≤ n → ‖G n ω‖ * (n : ℝ) ^ (-ε) < m) →
      Tendsto (fun n ↦ V (n + 1) ω - V n ω) atTop (𝓝 0) := by
  have hG : ∀ n ω, G n ω = rescaled γ X n ω := fun n ω ↦ by rw [G_def, S_def]; rfl
  obtain rfl : V = fun n ω ↦ ‖rescaled γ X n ω‖ ^ 2 := by
    funext n ω
    rw [V_def, hG]
  obtain rfl : h = radialDrift α γ := funext h_def
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  filter_upwards [ae_pathRecursion hα hαβ hβ γ_def (momentAssumption mean moment)
    (hX := X_measurable) ⟨posDef, drift, covariance⟩ m hε hε'] with ω hω hσ
  simp only [hG] at hσ
  exact (hω hσ).tendsto_sub

/-- **Lemma 2.11** of the paper. -/
theorem lemma_2_11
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
    -- `γ`, `G_n = n^(-γ) S_n`, `V_n = ‖G_n‖²`, and `h(v) = 2 v^((α+1)/2) - 2 γ v`
    (γ : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G_def : ∀ n ω, G n ω = (n : ℝ) ^ (-γ) • S n ω) (V : ℕ → Ω → ℝ)
    (V_def : ∀ n ω, V n ω = ‖G n ω‖ ^ 2) (h : ℝ → ℝ)
    (h_def : ∀ v, h v = 2 * v ^ ((α + 1) / 2) - 2 * γ * v)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < min (1 / 2) (γ - 1 / 2))
    (a b a' b' : ℝ) (ha : 0 < a) (haa' : a < a') (hab' : a' < b') (hbb' : b' < b)
    (sign : 0 < sInf (h '' Set.Icc a b) ∨ sSup (h '' Set.Icc a b) < 0) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, 1 ≤ n → ‖G n ω‖ * (n : ℝ) ^ (-ε) < m) →
      {n : ℕ | V n ω ∈ Set.Icc a' b'}.Finite := by
  have hG : ∀ n ω, G n ω = rescaled γ X n ω := fun n ω ↦ by rw [G_def, S_def]; rfl
  obtain rfl : V = fun n ω ↦ ‖rescaled γ X n ω‖ ^ 2 := by
    funext n ω
    rw [V_def, hG]
  obtain rfl : h = radialDrift α γ := funext h_def
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have hK : IsCompact (radialDrift α γ '' Set.Icc a b) :=
    isCompact_Icc.image (continuous_radialDrift hα γ)
  filter_upwards [ae_pathRecursion hα hαβ hβ γ_def (momentAssumption mean moment)
    (hX := X_measurable) ⟨posDef, drift, covariance⟩ m hε hε'] with ω hω hσ
  simp only [hG] at hσ
  have h1 : ∀ᶠ n in atTop, ‖rescaled γ X n ω‖ ^ 2 ∉ Set.Icc a' b' := by
    rcases sign with hs | hs
    · exact (hω hσ).eventually_notMem_Icc_of_pos haa' hbb' hs fun v hv ↦
        csInf_le hK.bddBelow (Set.mem_image_of_mem _ hv)
    · refine (hω hσ).eventually_notMem_Icc_of_neg haa' hbb' (neg_pos.2 hs) fun v hv ↦ ?_
      rw [neg_neg]
      exact le_csSup hK.bddAbove (Set.mem_image_of_mem _ hv)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  by_contra h2
  exact hN n (not_lt.1 h2) hn

/-- **Lemma 2.12** of the paper. The subsequential limits of `(V_n)` are its cluster points. -/
theorem lemma_2_12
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
    -- `γ`, `G_n = n^(-γ) S_n`, `V_n = ‖G_n‖²`, and `h(v) = 2 v^((α+1)/2) - 2 γ v`
    (γ : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (G_def : ∀ n ω, G n ω = (n : ℝ) ^ (-γ) • S n ω) (V : ℕ → Ω → ℝ)
    (V_def : ∀ n ω, V n ω = ‖G n ω‖ ^ 2) (h : ℝ → ℝ)
    (h_def : ∀ v, h v = 2 * v ^ ((α + 1) / 2) - 2 * γ * v)
    (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < min (1 / 2) (γ - 1 / 2))
    (r : ℝ) (r_def : r = γ ^ (-1 / (1 - α))) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, 1 ≤ n → ‖G n ω‖ * (n : ℝ) ^ (-ε) < m) →
      BddAbove (Set.range fun n ↦ V n ω) ∧
        ∀ (v : ℝ) (θ : ℕ → ℕ), StrictMono θ → Tendsto (fun k ↦ V (θ k) ω) atTop (𝓝 v) →
          v = 0 ∨ v = r ^ 2 := by
  have hG : ∀ n ω, G n ω = rescaled γ X n ω := fun n ω ↦ by rw [G_def, S_def]; rfl
  obtain rfl : V = fun n ω ↦ ‖rescaled γ X n ω‖ ^ 2 := by
    funext n ω
    rw [V_def, hG]
  obtain rfl : h = radialDrift α γ := funext h_def
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h1α : 0 < 1 - α := by linarith
  have hγ : 0 < γ := by
    rw [γ_def]
    exact div_pos (by linarith) h1α
  have hr : r ^ 2 = γ ^ (-(2 / (1 - α))) := by
    rw [r_def, ← Real.rpow_two, ← Real.rpow_mul hγ.le]
    congr 1
    ring
  filter_upwards [ae_pathRecursion hα hαβ hβ γ_def (momentAssumption mean moment)
    (hX := X_measurable) ⟨posDef, drift, covariance⟩ m hε hε'] with ω hω hσ
  simp only [hG] at hσ
  refine ⟨?_, fun v θ hθ hv ↦ ?_⟩
  · obtain ⟨R, hR0, hR⟩ := exists_forall_radialDrift_le (by linarith : α < 1) hγ
    have h1 := (hω hσ).exists_eventually_lt (fun n ↦ sq_nonneg _) hR0 hR
    exact (isBoundedUnder_of_eventually_le (h1.mono fun _ h2 ↦ h2.le)).bddAbove_range
  · rw [hr]
    refine (hω hσ).eq_zero_or_eq_of_mapClusterPt (fun n ↦ sq_nonneg _)
      (continuous_radialDrift hα γ) (fun v hv hvr ↦ radialDrift_pos (by linarith) hγ hv hvr)
      (fun v hv ↦ radialDrift_neg (by linarith) hγ hv) (Real.rpow_pos_of_pos hγ _) ?_
    exact MapClusterPt.of_comp hθ.tendsto_atTop hv.mapClusterPt

/-- **Proposition 2.13** of the paper. -/
theorem proposition_2_13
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
    (γ r : ℝ) (γ_def : γ = (1 - β) / (1 - α)) (r_def : r = γ ^ (-1 / (1 - α))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Metric.infDist ((n : ℝ) ^ (-γ) • S n ω)
      ({0} ∪ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r})) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain rfl : S = walk X := funext₂ S_def
  obtain rfl := eq_driftField H_def H_zero
  obtain rfl : ℱ = fun n ↦ history X X_measurable n := funext ℱ_def
  have h1α : 0 < 1 - α := by linarith
  have hγ : 0 < γ := by
    rw [γ_def]
    exact div_pos (by linarith) h1α
  have hr0 : 0 < r := by
    rw [r_def]
    exact Real.rpow_pos_of_pos hγ _
  have hr : γ ^ (-(2 / (1 - α))) = r ^ 2 := by
    rw [r_def, ← Real.rpow_two, ← Real.rpow_mul hγ.le]
    congr 1
    ring
  have hsphere : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} = Metric.sphere 0 r := by
    ext x
    simp
  have h : NonlinearAssumption P (history X X_measurable) X α β Sig := ⟨posDef, drift, covariance⟩
  filter_upwards [h.ae_tendsto_norm_sq_rescaled hα (by linarith) hαβ below γ_def
    (momentAssumption mean moment)] with ω hω
  rw [hr, hsphere] at *
  change Tendsto (fun n : ℕ ↦ Metric.infDist (rescaled γ X n ω) _) atTop (𝓝 0)
  rcases hω with hω | hω
  · -- the limit is zero
    have h1 := hω.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_) h1
    rw [← dist_zero_right]
    exact Metric.infDist_le_dist_of_mem (Set.mem_union_left _ rfl)
  · -- the limit is `r`
    have h1 := hω.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr0.le] at h1
    have h2 := (h1.sub_const r).abs
    rw [sub_self, abs_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ h2
    filter_upwards [h1.eventually (lt_mem_nhds hr0)] with n hn
    refine le_trans (Metric.infDist_le_infDist_of_subset Set.subset_union_right ?_)
      (infDist_sphere_le hr0.le (norm_pos_iff.1 hn))
    exact NormedSpace.sphere_nonempty.2 hr0.le

/-! ### Section 3 -/

/-- **Lemma 3.1** of the paper. The factors `I + A/j` of `Φ(n) = ∏_{1 ≤ j < n} (I + A/j)` commute,
and the product is described by its recursion. -/
theorem lemma_3_1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (lmin lmax : ℝ)
    (lmin_def : IsLeast (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmin)
    (lmax_def : IsGreatest (Complex.re '' spectrum ℂ (A.map (algebraMap ℝ ℂ))) lmax)
    (lmin_pos : 0 < lmin) (lmax_lt : lmax < 1)
    (Φ : ℕ → Matrix (Fin d) (Fin d) ℝ) (Φ_one : Φ 1 = 1)
    (Φ_succ : ∀ n : ℕ, 1 ≤ n → Φ (n + 1) = (1 + (n : ℝ)⁻¹ • A) * Φ n) :
    -- the matrices `Φ(n)` are invertible
    (∀ n : ℕ, 1 ≤ n → IsUnit (Φ n)) ∧
    -- (50)
    (∃ Φ_inf : Matrix (Fin d) (Fin d) ℝ, IsUnit Φ_inf ∧ Commute A Φ_inf ∧ ∃ C : ℝ,
      ∀ n : ℕ, 1 ≤ n → ‖NormedSpace.exp (Real.log n • (-A)) * Φ n - Φ_inf‖ ≤ C / n) ∧
    -- (51)
    (∀ a : ℝ, lmax < a → ∃ C : ℝ, ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      ‖Φ n * (Φ k)⁻¹‖ ≤ C * ((n : ℝ) / k) ^ a) ∧
    (∀ b : ℝ, b < lmin → ∃ C : ℝ, ∀ n k : ℕ, 1 ≤ n → n ≤ k →
      ‖Φ n * (Φ k)⁻¹‖ ≤ C * ((k : ℝ) / n) ^ (-b)) ∧
    -- (52)
    ∃ C : ℝ, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ‖NormedSpace.exp (Real.log k • A) *
      NormedSpace.exp (Real.log n • (-A)) * Φ n * (Φ k)⁻¹ - 1‖ ≤ C * (1 / n + 1 / k) := by
  have hpos : ∀ z ∈ eigenvalues A, 0 < z.re := fun z hz ↦
    lmin_pos.trans_le (lmin_def.2 ⟨z, hz, rfl⟩)
  have hΦ : ∀ n : ℕ, 1 ≤ n → Φ n = Phi A n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp [Φ_one, Phi]
    | succ n hn ih => rw [Φ_succ n hn, ih, Phi]
  obtain ⟨Φ_inf, h1, h2, C, -, h3, h4⟩ := exists_Phi_limit hpos
  refine ⟨fun n hn ↦ ?_, ⟨Φ_inf, h1, h2, C, fun n hn ↦ ?_⟩, fun a ha ↦ ?_, fun b hb ↦ ?_, C,
    fun n k hn hk ↦ ?_⟩
  · rw [hΦ n hn]
    exact isUnit_Phi hpos n
  · rw [hΦ n hn]
    exact h3 n hn
  · obtain ⟨C, -, hC⟩ := exists_norm_Phi_mul_inv_le hpos (a := a) fun z hz ↦
      (lmax_def.2 ⟨z, hz, rfl⟩).trans_lt ha
    refine ⟨C, fun k n hk hkn ↦ ?_⟩
    rw [hΦ n (hk.trans hkn), hΦ k hk]
    exact hC k n hk hkn
  · obtain ⟨C, -, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge hpos (b := b) fun z hz ↦
      hb.trans_le (lmin_def.2 ⟨z, hz, rfl⟩)
    refine ⟨C, fun n k hn hnk ↦ ?_⟩
    rw [hΦ n hn, hΦ k (hn.trans hnk)]
    exact hC n k hn hnk
  · rw [hΦ n hn, hΦ k hk]
    exact h4 n k hn hk

/-- **Lemma 3.2** of the paper. The matrix with the entries `𝔼[U_(k+1),i U_(k+1),j | ℱ_k]` is the
conditional covariance matrix `𝔼[U_(k+1) U_(k+1)ᵀ | ℱ_k]`. -/
theorem lemma_3_2 {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (ℱ : Filtration ℕ 𝒜) (U : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (U_measurable : ∀ k ≥ 1, Measurable[ℱ k] (U k)) (U_condExp : ∀ k, P[U (k + 1) | ℱ k] =ᵐ[P] 0)
    -- (56)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ k ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖U k ω‖ ^ p) ∂P) < ∞)
    -- (60)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posDef : Sig.PosDef)
    (covariance : Tendsto (fun k ↦ ∫⁻ ω, ‖(of fun i j ↦
      (P[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) - Sig‖ₑ ∂P) atTop (𝓝 0))
    -- the weights
    (B : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (B_summable : ∀ n ≥ 3, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2)
    (B_sup : Tendsto (fun n ↦ ⨆ k, ‖B n (k + 1)‖) atTop (𝓝 0))
    (Sig₀ : Matrix (Fin d) (Fin d) ℝ)
    (B_covariance : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1))ᵀ) atTop (𝓝 Sig₀)) :
    -- the series `T_n = ∑_{k ≥ 1} B_(n,k) U_k` converge in `L²`, and `T_n → N(0, Sig₀)`
    ∃ T : ℕ → Ω → EuclideanSpace ℝ (Fin d),
      (∀ n ≥ 3, MemLp (T n) 2 P ∧ Tendsto (fun K ↦ ∫ ω,
        ‖∑ k ∈ Finset.Icc 1 K, toEuclideanLin (B n k) (U k ω) - T n ω‖ ^ 2 ∂P) atTop (𝓝 0)) ∧
      TendstoInDistribution T atTop id (fun _ ↦ P) (multivariateGaussian 0 Sig₀) := by
  -- the noise with `U 0 = 0`
  set U' : ℕ → Ω → Vec d := fun k ↦ if k = 0 then 0 else U k with hU'
  have hU'1 : ∀ k, U' (k + 1) = U (k + 1) := fun k ↦ by simp [hU']
  have hU'm : ∀ k, Measurable[ℱ k] (U' k) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [hU', if_true]
      exact measurable_const
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [hU'1]
      exact U_measurable _ hk
  have hnoise : IsNoise P ℱ U' Sig := by
    refine ⟨hU'm, fun k ↦ by rw [hU'1]; exact U_condExp k, ?_, fun i j ↦ ?_⟩
    · obtain ⟨p, hp, hlt⟩ := moment
      refine ⟨p, hp, (⨆ k ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖U k ω‖ ^ p) ∂P).toReal,
        ENNReal.toReal_nonneg, fun k ↦ ?_⟩
      have h1 : ∫⁻ ω, ENNReal.ofReal (‖U' k ω‖ ^ p) ∂P ≤
          ⨆ k ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖U k ω‖ ^ p) ∂P := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hU', Real.zero_rpow (by linarith : p ≠ 0)]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [hU'1]
          exact le_iSup₂_of_le (j + 1) hk le_rfl
      have h2 : AEStronglyMeasurable (fun ω ↦ ‖U' k ω‖ ^ p) P :=
        (((hU'm k).mono (ℱ.le k) le_rfl).norm.pow_const p).aestronglyMeasurable
      have h3 : 0 ≤ᵐ[P] fun ω ↦ ‖U' k ω‖ ^ p := ae_of_all _ fun _ ↦ by positivity
      refine ⟨⟨h2, (hasFiniteIntegral_iff_ofReal h3).2 (h1.trans_lt hlt)⟩, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae h3 h2]
      exact ENNReal.toReal_mono hlt.ne h1
    · -- the convergence of the entries follows from that of the matrices
      have h1 : Tendsto (fun k ↦ (∫⁻ ω, ‖(of fun i j ↦
          (P[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) - Sig‖ₑ ∂P).toReal) atTop (𝓝 0) := by
        have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp covariance
        rwa [ENNReal.toReal_zero] at h2
      have hfin : ∀ᶠ k in atTop, ∫⁻ ω, ‖(of fun i j ↦
          (P[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) - Sig‖ₑ ∂P ≠ ∞ :=
        (covariance.eventually (gt_mem_nhds one_pos)).mono fun k hk ↦
          (hk.trans ENNReal.one_lt_top).ne
      refine squeeze_zero' (Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_ h1
      filter_upwards [hfin] with k hk
      simp only [hU'1]
      have h2 : AEStronglyMeasurable (fun ω ↦
          |(P[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω - Sig i j|) P :=
        (integrable_condExp.sub (integrable_const (Sig i j))).abs.aestronglyMeasurable
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) h2]
      refine ENNReal.toReal_mono hk (lintegral_mono fun ω ↦ ?_)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      exact abs_entry_le_norm ((of fun i j ↦
        (P[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) - Sig) i j
  -- the weights with `B n = 0` for `n < 3`
  set B' : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ if 3 ≤ n then B n else 0 with hB'
  have hB'1 : ∀ n ≥ 3, B' n = B n := fun n hn ↦ if_pos hn
  have hev : ∀ᶠ n in atTop, B n = B' n :=
    (eventually_ge_atTop 3).mono fun n hn ↦ (hB'1 n hn).symm
  obtain ⟨T, hT1, hT2, -, hT3⟩ := hnoise.exists_tendstoInDistribution_tsum posDef (B := B')
    (S := Sig₀) (fun n ↦ by
      by_cases hn : 3 ≤ n
      · rw [hB'1 n hn]
        exact B_summable n hn
      · simp [hB', hn])
    (B_sup.congr' (hev.mono fun n hn ↦ by rw [hn]))
    (B_covariance.congr' (hev.mono fun n hn ↦ by rw [hn]))
  refine ⟨T, fun n hn ↦ ⟨hT1 n, (hT2 n).congr fun K ↦ ?_⟩, hT3⟩
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h1 : ∑ k ∈ Finset.Icc 1 K, RWSD.mulVec (B' n k) (U' k ω) =
      ∑ k ∈ Finset.Icc 1 K, toEuclideanLin (B n k) (U k ω) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
    rw [hU'1, hB'1 n hn]
    rfl
  simp only [h1]

/-! ### The appendices -/

/-- **Proposition A.2** of the paper. -/
theorem proposition_A_2 {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (ℱ : Filtration ℕ 𝒜)
    (G F ε r : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (υ c : ℕ → ℝ)
    (G_measurable : ∀ n ≥ 1, Measurable[ℱ n] (G n)) (F_measurable : ∀ n ≥ 1, Measurable[ℱ n] (F n))
    (ε_measurable : ∀ n ≥ 1, Measurable[ℱ n] (ε n)) (r_measurable : ∀ n ≥ 1, Measurable[ℱ n] (r n))
    (υ_nonneg : ∀ n, 0 ≤ υ n) (c_nonneg : ∀ n, 0 ≤ c n)
    -- (94)
    (recursion : ∀ n ≥ 1, ∀ᵐ ω ∂P, G (n + 1) ω - G n ω =
      υ (n + 1) • F n ω + c (n + 1) • (ε (n + 1) ω + r (n + 1) ω))
    -- (95)
    (c_summable : Summable fun k ↦ c k ^ 2) (c_pos : ∀ n ≥ 1, 0 < ∑' k, c (n + 1 + k) ^ 2)
    (c_sup : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n + 1,
      (k : ℝ) * c k ^ 2 ≤ C * ∑ j ∈ Finset.Icc (n + 1) (2 * n), c j ^ 2)
    -- (96)
    (ε_condExp : ∀ n ≥ 1, P[ε (n + 1) | ℱ n] =ᵐ[P] 0)
    (moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ENNReal.ofReal (‖ε n ω‖ ^ p) ∂P) < ∞)
    -- the event `Γ`
    (Γ : Set Ω) (hΓ : MeasurableSet[⨆ n, ℱ n] Γ) (ρ C₁ C₂ : ℝ) (hρ : 0 < ρ) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂)
    (r_summable : ∀ᵐ ω ∂P, ω ∈ Γ → Summable fun k ↦ ‖r (k + 1) ω‖ ^ 2)
    -- (97)
    (drift : ∀ᵐ ω ∂P, ω ∈ Γ → ∀ᶠ n in atTop,
      (‖G n ω‖ < 2 * ρ → 0 ≤ ⟪G n ω, F n ω⟫) ∧ υ (n + 1) * ‖F n ω‖ < ρ)
    -- (98)
    (variance : ∀ᵐ ω ∂P, ω ∈ Γ → ∀ᶠ n in atTop, C₁ ≤ (P[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ∧
      (P[fun ω ↦ ‖ε (n + 1) ω‖ ^ 2 | ℱ n]) ω ≤ C₂) :
    P (Γ ∩ {ω | Tendsto (fun n ↦ G n ω) atTop (𝓝 0)}) = 0 := by
  -- the processes with the value `0` at the time `0`
  set z : (ℕ → Ω → Vec d) → ℕ → Ω → Vec d := fun f n ↦ if n = 0 then 0 else f n with hz
  have hz1 : ∀ f : ℕ → Ω → Vec d, ∀ n ≥ 1, z f n = f n := fun f n hn ↦
    if_neg (Nat.one_le_iff_ne_zero.1 hn)
  have hz2 : ∀ f : ℕ → Ω → Vec d, (∀ n ≥ 1, Measurable[ℱ n] (f n)) → Adapted ℱ (z f) :=
    fun f hf n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [hz, if_true]
        exact measurable_const
      · rw [hz1 f n hn]
        exact hf n hn
  obtain ⟨p, hp, hlt⟩ := moment
  have h := measure_inter_tendsto_zero_eq_zero (μ := P) (hz2 G G_measurable) (hz2 F F_measurable)
    (hz2 ε ε_measurable) (hz2 r r_measurable) υ_nonneg c_nonneg (fun n hn ↦ ?_) c_summable c_pos
    c_sup (fun n hn ↦ ?_) ⟨p, hp, ?_⟩ hΓ hρ hC₁ (C₂ := C₂) ?_ ?_ ?_
  · convert h using 4
    ext ω
    refine tendsto_congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hz1 G n hn]
  · rw [hz1 G n hn, hz1 G (n + 1) (by omega), hz1 F n hn, hz1 ε (n + 1) (by omega),
      hz1 r (n + 1) (by omega)]
    exact recursion n hn
  · rw [hz1 ε (n + 1) (by omega)]
    exact ε_condExp n hn
  · refine lt_of_le_of_lt (iSup₂_mono fun n hn ↦ ?_) hlt
    refine lintegral_mono fun ω ↦ ?_
    rw [hz1 ε n hn, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
  · filter_upwards [r_summable] with ω hω hωΓ
    refine (summable_nat_add_iff 1).1 ((hω hωΓ).congr fun k ↦ ?_)
    rw [hz1 r (k + 1) (by omega)]
  · filter_upwards [drift] with ω hω hωΓ
    filter_upwards [hω hωΓ, eventually_ge_atTop 1] with n h1 hn
    rw [hz1 G n hn, hz1 F n hn]
    exact h1
  · filter_upwards [variance] with ω hω hωΓ
    filter_upwards [hω hωΓ] with n h1
    rw [hz1 ε (n + 1) (by omega)]
    exact h1

/-- **Proposition B.1** of the paper. The conditions are stated for the entries of the matrices. The
variables of a martingale difference array are assumed to be square integrable. -/
theorem proposition_B_1 {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (k : ℕ → ℕ) (ℱ : ℕ → Filtration ℕ 𝒜)
    (X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (X_measurable : ∀ n, ∀ i ∈ Finset.Icc 1 (k n), Measurable[ℱ n i] (X n i))
    (X_memLp : ∀ n, ∀ i ∈ Finset.Icc 1 (k n), MemLp (X n i) 2 P)
    (X_condExp : ∀ n, ∀ i ∈ Finset.Icc 1 (k n), P[X n i | ℱ n (i - 1)] =ᵐ[P] 0)
    (lindeberg : ∀ ε > 0, ∀ a b, TendstoInMeasure P (fun n ω ↦ ∑ i ∈ Finset.Icc 1 (k n),
      (P[{ω | ε < ‖X n i ω‖}.indicator (fun ω ↦ X n i ω a * X n i ω b) | ℱ n (i - 1)]) ω)
      atTop (fun _ ↦ 0))
    (Sig : Matrix (Fin d) (Fin d) ℝ) (posSemidef : Sig.PosSemidef)
    (covariance : ∀ a b, TendstoInMeasure P (fun n ω ↦ ∑ i ∈ Finset.Icc 1 (k n),
      (P[fun ω ↦ X n i ω a * X n i ω b | ℱ n (i - 1)]) ω) atTop (fun _ ↦ Sig a b)) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.Icc 1 (k n), X n i ω) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 Sig) := by
  -- the array with the indices `0, …, k_n - 1` that vanishes for the other indices
  set x : ℕ → ℕ → Ω → Vec d := fun n i ↦ if i < k n then X n (i + 1) else 0 with hx
  have hx1 : ∀ n, ∀ i ∈ Finset.range (k n), x n i = X n (i + 1) := fun n i hi ↦
    if_pos (Finset.mem_range.1 hi)
  have hx2 : ∀ n i, ¬i < k n → x n i = 0 := fun n i hi ↦ if_neg hi
  have hmem : ∀ {n i}, i < k n → i + 1 ∈ Finset.Icc 1 (k n) := fun hi ↦
    Finset.mem_Icc.2 ⟨by omega, hi⟩
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ),
      ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := fun f n ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1]
    rfl
  have h := tendstoInDistribution_sum_martingaleDiff (μ := P) (𝓕 := ℱ) (x := x) (k := k)
    (fun n i ↦ ?_) (fun n i ↦ ?_) (fun n i ↦ ?_) posSemidef (fun ε hε a b ↦ ?_) fun a b ↦ ?_
  · convert h using 3 with n ω
    rw [hsum (fun i ↦ X n i ω)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hx1 n i hi]
  · by_cases hi : i < k n
    · rw [hx1 n i (Finset.mem_range.2 hi)]
      exact X_measurable n _ (hmem hi)
    · rw [hx2 n i hi]
      exact measurable_const
  · by_cases hi : i < k n
    · rw [hx1 n i (Finset.mem_range.2 hi)]
      exact X_memLp n _ (hmem hi)
    · rw [hx2 n i hi]
      exact MemLp.zero
  · by_cases hi : i < k n
    · rw [hx1 n i (Finset.mem_range.2 hi)]
      exact X_condExp n _ (hmem hi)
    · rw [hx2 n i hi, condExp_zero]
  · refine (lindeberg ε hε a b).congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_
    rw [hsum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hx1 n i hi, Nat.add_sub_cancel]
  · refine (covariance a b).congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_
    rw [hsum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hx1 n i hi, Nat.add_sub_cancel]

/-- **Corollary B.2** of the paper. Here `root n` is the matrix `Λ_n^(-1/2)`, that is, the positive
semidefinite matrix whose square is the inverse of the covariance matrix `Λ_n = 𝔼[M_n M_nᵀ]`. The
conditions are stated for the entries of the matrices. -/
theorem corollary_B_2 {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (ℱ : Filtration ℕ 𝒜)
    -- the martingale `M_n` with `M_0 = 0` and its differences `Δ_k = M_k - M_(k-1)`
    (M : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M_measurable : ∀ n, Measurable[ℱ n] (M n))
    (M_memLp : ∀ n, MemLp (M n) 2 P) (M_condExp : ∀ n, P[M (n + 1) | ℱ n] =ᵐ[P] M n)
    (M_zero : ∀ ω, M 0 ω = 0)
    (Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Δ_def : ∀ k ≥ 1, ∀ ω, Δ k ω = M k ω - M (k - 1) ω)
    -- the covariance matrices, their smallest eigenvalues, and `root n = Λ_n^(-1/2)`
    (Λ : ℕ → Matrix (Fin d) (Fin d) ℝ) (Λ_def : ∀ n i j, Λ n i j = ∫ ω, M n ω i * M n ω j ∂P)
    (lmin : ℕ → ℝ) (lmin_def : ∀ n, IsLeast (spectrum ℝ (Λ n)) (lmin n))
    (lmin_tendsto : Tendsto lmin atTop atTop) (posDef : ∀ᶠ n in atTop, (Λ n).PosDef)
    (root : ℕ → Matrix (Fin d) (Fin d) ℝ) (root_posSemidef : ∀ᶠ n in atTop, (root n).PosSemidef)
    (root_sq : ∀ᶠ n in atTop, root n * root n = (Λ n)⁻¹)
    (lindeberg : ∀ ε > 0, ∀ a b, TendstoInMeasure P (fun n ω ↦ (root n *
      (of fun i j ↦ ∑ k ∈ Finset.Icc 1 n, (P[{ω | ε < ‖toEuclideanLin (root n) (Δ k ω)‖}.indicator
        (fun ω ↦ Δ k ω i * Δ k ω j) | ℱ (k - 1)]) ω) * root n) a b) atTop (fun _ ↦ 0))
    (covariance : ∀ a b, TendstoInMeasure P (fun n ω ↦ (root n *
      (of fun i j ↦ ∑ k ∈ Finset.Icc 1 n, (P[fun ω ↦ Δ k ω i * Δ k ω j | ℱ (k - 1)]) ω) *
        root n) a b) atTop (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) a b)) :
    TendstoInDistribution (fun n ω ↦ toEuclideanLin (root n) (M n ω)) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 1) := by
  -- the differences with the value `0` at the time `0`
  set D : ℕ → Ω → Vec d := fun k ↦ if k = 0 then 0 else Δ k with hD
  have hD1 : ∀ k, D (k + 1) = fun ω ↦ M (k + 1) ω - M k ω := fun k ↦ by
    funext ω
    simp [hD, Δ_def (k + 1) (by omega)]
  have hD2 : ∀ k, D (k + 1) = Δ (k + 1) := fun k ↦ by simp [hD]
  have h : IsMartingaleDiff P ℱ D := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k with
      | zero => exact measurable_const
      | succ k =>
        rw [hD1]
        exact (M_measurable (k + 1)).sub ((M_measurable k).mono (ℱ.mono k.le_succ) le_rfl)
    · cases k with
      | zero => exact MemLp.zero
      | succ k =>
        rw [hD1]
        exact (M_memLp (k + 1)).sub (M_memLp k)
    · have h1 : P[M k | ℱ k] = M k := condExp_of_stronglyMeasurable (ℱ.le k)
        (M_measurable k).stronglyMeasurable ((M_memLp k).integrable one_le_two)
      rw [show D (k + 1) = M (k + 1) - M k from hD1 k]
      filter_upwards [condExp_sub ((M_memLp (k + 1)).integrable one_le_two)
        ((M_memLp k).integrable one_le_two) (ℱ k), M_condExp k] with ω h2 h3
      rw [h2, Pi.sub_apply, h1, h3, sub_self, Pi.zero_apply]
  have hsum : ∀ n ω, ∑ k ∈ Finset.Icc 1 n, D k ω = M n ω := fun n ω ↦ by
    induction n with
    | zero => simp [M_zero]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, hD1]
      exact add_sub_cancel (M n ω) (M (n + 1) ω)
  have hT : ∀ᶠ n in atTop, (root n)ᵀ = root n := root_posSemidef.mono fun n hn ↦ by
    have h1 := hn.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have hIcc : ∀ (f : ℕ → ℝ) (n : ℕ), ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) :=
    fun f n ↦ sum_Icc_one_eq_sum_range f n
  have h1 := h.tendstoInDistribution_mulVec_sum (R := root) (fun ε hε a c ↦ ?_) fun a c ↦ ?_
  · simp only [hsum] at h1
    exact h1
  · refine (lindeberg ε hε a c).congr' (hT.mono fun n hn ↦ ae_of_all _ fun ω ↦ ?_) .rfl
    simp only [hIcc, Nat.add_sub_cancel, hD2, hn]
    rfl
  · refine (covariance a c).congr' (hT.mono fun n hn ↦ ae_of_all _ fun ω ↦ ?_) .rfl
    simp only [hIcc, Nat.add_sub_cancel, hD2, hn]

/-- **Proposition C.1** of the paper (Robbins and Siegmund). The variables are not assumed to be
integrable. Therefore `𝔼[X_(n+1) | ℱ_n]` is the conditional expectation of a random variable with
values in `[0, ∞]`, and the inequality `𝔼[X_(n+1) | ℱ_n] ≤ (1 + α_n) X_n + β_n - Y_n` is written
without a difference. -/
theorem proposition_C_1 {Ω : Type*} {𝒜 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ 𝒜) (X Y α β : ℕ → Ω → ℝ)
    (X_measurable : ∀ n, Measurable[ℱ n] (X n)) (Y_measurable : ∀ n, Measurable[ℱ n] (Y n))
    (α_measurable : ∀ n, Measurable[ℱ n] (α n)) (β_measurable : ∀ n, Measurable[ℱ n] (β n))
    (X_nonneg : ∀ n ω, 0 ≤ X n ω) (Y_nonneg : ∀ n ω, 0 ≤ Y n ω) (α_nonneg : ∀ n ω, 0 ≤ α n ω)
    (β_nonneg : ∀ n ω, 0 ≤ β n ω)
    (recursion : ∀ n, ∀ᵐ ω ∂P,
      (P⁻[fun ω ↦ ENNReal.ofReal (X (n + 1) ω) | ℱ n]) ω + ENNReal.ofReal (Y n ω) ≤
        ENNReal.ofReal ((1 + α n ω) * X n ω + β n ω)) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ α n ω) ∧ Summable (fun n ↦ β n ω) →
      (∃ x : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 x)) ∧ Summable fun n ↦ Y n ω := by
  filter_upwards [robbins_siegmund_condLExp X_measurable α_measurable β_measurable Y_measurable
    X_nonneg α_nonneg β_nonneg Y_nonneg recursion] with ω hω h
  exact hω h.1 h.2

/-- **Theorem D.3** of the paper: exponential ergodicity in discrete time for a Markov kernel `Pr`
on `ℝ^d`. The integral of `f` with respect to `(Pr ^ n) x` is the value at `x` of the `n`-th iterate
of `f`. The last estimate is stated for every number `L` with `|f - π(f)| ≤ L (1 + V)`; the smallest
one is the norm `‖f - π(f)‖_(1+V)`. -/
theorem theorem_D_3 {d : ℕ}
    (Pr : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel Pr]
    -- the drift condition
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (V_measurable : Measurable V) (V_nonneg : ∀ x, 0 ≤ V x)
    (K γ : ℝ) (hK : 0 ≤ K) (hγ : 0 < γ) (hγ1 : γ < 1)
    (drift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(Pr x) ≤ ENNReal.ofReal (γ * V x + K))
    -- the minorisation condition
    (R : ℝ) (hR : 2 * K * (1 - γ)⁻¹ < R) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsProbabilityMeasure ν)
    (minorisation : ∀ x, V x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ Pr x A) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ Pr ∘ₘ π = π ∧
      (∀ π' : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π' →
        Pr ∘ₘ π' = π' → π' = π) ∧
      -- the functions `f` below are integrable with respect to `π`
      Integrable V π ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C * (1 + V x)) →
          ∀ L : ℝ, (∀ x, |f x - ∫ y, f y ∂π| ≤ L * (1 + V x)) →
            ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
              |∫ y, f y ∂((Pr ^ n) x) - ∫ y, f y ∂π| ≤ M * q ^ n * L * (1 + V x) := by
  obtain ⟨π, hπ, hinv, huniq, hVπ, M, q, hM, hq, hq1, herg⟩ :=
    exists_invariant_of_drift_of_minorisation Pr V_measurable V_nonneg hγ.le hγ1 hK drift
      (R := R) (by rwa [div_eq_mul_inv]) ⟨α, ν, hα, hν, minorisation⟩
  refine ⟨π, hπ, hinv, fun π' h1 h2 ↦ huniq π' h1 h2, hVπ, M, q, hM, hq, hq1,
    fun f hf ⟨C, hC⟩ L hL n x ↦ ?_⟩
  -- `f` is integrable
  have hint : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ → Integrable V μ →
      Integrable f μ := fun μ hμ hV ↦
    (((integrable_const 1).add hV).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  have hPk : IsMarkovKernel (Pr ^ n) := by
    induction n with
    | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (Vec d) (Vec d)))
    | succ n ih =>
      rw [pow_succ]
      exact inferInstanceAs (IsMarkovKernel ((Pr ^ n) ∘ₖ Pr))
  have hPn : IsProbabilityMeasure ((Pr ^ n) x) := hPk.isProbabilityMeasure x
  have hVn : Integrable V ((Pr ^ n) x) :=
    (lintegral_ofReal_ne_top_iff_integrable V_measurable.aestronglyMeasurable
      (ae_of_all _ V_nonneg)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Harris.lintegral_ofReal_pow_le Pr V_measurable V_nonneg hγ.le hγ1 hK drift n x))
  have hfn := hint _ hPn hVn
  have h1V : 0 < 1 + V x := by linarith [V_nonneg x]
  have hL0 : 0 ≤ L := by
    by_contra hcon
    have h1 := (abs_nonneg _).trans (hL x)
    nlinarith
  have hsub : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ → Integrable f μ →
      ∫ y, (f y - ∫ z, f z ∂π) ∂μ = ∫ y, f y ∂μ - ∫ z, f z ∂π := fun μ hμ hi ↦ by
    rw [integral_sub hi (integrable_const _)]
    simp
  rcases hL0.eq_or_lt with h0 | h0
  · -- `f` is constant
    have h1 : ∀ y, f y = ∫ z, f z ∂π := fun y ↦ by
      have h2 := hL y
      rw [← h0, zero_mul] at h2
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))
    have h2 : ∫ y, f y ∂((Pr ^ n) x) = ∫ z, f z ∂π := by
      rw [integral_congr_ae (ae_of_all _ h1)]
      simp
    rw [h2, sub_self, abs_zero, ← h0]
    simp
  · -- the function `(f - π(f)) / L`
    have h1 := herg (fun y ↦ L⁻¹ * (f y - ∫ z, f z ∂π)) ((hf.sub_const _).const_mul _)
      (fun y ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
        exact hL y) n x
    rw [integral_const_mul, integral_const_mul, hsub _ hPn hfn, hsub π hπ (hint π hπ hVπ),
      sub_self, mul_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0] at h1
    linarith

end StatementCheck
