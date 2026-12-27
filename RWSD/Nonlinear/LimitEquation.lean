module

public import RWSD.Nonlinear.Critical.DiffusionApproximation
public import RWSD.SDE.Ergodicity
public import RWSD.SDE.GaussianScheme
public import RWSD.SDE.InitialLaw
public import RWSD.SDE.StationaryDensity
public import RWSD.SDE.UniquenessInLaw

/-! # The limiting equation on the critical line

This file contains Lemma 2.2 of the manuscript. Let `0 < α < 1`, and let `Sig` be positive definite.
The equation

`dX_t = (-X_t/2 + H(X_t)) dt + Sig^(1/2) dB_t`

has a weak solution on `[0, ∞)` for every initial law, and the law of the solution is unique. The
transition semigroup has exactly one stationary distribution `π`, and it converges to `π`
exponentially fast.

The existence follows from the first part of the proof of Lemma 2.7, which does not use Lemma 2.2,
for a scheme with Gaussian noise whose starting points have the given law. The exponential
ergodicity is Harris' theorem with the Lyapunov function `‖x‖²`. For `d = 1` the density of `π` is
computed at the end. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace RWSD

variable {d : ℕ}

/-! ### Existence and uniqueness in law -/

/-- For every initial law the limiting equation has a weak solution. -/
theorem hasWeakSolution_limitDrift [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (ν : Measure (Vec d))
    (_ : IsProbabilityMeasure ν) : HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν := by
  refine HasWeakSolution.of_integrable_sq (fun ν hν hν2 ↦ ?_) ν
  obtain ⟨Ω, mΩ, P, 𝓕, G, U, hP, hG, hν'⟩ := exists_diffusionScheme_gaussian hα hα1 hSig ν hν2
  have hGm : ∀ n, Measurable (G n n) := fun n ↦
    (hG.measurable n n le_rfl).mono ((𝓕 n).le n) le_rfl
  have h1 : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (id k) (id k) ω) ∂P) atTop
      (𝓝 (∫ x, f x ∂ν)) := fun f ↦ by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [← hν' k, integral_map (hGm k).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  exact hG.hasWeakSolution hα hα1 hSig tendsto_id h1

/-- **Lemma 2.2**, uniqueness: two weak solutions of the limiting equation with the same initial law
have the same law on the product space of all functions from `[0, ∞)` to `ℝ^d`. The solutions may
live on different probability spaces. -/
theorem IsWeakSolution.map_eq_of_limitDrift [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {X B : ℝ≥0 → Ω → Vec d} {X' B' : ℝ≥0 → Ω' → Vec d}
    (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    (h' : IsWeakSolution P' ℱ' (limitDrift α) (sqrtMatrix Sig) X' B')
    (h0 : P.map (X 0) = P'.map (X' 0)) :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ X' t ω) :=
  h.map_eq_of_map_zero_eq hα hα1 hSig (hasWeakSolution_limitDrift hα hα1 hSig) h' h0

/-! ### The semigroup and the stationary distribution -/

/-- **Lemma 2.2**, exponential ergodicity. There are Markov kernels `Q_t`, `t ≥ 0`, with
`Q_{s+t} = Q_s Q_t` such that `X_{s+t}` has the law `ν Q_t` if `X` is a weak solution of the
limiting equation and `X_s` has the law `ν`. There are exactly one stationary distribution `π` and
constants `C > 0` and `λ > 0` such that `|Q_t f(x) - π f| ≤ C e^(-λt) (1 + ‖x‖²) K` for all `t ≥ 0`,
all `x` and all measurable functions `f` with `|f| ≤ K`. -/
theorem exists_semigroup_limitDrift [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) :
    ∃ Q : ℝ≥0 → Kernel (Vec d) (Vec d), (∀ t, IsMarkovKernel (Q t)) ∧
      (∀ s t, Q (s + t) = Q t ∘ₖ Q s) ∧
      (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (X B : ℝ≥0 → Ω → Vec d), IsProbabilityMeasure P →
          IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B →
            ∀ s t, P.map (X (s + t)) = Q t ∘ₘ P.map (X s)) ∧
      ∃ π : Measure (Vec d), IsProbabilityMeasure π ∧
        IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π ∧
        (∀ π' : Measure (Vec d), IsProbabilityMeasure π' →
          IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π' → π' = π) ∧
        ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ ∀ (t : ℝ≥0) (x : Vec d) (f : Vec d → ℝ), Measurable f →
          ∀ K : ℝ, (∀ y, |f y| ≤ K) →
            |∫ y, f y ∂(Q t x) - ∫ y, f y ∂π| ≤ C * Real.exp (-(lam * t)) * (1 + ‖x‖ ^ 2) * K := by
  have hex := hasWeakSolution_limitDrift (d := d) hα hα1 hSig
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 hSig hex
  obtain ⟨π, hπ, hinv, huniq, -, C, lam, hC, hlam, herg⟩ := hQ.exists_invariant hα hα1 hSig hex
  exact ⟨Q, hQ.isMarkovKernel, hQ.add_eq_comp hα hα1 hSig hex,
    fun Ω mΩ P ℱ X B _ hX s t ↦ hQ.map_add_eq hα hα1 hSig hX s t, π, hπ,
    (hQ.isStationaryDistribution_iff hα hα1 hSig hex π).2 hinv, fun π' hπ' hs ↦ huniq π' hπ'
      ((hQ.isStationaryDistribution_iff hα hα1 hSig hex π').1 hs 1), C, lam, hC, hlam, herg⟩

/-- If a weak solution of the limiting equation has the same law `π` at all times, then `π` is a
stationary distribution. In the definition of a stationary distribution the probability space is of
the type `Type`, and here it is arbitrary. Hence this is no restriction. -/
theorem IsWeakSolution.isStationaryDistribution_limitDrift [NeZero d] {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X B : ℝ≥0 → Ω → Vec d} (h : IsWeakSolution P ℱ (limitDrift α) (sqrtMatrix Sig) X B)
    {π : Measure (Vec d)} (hπ : ∀ t, P.map (X t) = π) :
    IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π := by
  have hex := hasWeakSolution_limitDrift (d := d) hα hα1 hSig
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 hSig hex
  have hprob : IsProbabilityMeasure π := by
    rw [← hπ 0]
    exact Measure.isProbabilityMeasure_map ((h.measurable 0).mono (ℱ.le 0) le_rfl).aemeasurable
  refine (hQ.isStationaryDistribution_iff hα hα1 hSig hex π).2 fun t ↦ ?_
  have h1 := hQ.map_add_eq hα hα1 hSig h 0 t
  rw [hπ, hπ] at h1
  exact h1.symm

/-! ### The density in dimension one -/

/-- **Theorem 1.1(b), dimension one.** For `d = 1` the stationary distribution has the density
`p(x) = C exp(-Sig⁻¹ (x²/2 - 2/(α+1) |x|^(α+1)))` with a normalising constant `C`. -/
theorem IsStationaryDistribution.map_eq_withDensity_of_isProbabilityMeasure {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (hπ : IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π) :
    π.map (fun x ↦ x 0) = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((∫ y : ℝ, Real.exp (-((Sig 0 0)⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1)))))⁻¹ *
        Real.exp (-((Sig 0 0)⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1))))) := by
  have hex := hasWeakSolution_limitDrift (d := 1) hα hα1 hSig
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 hSig hex
  obtain ⟨π₀, hπ₀, -, huniq, hπ₀2, -⟩ := hQ.exists_invariant hα hα1 hSig hex
  have h1 : π = π₀ := huniq π inferInstance
    ((hQ.isStationaryDistribution_iff hα hα1 hSig hex π).1 hπ 1)
  exact (hπ.map_eq_withDensity hα hα1 hSig (h1 ▸ hπ₀2)).2

end RWSD
