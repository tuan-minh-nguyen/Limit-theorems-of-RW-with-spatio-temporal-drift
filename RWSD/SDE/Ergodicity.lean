module

public import RWSD.SDE.Harris
public import RWSD.SDE.Semigroup
public import RWSD.SDE.SemigroupLimit
public import Mathlib.Probability.Kernel.Invariance

/-! # Exponential ergodicity of the limiting equation

Let `Q` be the transition semigroup of the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with the
drift `F(x) = -x/2 + H(x)`.

* `IsLimitSemigroup.exists_invariant`: there is exactly one probability measure `π` which is
  invariant for the semigroup, it has a finite second moment, and
  `|Q_t f(x) - π f| ≤ C e^(-λt) (1 + ‖x‖²) K` for every measurable function `f` with `|f| ≤ K`.
* `IsLimitSemigroup.isStationaryDistribution_iff`: a probability measure is a stationary
  distribution of the equation if and only if it is invariant for the semigroup.

For the proof we apply Harris' theorem with the Lyapunov function `‖x‖²` to the kernel `Q_1`, that
is, to the chain `X_0, X_1, X_2, …`. The kernels `Q_t` commute with `Q_1`. Hence `π Q_t` is
invariant for `Q_1` if `π` is, and `π Q_t = π` by uniqueness. The estimate for real times
`t = n + r` follows from the estimate for the integer times `n`, applied to the function `Q_r f`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RWSD

variable {d : ℕ}

/-! ### The chain at integer times -/

/-- Harris' theorem for the kernel `Q_1` with the Lyapunov function `‖x‖²`: the kernel `Q_1` has
exactly one invariant probability measure `π`, the second moment of `π` is finite, and `Q_1^n f`
converges to `π f` geometrically fast, uniformly over all measurable `f` with `|f| ≤ 1 + ‖x‖²`. -/
theorem IsLimitSemigroup.exists_invariant_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
    (hQ : IsLimitSemigroup α Sig Q) :
    ∃ π : Measure (Vec d), IsProbabilityMeasure π ∧ Kernel.Invariant (Q 1) π ∧
      (∀ π' : Measure (Vec d), IsProbabilityMeasure π' → Kernel.Invariant (Q 1) π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
        ∀ f : Vec d → ℝ, Measurable f → (∀ x, |f x| ≤ 1 + ‖x‖ ^ 2) → ∀ (n : ℕ) (x : Vec d),
          |∫ y, f y ∂((Q 1 ^ n) x) - ∫ y, f y ∂π| ≤ M * q ^ n * (1 + ‖x‖ ^ 2) := by
  have := hQ.isMarkovKernel 1
  obtain ⟨c, hc, K, hK, hdrift⟩ := hQ.exists_lintegral_norm_sq_le hα hα1 hSig
  obtain ⟨κ, hκ, hsmall⟩ := hQ.exists_small hα hα1 hSig (2 * K / (1 - Real.exp (-c)) + 1)
  exact exists_invariant_of_drift_of_small (Q 1) (V := fun x ↦ ‖x‖ ^ 2) (by fun_prop)
    (fun x ↦ by positivity) (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) hK
    (fun x ↦ by simpa using hdrift 1 one_pos x) (lt_add_one _) hκ hsmall

/-- If `π` is the only invariant probability measure of `Q_1`, then `π` is invariant for the whole
semigroup. -/
theorem IsLimitSemigroup.invariant_of_forall_eq [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q) {π : Measure (Vec d)}
    [IsProbabilityMeasure π] (hπ : Kernel.Invariant (Q 1) π)
    (huniq : ∀ π' : Measure (Vec d), IsProbabilityMeasure π' → Kernel.Invariant (Q 1) π' → π' = π)
    (t : ℝ≥0) : Kernel.Invariant (Q t) π := by
  have := hQ.isMarkovKernel t
  refine huniq (Q t ∘ₘ π) inferInstance ?_
  rw [Kernel.Invariant, Measure.comp_assoc, ← hQ.add_eq_comp hα hα1 hSig hex t 1, add_comm,
    hQ.add_eq_comp hα hα1 hSig hex 1 t, ← Measure.comp_assoc, hπ.def]

/-! ### Real times -/

/-- If the integrals of all measurable functions `f` with `|f| ≤ 1` with respect to `μ` and `ν`
differ by at most `W`, then the integrals of all measurable functions `f` with `|f| ≤ K` differ by
at most `W K`. -/
private theorem abs_integral_sub_integral_le_mul {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    {W : ℝ} (h : ∀ f : E → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
      |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ W)
    {f : E → ℝ} (hf : Measurable f) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, |f y| ≤ K) :
    |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ W * K := by
  rcases hK0.eq_or_lt with rfl | hK0
  · have h1 : f = fun _ ↦ 0 := funext fun y ↦ abs_nonpos_iff.1 (hK y)
    simp [h1]
  · have h1 := h (fun y ↦ f y / K) (hf.div_const K) fun y ↦ by
      rw [abs_div, abs_of_pos hK0, div_le_one hK0]
      exact hK y
    rwa [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hK0, div_le_iff₀ hK0] at h1

/-- `q^n ≤ q⁻¹ e^(-λt)` for `n = ⌊t⌋` and `λ = -log q`, where `0 < q < 1`. -/
private theorem pow_floor_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ≥0) :
    q ^ ⌊t⌋₊ ≤ q⁻¹ * Real.exp (-(-Real.log q * t)) := by
  have h1 : (t : ℝ) - 1 ≤ (⌊t⌋₊ : ℝ) := by
    have h2 : (t : ℝ) < (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one t
    linarith
  calc q ^ ⌊t⌋₊ = q ^ (⌊t⌋₊ : ℝ) := (Real.rpow_natCast q _).symm
    _ ≤ q ^ ((t : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le h1
    _ = q⁻¹ * Real.exp (-(-Real.log q * t)) := by
        rw [Real.rpow_sub_one hq0.ne', Real.rpow_def_of_pos hq0, neg_mul, neg_neg]
        ring

/-- **Exponential ergodicity.** Suppose that the equation `dX_t = F(X_t) dt + Sig^(1/2) dB_t` with
the drift `F(x) = -x/2 + H(x)` has a weak solution for every initial law, and let `Q` be its
transition semigroup. There is a probability measure `π` which is invariant for every `Q_t`, and `π`
is the only invariant probability measure of `Q_1`. The second moment of `π` is finite, and there
are `C > 0` and `λ > 0` such that `|Q_t f(x) - π f| ≤ C e^(-λt) (1 + ‖x‖²) K` for all `t ≥ 0`, all
`x` and all measurable functions `f` with `|f| ≤ K`. -/
theorem IsLimitSemigroup.exists_invariant [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q) :
    ∃ π : Measure (Vec d), IsProbabilityMeasure π ∧ (∀ t, Kernel.Invariant (Q t) π) ∧
      (∀ π' : Measure (Vec d), IsProbabilityMeasure π' → Kernel.Invariant (Q 1) π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
        ∀ (t : ℝ≥0) (x : Vec d) (f : Vec d → ℝ), Measurable f → ∀ K : ℝ, (∀ y, |f y| ≤ K) →
          |∫ y, f y ∂(Q t x) - ∫ y, f y ∂π| ≤ C * Real.exp (-(lam * t)) * (1 + ‖x‖ ^ 2) * K := by
  obtain ⟨π, hπ1, hπ, huniq, hint, M, q, hM, hq0, hq1, h⟩ := hQ.exists_invariant_one hα hα1 hSig
  have hinv := hQ.invariant_of_forall_eq hα hα1 hSig hex hπ huniq
  refine ⟨π, hπ1, hinv, huniq, hint, M * q⁻¹, -Real.log q, by positivity,
    neg_pos.2 (Real.log_neg hq0 hq1), fun t x f hf K hK ↦ ?_⟩
  have hQM (r : ℝ≥0) : IsMarkovKernel (Q r) := hQ.isMarkovKernel r
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  -- the decomposition `t = n + r`
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (⌊t⌋₊ : ℝ≥0) + r = t :=
    ⟨t - ⌊t⌋₊, add_tsub_cancel_of_le (Nat.floor_le zero_le)⟩
  have h1 : ∫ y, f y ∂(Q t x) = ∫ y, ∫ z, f z ∂(Q r y) ∂((Q 1 ^ ⌊t⌋₊) x) := by
    rw [← hQ.natCast_eq_pow hα hα1 hSig hex, ← integral_comp_measure_of_abs_le hf hK,
      ← Kernel.comp_apply, ← hQ.add_eq_comp hα hα1 hSig hex, hr]
  have h2 : ∫ y, f y ∂π = ∫ y, ∫ z, f z ∂(Q r y) ∂π := by
    rw [← integral_comp_measure_of_abs_le hf hK, (hinv r).def]
  rw [h1, h2]
  refine (abs_integral_sub_integral_le_mul (fun u hu hu1 ↦ h u hu (fun y ↦ (hu1 y).trans ?_) _ x)
    hf.stronglyMeasurable.integral_kernel.measurable hK0
      fun y ↦ abs_integral_le_of_abs_le hK).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · have h3 := pow_floor_le hq0 hq1 t
    calc M * q ^ ⌊t⌋₊ * (1 + ‖x‖ ^ 2) * K
        ≤ M * (q⁻¹ * Real.exp (-(-Real.log q * t))) * (1 + ‖x‖ ^ 2) * K := by gcongr
      _ = M * q⁻¹ * Real.exp (-(-Real.log q * t)) * (1 + ‖x‖ ^ 2) * K := by ring

/-! ### Stationary distributions -/

/-- A probability measure is a stationary distribution of the limiting equation if and only if it is
invariant for the transition semigroup. -/
theorem IsLimitSemigroup.isStationaryDistribution_iff [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef)
    (hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν)
    {Q : ℝ≥0 → Kernel (Vec d) (Vec d)} (hQ : IsLimitSemigroup α Sig Q)
    (π : Measure (Vec d)) [IsProbabilityMeasure π] :
    IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π ↔
      ∀ t, Kernel.Invariant (Q t) π := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, h⟩ t
    have h1 := hQ.map_add_eq hα hα1 hSig hX 0 t
    rw [h, h] at h1
    exact h1.symm
  · obtain ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, h0⟩ := hex π inferInstance
    refine ⟨Ω, mΩ, P, ℱ, X, B, hP, hX, fun t ↦ ?_⟩
    have h1 := hQ.map_add_eq hα hα1 hSig hX 0 t
    rwa [zero_add, h0, (h t).def] at h1

end RWSD
