module

public import RWSD.SDE.EulerSmallSet
public import RWSD.SDE.Transition
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-! # The transition semigroup: second moments and small sets

The transition semigroup `Q` of the limiting equation is the weak limit of the Euler scheme. Two
estimates for the Euler scheme, which are uniform in the number of steps, carry over to the limit.

* `IsLimitSemigroup.exists_lintegral_norm_sq_le`: the Lyapunov estimate
  `∫ ‖y‖² Q_t(x, dy) ≤ e^(-ct) ‖x‖² + K`. The integral of a nonnegative continuous function is lower
  semicontinuous with respect to weak convergence.
* `IsLimitSemigroup.exists_small`: bounded sets are small for `Q_1`, that is,
  `κ ≤ Q_1(x, A) + Q_1(y, Aᶜ)` for all measurable sets `A` and all `x`, `y` in a given ball. For the
  proof we choose open sets `O ⊇ A` and `O' ⊇ Aᶜ` whose measures are close to those of `A` and `Aᶜ`,
  separate the disjoint closed sets `Oᶜ` and `O'ᶜ` by open sets and use the portmanteau theorem. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace RWSD

variable {d : ℕ}

/-! ### Two properties of weak limits -/

section WeakLimits

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {μs νs : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μs n)] [∀ n, IsProbabilityMeasure (νs n)]

/-- Let `μ_n` converge weakly to `μ`, and let `f ≥ 0` be continuous. If `∫ f dμ_n ≤ c` for all large
`n`, then `∫ f dμ ≤ c`. -/
theorem lintegral_ofReal_le_of_forall_tendsto_integral
    (hμ : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(μs n)) atTop (𝓝 (∫ y, f y ∂μ)))
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) {c : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal (f y) ∂(μs n) ≤ c) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ c := by
  have hμ' : Tendsto (β := ProbabilityMeasure E) (fun n ↦ ⟨μs n, inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hμ
  exact (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ' hG).trans
      (liminf_le_of_frequently_le' h.frequently)

/-- Let `μ_n` and `ν_n` converge weakly to `μ` and `ν`. If `κ ≤ μ_n(A) + ν_n(Aᶜ)` for all `n` and
all measurable sets `A`, then `κ ≤ μ(A) + ν(Aᶜ)` for all sets `A`. -/
theorem le_measure_add_measure_compl_of_forall_tendsto_integral
    (hμ : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(μs n)) atTop (𝓝 (∫ y, f y ∂μ)))
    (hν : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, f y ∂(νs n)) atTop (𝓝 (∫ y, f y ∂ν)))
    {κ : ℝ≥0∞} (h : ∀ n, ∀ A, MeasurableSet A → κ ≤ μs n A + νs n Aᶜ) (A : Set E) :
    κ ≤ μ A + ν Aᶜ := by
  have hμ' : Tendsto (β := ProbabilityMeasure E) (fun n ↦ ⟨μs n, inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hμ
  have hν' : Tendsto (β := ProbabilityMeasure E) (fun n ↦ ⟨νs n, inferInstance⟩) atTop
      (𝓝 ⟨ν, inferInstance⟩) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hν
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hδ : (ε : ℝ≥0∞) / 2 / 2 ≠ 0 := by simpa using hε.ne'
  have hδt : (ε : ℝ≥0∞) / 2 / 2 ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero) two_ne_zero
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 / 2 with hδ'
  have hδε : δ + δ + (δ + δ) = ε := by rw [hδ', ENNReal.add_halves, ENNReal.add_halves]
  obtain ⟨O, hAO, hO, hμO⟩ := A.exists_isOpen_le_add μ hδ
  obtain ⟨O', hAO', hO', hνO⟩ := Aᶜ.exists_isOpen_le_add ν hδ
  have hd : Disjoint Oᶜ O'ᶜ := Set.disjoint_left.2 fun x hx hx' ↦
    hx' (hAO' fun hxA ↦ hx (hAO hxA))
  obtain ⟨U, W, hU, hW, hOU, hOW, hUW⟩ :=
    normal_separation hO.isClosed_compl hO'.isClosed_compl hd
  have h1 : ∀ᶠ n in atTop, μs n Uᶜ < μ A + δ + δ :=
    eventually_lt_of_limsup_lt (((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ'
      hU.isClosed_compl).trans ((measure_mono (Set.compl_subset_comm.1 hOU)).trans hμO)).trans_lt
        (ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hδt⟩) hδ))
  have h2 : ∀ᶠ n in atTop, νs n Wᶜ < ν Aᶜ + δ + δ :=
    eventually_lt_of_limsup_lt (((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν'
      hW.isClosed_compl).trans ((measure_mono (Set.compl_subset_comm.1 hOW)).trans hνO)).trans_lt
        (ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hδt⟩) hδ))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  calc κ ≤ μs n Uᶜ + νs n Uᶜᶜ := h n Uᶜ hU.measurableSet.compl
    _ ≤ μs n Uᶜ + νs n Wᶜ := by
        rw [compl_compl]
        gcongr
        exact hUW.subset_compl_right
    _ ≤ μ A + δ + δ + (ν Aᶜ + δ + δ) := add_le_add hn1.le hn2.le
    _ = μ A + ν Aᶜ + ε := by
        rw [← hδε]
        ring

end WeakLimits

/-! ### Estimates for the transition semigroup -/

section Semigroup

variable {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ} {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}

/-- **The Lyapunov estimate** for the transition semigroup: there are `c > 0` and `K ≥ 0` such that
`∫ ‖y‖² Q_t(x, dy) ≤ e^(-ct) ‖x‖² + K` for all `t > 0` and all `x`. -/
theorem IsLimitSemigroup.exists_lintegral_norm_sq_le (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (hQ : IsLimitSemigroup α Sig Q) :
    ∃ c > 0, ∃ K ≥ 0, ∀ t : ℝ≥0, 0 < t → ∀ x : Vec d,
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(Q t x) ≤
        ENNReal.ofReal (Real.exp (-(c * t)) * ‖x‖ ^ 2 + K) := by
  obtain ⟨c, hc, K, hK, h₀, hh₀, h⟩ := exists_lintegral_eulerKernel_pow_le hα hα1 Sig hSig
  refine ⟨c, hc, K, hK, fun t ht x ↦ ?_⟩
  have := hQ.isMarkovKernel t
  refine lintegral_ofReal_le_of_forall_tendsto_integral (hQ.tendsto_euler t x) (by fun_prop)
    (fun y ↦ sq_nonneg _) ?_
  have h1 : Tendsto (fun N : ℕ ↦ (t : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (ge_mem_nhds hh₀)] with N hN
  have h2 : c * ((t : ℝ) / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = c * t := by
    push_cast
    field_simp
  have h3 := h _ (by positivity) hN (N + 1) x
  rwa [h2] at h3

/-- **Small sets** for the kernel `Q_1`: for every `R` there is `κ > 0` such that
`κ ≤ Q_1(x, A) + Q_1(y, Aᶜ)` for all measurable sets `A` and all `x`, `y` with `‖x‖² ≤ R` and
`‖y‖² ≤ R`. -/
theorem IsLimitSemigroup.exists_small (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef)
    (hQ : IsLimitSemigroup α Sig Q) (R : ℝ) :
    ∃ κ > 0, ∀ x y : Vec d, ‖x‖ ^ 2 ≤ R → ‖y‖ ^ 2 ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal κ ≤ Q 1 x A + Q 1 y Aᶜ := by
  obtain ⟨κ, hκ, h⟩ := exists_eulerKernel_small hα hα1 hSig R
  have := hQ.isMarkovKernel 1
  exact ⟨κ, hκ, fun x y hx hy A _ ↦ le_measure_add_measure_compl_of_forall_tendsto_integral
    (hQ.tendsto_euler 1 x) (hQ.tendsto_euler 1 y) (fun N ↦ h N x y hx hy) A⟩

end Semigroup

end RWSD
