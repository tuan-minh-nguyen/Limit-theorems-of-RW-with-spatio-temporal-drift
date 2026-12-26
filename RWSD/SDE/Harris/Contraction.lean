module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Defs

/-! # The contraction estimate in Harris' theorem

Let `P` be a Markov kernel on a measurable space `E` and let `V : E → [0, ∞)` be a function such
that `P V ≤ γ V + K` with `γ < 1`. Suppose that for some `R > 2 K / (1 - γ)` the sublevel set
`{V ≤ R}` is small: there is `κ > 0` such that `κ ≤ P x A + P y Aᶜ` for all measurable sets `A` and
all `x`, `y` with `V x ≤ R` and `V y ≤ R`. We show that for some `β > 0` the kernel `P` contracts
the oscillation of functions, measured relative to the weight `2 + β V x + β V y`, by a factor
`q < 1`.

The proof is due to M. Hairer and J. C. Mattingly (*Yet another look at Harris' ergodic theorem for
Markov chains*). A function whose oscillation is bounded by the weight is, up to an additive
constant, bounded by `1 + β V`. If `V x + V y ≥ R`, then the drift condition alone gives the
contraction. If `V x + V y < R`, then the function is split into its truncation at the levels `±1`,
for which the small set condition is used, and a remainder, which is bounded by `β V`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RWSD.Harris

variable {E : Type*} [MeasurableSpace E]

/-! ### Integrals with respect to two measures with a common part -/

/-- If `κ ≤ μ A + ν Aᶜ` for every measurable set `A`, then the minimum of the measures `μ` and `ν`
has total mass at least `κ`. -/
theorem le_inf_apply_univ {μ ν : Measure E} {κ : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → κ ≤ μ A + ν Aᶜ) : κ ≤ (μ ⊓ ν) Set.univ := by
  rw [Measure.inf_apply MeasurableSet.univ]
  refine le_sInf ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.inter_univ]
  refine (h _ (measurableSet_toMeasurable μ t)).trans (add_le_add (measure_toMeasurable t).le ?_)
  exact measure_mono (Set.compl_subset_compl.2 (subset_toMeasurable μ t))

/-- Let `μ` and `ν` be probability measures such that `κ ≤ μ A + ν Aᶜ` for every measurable set `A`.
Then the integrals of a function bounded by `a` differ by at most `2 a (1 - κ)`. -/
theorem abs_integral_sub_integral_le {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {κ : ℝ} (h : ∀ A, MeasurableSet A → ENNReal.ofReal κ ≤ μ A + ν Aᶜ)
    {φ : E → ℝ} (hφ : Measurable φ) {a : ℝ} (ha : 0 ≤ a) (hφa : ∀ x, |φ x| ≤ a) :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ 2 * a * (1 - κ) := by
  have hφn : ∀ x, ‖φ x‖ ≤ a := fun x ↦ (Real.norm_eq_abs _).trans_le (hφa x)
  have key : ∀ ρ : Measure E, IsProbabilityMeasure ρ → μ ⊓ ν ≤ ρ →
      |∫ x, φ x ∂ρ - ∫ x, φ x ∂(μ ⊓ ν)| ≤ a * (1 - κ) := by
    intro ρ hρ hle
    have hη : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le ρ hle
    have hint : ∀ τ : Measure E, IsFiniteMeasure τ → Integrable φ τ := fun τ hτ ↦
      Integrable.of_bound hφ.aestronglyMeasurable a (ae_of_all _ hφn)
    have h1 : ∫ x, φ x ∂ρ = ∫ x, φ x ∂(ρ - μ ⊓ ν) + ∫ x, φ x ∂(μ ⊓ ν) := by
      rw [← integral_add_measure (hint _ inferInstance) (hint _ hη),
        Measure.sub_add_cancel_of_le hle]
    rw [h1, add_sub_cancel_right]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hφn)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ha
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (le_inf_apply_univ h)
    rw [measureReal_def, Measure.sub_apply .univ hle, ENNReal.toReal_sub_of_le (hle _)
      (measure_ne_top _ _), measure_univ, ENNReal.toReal_one]
    linarith
  have h1 := abs_le.1 (key μ inferInstance inf_le_left)
  have h2 := abs_le.1 (key ν inferInstance inf_le_right)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Let `μ` and `ν` be probability measures such that `κ ≤ μ A + ν Aᶜ` for every measurable set `A`,
and let `|φ| ≤ a (1 + β V)`. Then the integrals of `φ` differ by at most
`a (2 (1 - κ) + β ∫ V dμ + β ∫ V dν)`. -/
theorem abs_integral_sub_integral_le_of_le_mul_one_add {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {κ : ℝ} (h : ∀ A, MeasurableSet A → ENNReal.ofReal κ ≤ μ A + ν Aᶜ)
    {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVμ : Integrable V μ) (hVν : Integrable V ν)
    {φ : E → ℝ} (hφ : Measurable φ) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hφV : ∀ x, |φ x| ≤ a * (1 + β * V x)) :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤
      a * (2 * (1 - κ) + β * ∫ x, V x ∂μ + β * ∫ x, V x ∂ν) := by
  set φ₁ : E → ℝ := fun x ↦ max (-a) (min a (φ x)) with hφ₁
  have hm1 : Measurable φ₁ := measurable_const.max (measurable_const.min hφ)
  have hb1 : ∀ x, |φ₁ x| ≤ a := fun x ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hb2 : ∀ x, |φ x - φ₁ x| ≤ a * β * V x := by
    intro x
    have h1 := abs_le.1 (hφV x)
    have h2 : 0 ≤ a * β * V x := mul_nonneg (mul_nonneg ha hβ) (hV0 x)
    rw [abs_le]
    simp only [hφ₁]
    rcases le_total a (φ x) with h3 | h3
    · rw [min_eq_left h3, max_eq_right (by linarith)]
      constructor <;> linarith [h1.1, h1.2]
    · rw [min_eq_right h3]
      rcases le_total (-a) (φ x) with h4 | h4
      · rw [max_eq_right h4]
        constructor <;> linarith
      · rw [max_eq_left h4]
        constructor <;> linarith [h1.1, h1.2]
  have key : ∀ ρ : Measure E, IsProbabilityMeasure ρ → Integrable V ρ →
      |∫ x, φ x ∂ρ - ∫ x, φ₁ x ∂ρ| ≤ a * β * ∫ x, V x ∂ρ := by
    intro ρ hρ hVρ
    have hi1 : Integrable φ₁ ρ := Integrable.of_bound hm1.aestronglyMeasurable a
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hb1 x))
    have hi2 : Integrable (fun x ↦ φ x - φ₁ x) ρ :=
      (hVρ.const_mul (a * β)).mono' (hφ.sub hm1).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hb2 x))
    have hi : Integrable φ ρ := (hi2.add hi1).congr (ae_of_all _ fun x ↦ by simp)
    rw [← integral_sub hi hi1, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hVρ.const_mul (a * β))
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hb2 x))
  have h1 := abs_le.1 (abs_integral_sub_integral_le h hm1 ha hb1)
  have h2 := abs_le.1 (key μ inferInstance hVμ)
  have h3 := abs_le.1 (key ν inferInstance hVν)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The contraction estimate -/

/-- For `0 ≤ γ < 1`, `K ≥ 0`, `R > 2 K / (1 - γ)` and `κ > 0` there are `β > 0` and `q ∈ (0, 1)`
such that `2 (1 - κ) + β (γ s + 2 K) ≤ q (2 + β s)` for all `s ≥ 0` and
`2 + β (γ s + 2 K) ≤ q (2 + β s)` for all `s ≥ R`. -/
theorem exists_contraction_constants {γ K R κ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hK : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hκ : 0 < κ) :
    ∃ β q : ℝ, 0 < β ∧ 0 < q ∧ q < 1 ∧
      (∀ s, 0 ≤ s → 2 * (1 - κ) + β * (γ * s + 2 * K) ≤ q * (2 + β * s)) ∧
      ∀ s, R ≤ s → 2 + β * (γ * s + 2 * K) ≤ q * (2 + β * s) := by
  have hγ : 0 < 1 - γ := by linarith
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hR1 : 2 * K < R * (1 - γ) := (div_lt_iff₀ hγ).1 hR
  obtain ⟨β, hβ0, hβK⟩ : ∃ β : ℝ, 0 < β ∧ β * (2 * K) ≤ κ := by
    refine ⟨κ / (2 * K + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hD : 0 < 2 + β * R := by positivity
  set q₁ : ℝ := (2 + β * (γ * R + 2 * K)) / (2 + β * R) with hq₁
  have hq10 : 0 < q₁ := by positivity
  have hq11 : q₁ < 1 := by
    rw [hq₁, div_lt_one hD]
    have : β * (γ * R + 2 * K) < β * R := mul_lt_mul_of_pos_left (by linarith) hβ0
    linarith
  refine ⟨β, max q₁ (max (1 - κ / 2) γ), hβ0, lt_max_of_lt_left hq10,
    max_lt hq11 (max_lt (by linarith) hγ1), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h1 : 1 - κ / 2 ≤ max q₁ (max (1 - κ / 2) γ) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : γ ≤ max q₁ (max (1 - κ / 2) γ) := (le_max_right _ _).trans (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hβ0.le hs)
    linarith
  · have hs0 : 0 ≤ s := hR0.le.trans hs
    have h1 : q₁ ≤ max q₁ (max (1 - κ / 2) γ) := le_max_left _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [hq₁, div_mul_eq_mul_div, le_div_iff₀ hD]
    have h2 : 0 ≤ β * (s - R) * (2 + β * (2 * K) - 2 * γ) := by
      refine mul_nonneg (mul_nonneg hβ0.le (by linarith)) ?_
      have : 0 ≤ β * (2 * K) := by positivity
      linarith
    linarith

/-- A function `φ` with `|φ x - φ y| ≤ a (2 + β V x + β V y)` for all `x` and `y` satisfies
`|φ + c| ≤ a (1 + β V)` for some constant `c`. -/
theorem exists_forall_abs_add_le {X : Type*} [Nonempty X] {V φ : X → ℝ} {β a : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ a * (2 + β * (V x + V y))) :
    ∃ c : ℝ, ∀ x, |φ x + c| ≤ a * (1 + β * V x) := by
  have hb : ∀ x y, -(a * (1 + β * V y)) - φ y ≤ a * (1 + β * V x) - φ x := by
    intro x y
    have h1 := (abs_le.1 (h x y)).2
    linarith
  have hbdd : BddBelow (Set.range fun x ↦ a * (1 + β * V x) - φ x) := by
    refine ⟨-(a * (1 + β * V (Classical.arbitrary X))) - φ (Classical.arbitrary X), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hb x _
  refine ⟨⨅ x, (a * (1 + β * V x) - φ x), fun x ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := le_ciInf fun y ↦ hb y x
    linarith
  · have h1 := ciInf_le hbdd x
    linarith

/-- **The contraction estimate.** Let `P` be a Markov kernel with `P V ≤ γ V + K`, `γ < 1`, such
that `κ ≤ P x A + P y Aᶜ` for all measurable sets `A` and all `x`, `y` in the sublevel set
`{V ≤ R}`, where `R > 2 K / (1 - γ)` and `κ > 0`. Then there are `β > 0` and `q ∈ (0, 1)` such that
the bound `|φ x - φ y| ≤ a (2 + β V x + β V y)` for all `x` and `y` implies
`|P φ x - P φ y| ≤ q a (2 + β V x + β V y)` for all `x` and `y`. -/
theorem exists_forall_abs_integral_sub_le [Nonempty E] (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVi : ∀ x, Integrable V (P x))
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K)
    (hVP : ∀ x, ∫ y, V y ∂(P x) ≤ γ * V x + K)
    {R κ : ℝ} (hR : 2 * K / (1 - γ) < R) (hκ : 0 < κ)
    (hsmall : ∀ x y, V x ≤ R → V y ≤ R → ∀ A, MeasurableSet A →
      ENNReal.ofReal κ ≤ P x A + P y Aᶜ) :
    ∃ β q : ℝ, 0 < β ∧ 0 < q ∧ q < 1 ∧ ∀ (φ : E → ℝ) (a : ℝ), Measurable φ → 0 ≤ a →
      (∀ x y, |φ x - φ y| ≤ a * (2 + β * (V x + V y))) →
      ∀ x y, |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤ q * a * (2 + β * (V x + V y)) := by
  obtain ⟨β, q, hβ, hq0, hq1, hq2, hq3⟩ := exists_contraction_constants hγ0 hγ1 hK hR hκ
  refine ⟨β, q, hβ, hq0, hq1, fun φ a hφ ha hosc x y ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_abs_add_le hosc
  have hci : ∀ z, Integrable (fun w ↦ φ w + c) (P z) := fun z ↦
    (((integrable_const 1).add ((hVi z).const_mul β)).const_mul a).mono'
      (hφ.add_const c).aestronglyMeasurable
      (ae_of_all _ fun w ↦ (Real.norm_eq_abs _).trans_le (hc w))
  have hφi : ∀ z, Integrable φ (P z) := fun z ↦
    ((hci z).sub (integrable_const c)).congr (ae_of_all _ fun w ↦ by simp)
  have hshift : ∀ z, ∫ w, (φ w + c) ∂(P z) = ∫ w, φ w ∂(P z) + c := fun z ↦ by
    rw [integral_add (hφi z) (integrable_const c)]
    simp
  have key : ∀ κ' : ℝ, (∀ A, MeasurableSet A → ENNReal.ofReal κ' ≤ P x A + P y Aᶜ) →
      |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
        a * (2 * (1 - κ') + β * (γ * (V x + V y) + 2 * K)) := by
    intro κ' hκ'
    have h1 := abs_integral_sub_integral_le_of_le_mul_one_add hκ' hV0 (hVi x) (hVi y)
      (hφ.add_const c) hβ.le ha hc
    rw [hshift, hshift, add_sub_add_right_eq_sub] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ ha)
    have h2 := mul_le_mul_of_nonneg_left (hVP x) hβ.le
    have h3 := mul_le_mul_of_nonneg_left (hVP y) hβ.le
    linarith
  rw [mul_comm q a, mul_assoc]
  rcases le_or_gt R (V x + V y) with hs | hs
  · refine (key 0 fun A _ ↦ by simp).trans (mul_le_mul_of_nonneg_left ?_ ha)
    linarith [hq3 _ hs]
  · refine (key κ (hsmall x y ?_ ?_)).trans
      (mul_le_mul_of_nonneg_left (hq2 _ (add_nonneg (hV0 x) (hV0 y))) ha)
    · linarith [hV0 y]
    · linarith [hV0 x]

end RWSD.Harris
