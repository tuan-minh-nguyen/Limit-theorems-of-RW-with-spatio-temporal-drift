module

public import RWSD.NonConvergence.Recursion

/-! # A noisy recursion with outward drift does not converge to the origin

Let `G_{k+1} = P_k + Z_k + U_k` be a noisy recursion as in `NoisyRecursion`, and let
`a_n = ∑_{k ≥ n} b_k`. We consider the event that `G_n → 0` and that, for all large `n`,

* the drift points outwards, `‖G_n‖ ≤ ‖P_n‖`;
* the conditional second moment `W_n = 𝔼[‖Z_n‖² | ℱ_n]` is at most `C₂ b_n`, and
  `∑_{n ≤ k < M} (C₁ b_k - W_k) ≤ η a_n` for all `M`;
* the errors satisfy `∑_{n ≤ k < M} ‖U_k‖ ≤ η √a_n` for all `M`.

A time `n` with these three properties is called good. The event has probability zero if `η` is
small. For the proof we fix a large `n` and distinguish two phases.

* *Phase 1.* Suppose that `‖P_k‖ < √a_n` for all `k ≥ n`. The variance of the noise increases
  `‖G_k‖²` by about `C₁ a_n`. Since `G_k → 0`, the martingale part of `‖G_k‖²` is eventually smaller
  than `-C₁ a_n / 2`. Its second moment is of order `a_n²`.
* *Phase 2.* Suppose that `‖P_m‖ ≥ √a_n` for some `m ≥ n`. Since the drift points outwards and
  `G_k → 0`, the martingale part of `‖G_k‖` after the time `m` is eventually smaller than
  `-√a_n / 2`. Its second moment is of order `a_n`.

By Cantelli's inequality the conditional probability of both events is bounded away from one,
uniformly in `n`. -/

@[expose] public section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace RWSD.NonConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0} {d : ℕ}
  {b : ℕ → ℝ} {L : ℝ} {n₀ : ℕ} {G P Z U : ℕ → Ω → Vec d}

/-! ### The martingale increments -/

/-- A criterion for martingale increments: the square of `Y` is dominated by `f` on an event
`B ∈ ℱ_k` and vanishes outside of `B`. -/
theorem IsIncrement.of_sq_le {k : ℕ} {s : ℝ} {Y f : Ω → ℝ} {B : Set Ω}
    (hY : StronglyMeasurable[ℱ (k + 1)] Y) (h0 : μ[Y | ℱ k] =ᵐ[μ] 0) (hB : MeasurableSet[ℱ k] B)
    (hf : Integrable f μ) (hYf : ∀ᵐ ω ∂μ, Y ω ^ 2 ≤ B.indicator f ω)
    (hs : ∀ H, MeasurableSet[ℱ k] H → ∫ ω in H ∩ B, f ω ∂μ ≤ s * μ.real H) :
    IsIncrement μ ℱ k s Y := by
  have hYm : AEStronglyMeasurable Y μ := (hY.mono (ℱ.le _)).aestronglyMeasurable
  have hfB : Integrable (B.indicator f) μ := hf.indicator (ℱ.le k _ hB)
  have hint : Integrable (fun ω ↦ Y ω ^ 2) μ := by
    refine hfB.mono' (hYm.pow 2) ?_
    filter_upwards [hYf] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hY, (memLp_two_iff_integrable_sq hYm).2 hint, h0, fun H hH ↦ ?_⟩
  calc ∫ ω in H, Y ω ^ 2 ∂μ ≤ ∫ ω in H, B.indicator f ω ∂μ :=
        setIntegral_mono_ae hint.integrableOn hfB.integrableOn hYf
    _ = ∫ ω in H ∩ B, f ω ∂μ := setIntegral_indicator (ℱ.le k _ hB)
    _ ≤ s * μ.real H := hs H hH

/-- The martingale increment `⟪P_k / ‖P_k‖, Z_k⟫` of `‖G_k‖`, on the event `W_k ≤ v_k`. -/
noncomputable def radialIncrement (μ : Measure Ω) (ℱ : Filtration ℕ m0) (P Z : ℕ → Ω → Vec d)
    (v : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ⟪{ω | condSq μ ℱ Z k ω ≤ v k}.indicator (fun ω ↦ ‖P k ω‖⁻¹ • P k ω) ω, Z k ω⟫

/-- The martingale increment `2 ⟪P_k, Z_k⟫ + ‖Z_k‖² - W_k` of `‖G_k‖²`, on the event that
`‖P_k‖² < a` and `W_k ≤ v_k`. -/
noncomputable def squareIncrement (μ : Measure Ω) (ℱ : Filtration ℕ m0) (P Z : ℕ → Ω → Vec d)
    (v : ℕ → ℝ) (a : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  2 * ⟪{ω | ‖P k ω‖ ^ 2 < a ∧ condSq μ ℱ Z k ω ≤ v k}.indicator (P k) ω, Z k ω⟫ +
    {ω | ‖P k ω‖ ^ 2 < a ∧ condSq μ ℱ Z k ω ≤ v k}.indicator
      (fun ω ↦ ‖Z k ω‖ ^ 2 - condSq μ ℱ Z k ω) ω

theorem radialIncrement_of_le {v : ℕ → ℝ} {k : ℕ} {ω : Ω} (h : condSq μ ℱ Z k ω ≤ v k) :
    radialIncrement μ ℱ P Z v k ω = ⟪‖P k ω‖⁻¹ • P k ω, Z k ω⟫ := by
  rw [radialIncrement, Set.indicator_of_mem (s := {ω | condSq μ ℱ Z k ω ≤ v k}) h]

theorem squareIncrement_of_le {v : ℕ → ℝ} {a : ℝ} {k : ℕ} {ω : Ω} (h1 : ‖P k ω‖ ^ 2 < a)
    (h2 : condSq μ ℱ Z k ω ≤ v k) : squareIncrement μ ℱ P Z v a k ω =
      2 * ⟪P k ω, Z k ω⟫ + (‖Z k ω‖ ^ 2 - condSq μ ℱ Z k ω) := by
  have h : ω ∈ {ω | ‖P k ω‖ ^ 2 < a ∧ condSq μ ℱ Z k ω ≤ v k} := ⟨h1, h2⟩
  rw [squareIncrement, Set.indicator_of_mem h, Set.indicator_of_mem h]

namespace NoisyRecursion

section Increments

variable [IsFiniteMeasure μ] (h : NoisyRecursion μ ℱ b L n₀ G P Z U) {k : ℕ} (hk : n₀ ≤ k)
  {v : ℕ → ℝ} (hv : 0 ≤ v k)

include h hk hv

/-- The variables `radialIncrement` are martingale increments, and their second moment on an event
`H ∈ ℱ_k` is at most `v_k μ(H)`. -/
theorem isIncrement_radialIncrement :
    IsIncrement μ ℱ k (v k) (radialIncrement μ ℱ P Z v k) := by
  set B : Set Ω := {ω | condSq μ ℱ Z k ω ≤ v k}
  set V : Ω → Vec d := B.indicator fun ω ↦ ‖P k ω‖⁻¹ • P k ω with hVdef
  have hB : MeasurableSet[ℱ k] B := (stronglyMeasurable_condSq k).measurable measurableSet_Iic
  have hV : Measurable[ℱ k] V :=
    ((measurable_norm.inv.smul measurable_id).comp (h.measurable_pred k)).indicator hB
  have hV1 : ∀ ω, ‖V ω‖ ≤ 1 := fun ω ↦ by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  refine IsIncrement.of_sq_le (B := B) (f := fun ω ↦ ‖Z k ω‖ ^ 2) ?_
    (h.condExp_inner_noise hk hV hV1) hB (h.integrable_norm_noise_sq hk)
    (Eventually.of_forall fun ω ↦ ?_)
    fun H hH ↦ (h.setIntegral_condSq_le hk hv hH hB fun ω hω ↦ hω).1
  · exact (hV.stronglyMeasurable.mono (ℱ.mono k.le_succ)).inner
      (h.measurable_noise k).stronglyMeasurable
  · change ⟪V ω, Z k ω⟫ ^ 2 ≤ _
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      refine sq_le_sq' (neg_le_of_abs_le ?_) (le_of_abs_le ?_) <;>
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hV1 ω))
    · rw [hVdef, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, inner_zero_left]
      simp

/-- The variables `squareIncrement` at the level `a = a_n` are martingale increments for `k ≥ n`,
and their second moment on an event `H ∈ ℱ_k` is at most `(8 + 4 L) a_n v_k μ(H)`. -/
theorem isIncrement_squareIncrement {n : ℕ} (hn : n₀ ≤ n) (hnk : n ≤ k) :
    IsIncrement μ ℱ k ((8 + 4 * L) * tailSum b n * v k)
      (squareIncrement μ ℱ P Z v (tailSum b n) k) := by
  set a : ℝ := tailSum b n
  have ha0 : 0 < a := h.tailSum_pos n hn
  have hL := h.const_nonneg
  set W : Ω → ℝ := condSq μ ℱ Z k
  set B : Set Ω := {ω | ‖P k ω‖ ^ 2 < a ∧ W ω ≤ v k}
  have hB : MeasurableSet[ℱ k] B :=
    (((measurable_norm.pow_const 2).comp (h.measurable_pred k)) measurableSet_Iio).inter
      ((stronglyMeasurable_condSq k).measurable measurableSet_Iic)
  have hV : Measurable[ℱ k] (B.indicator (P k)) := (h.measurable_pred k).indicator hB
  have hV1 : ∀ ω, ‖B.indicator (P k) ω‖ ≤ √a := fun ω ↦ by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      exact Real.le_sqrt_of_sq_le hω.1.le
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  have hZ : StronglyMeasurable[ℱ (k + 1)] (Z k) := (h.measurable_noise k).stronglyMeasurable
  have hWm : StronglyMeasurable[ℱ k] W := stronglyMeasurable_condSq k
  have hin : StronglyMeasurable[ℱ (k + 1)] fun ω ↦ ⟪B.indicator (P k) ω, Z k ω⟫ :=
    (hV.stronglyMeasurable.mono (ℱ.mono k.le_succ)).inner hZ
  have hiZ : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) μ := h.integrable_norm_noise_sq hk
  have hiW : Integrable W μ := integrable_condSq k
  have hiV : Integrable (fun ω ↦ ⟪B.indicator (P k) ω, Z k ω⟫) μ := by
    refine ((h.memLp_noise hk).integrable one_le_two).norm.const_mul (√a) |>.mono'
      (hin.mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hV1 ω) (norm_nonneg _))
  have hiD : Integrable ((fun ω ↦ ‖Z k ω‖ ^ 2) - W) μ := hiZ.sub hiW
  refine IsIncrement.of_sq_le (B := B)
    (f := fun ω ↦ (8 * a + 2 * L * a) * ‖Z k ω‖ ^ 2 + 2 * L * a * W ω) ?_ ?_ hB
    ((hiZ.const_mul _).add (hiW.const_mul _)) ?_ fun H hH ↦ ?_
  · exact (hin.const_mul 2).add
      (((hZ.norm.pow 2).sub (hWm.mono (ℱ.mono k.le_succ))).indicator (ℱ.mono k.le_succ _ hB))
  · have e : squareIncrement μ ℱ P Z v a k =
        ((2 : ℝ) • fun ω ↦ ⟪B.indicator (P k) ω, Z k ω⟫) +
          B.indicator ((fun ω ↦ ‖Z k ω‖ ^ 2) - W) := rfl
    have e2 : μ[W | ℱ k] = W := condExp_of_stronglyMeasurable (ℱ.le k) hWm hiW
    rw [e]
    filter_upwards [condExp_add (hiV.smul (2 : ℝ)) (hiD.indicator (ℱ.le k _ hB)) (ℱ k),
      condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪B.indicator (P k) ω, Z k ω⟫) (ℱ k),
      h.condExp_inner_noise hk hV hV1, condExp_indicator hiD hB, condExp_sub hiZ hiW (ℱ k)]
      with ω h1 h2 h3 h4 h5
    have h6 : (μ[(fun ω ↦ ‖Z k ω‖ ^ 2) - W | ℱ k]) ω = 0 := by
      rw [h5, Pi.sub_apply, e2]
      exact sub_self _
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Pi.zero_apply, smul_zero, zero_add,
      Set.indicator_apply_eq_zero]
    exact fun _ ↦ h6
  · filter_upwards [h.norm_noise_sq_le n hn k hnk, h.condSq_le hn hnk, condSq_nonneg k]
      with ω h1 h2 h3
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, squareIncrement_of_le hω.1 hω.2]
      have h4 : ⟪P k ω, Z k ω⟫ ^ 2 ≤ a * ‖Z k ω‖ ^ 2 := by
        calc ⟪P k ω, Z k ω⟫ ^ 2 = |⟪P k ω, Z k ω⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (‖P k ω‖ * ‖Z k ω‖) ^ 2 := by
              gcongr
              exact abs_real_inner_le_norm _ _
          _ = ‖P k ω‖ ^ 2 * ‖Z k ω‖ ^ 2 := mul_pow _ _ _
          _ ≤ a * ‖Z k ω‖ ^ 2 := by
              gcongr
              exact hω.1.le
      have h5 : (‖Z k ω‖ ^ 2 - W ω) ^ 2 ≤ L * a * ‖Z k ω‖ ^ 2 + L * a * W ω := by
        have h6 : 0 ≤ ‖Z k ω‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 h6, mul_le_mul_of_nonneg_right h2 h3,
          mul_nonneg h6 h3]
      nlinarith [sq_nonneg (2 * ⟪P k ω, Z k ω⟫ - (‖Z k ω‖ ^ 2 - W ω))]
    · have h4 : squareIncrement μ ℱ P Z v a k ω = 0 := by
        rw [squareIncrement, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
          inner_zero_left]
        simp
      rw [h4, Set.indicator_of_notMem hω]
      simp
  · obtain ⟨h1, h2⟩ := h.setIntegral_condSq_le hk hv hH hB fun ω hω ↦ hω.2
    rw [integral_add (hiZ.const_mul _).integrableOn (hiW.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul]
    have h3 : (8 * a + 2 * L * a) * ∫ ω in H ∩ B, ‖Z k ω‖ ^ 2 ∂μ ≤
        (8 * a + 2 * L * a) * (v k * μ.real H) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * L * a * ∫ ω in H ∩ B, W ω ∂μ ≤ 2 * L * a * (v k * μ.real H) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

end Increments

end NoisyRecursion

/-! ### The two phases -/

/-- The event that the time `n` is good: the drift points outwards, `‖G_n‖ ≤ ‖P_n‖`, we have
`W_n ≤ C₂ b_n`, and `∑_{n ≤ k < M} ‖U_k‖ ≤ η √a_n` and `∑_{n ≤ k < M} (C₁ b_k - W_k) ≤ η a_n` for
all `M`. -/
def goodEvent (μ : Measure Ω) (ℱ : Filtration ℕ m0) (b : ℕ → ℝ) (C₁ C₂ η : ℝ)
    (G P Z U : ℕ → Ω → Vec d) (n : ℕ) : Set Ω :=
  {ω | ‖G n ω‖ ≤ ‖P n ω‖ ∧ condSq μ ℱ Z n ω ≤ C₂ * b n ∧
    (∀ M, ∑ k ∈ Finset.Ico n M, ‖U k ω‖ ≤ η * √(tailSum b n)) ∧
    ∀ M, ∑ k ∈ Finset.Ico n M, (C₁ * b k - condSq μ ℱ Z k ω) ≤ η * tailSum b n}

namespace NoisyRecursion

section Phases

variable [IsFiniteMeasure μ] (h : NoisyRecursion μ ℱ b L n₀ G P Z U) {C₁ C₂ η : ℝ} {n : ℕ}
  (hn : n₀ ≤ n) {A : Set Ω} (hA : ∀ ω ∈ A, Tendsto (fun k ↦ G k ω) atTop (𝓝 0) ∧
    ∀ k ≥ n, ω ∈ goodEvent μ ℱ b C₁ C₂ η G P Z U k)

include h hn hA

/-- **Phase 1.** Let `A ⊆ D ∈ ℱ_n` be an event on which `G_k → 0`, all times `k ≥ n` are good, and
`‖P_k‖² < a_n` for all `k ≥ n`. Then `μ(A) ≤ κ μ(D)` with a constant `κ < 1` that does not depend on
`n`. -/
theorem measureReal_le_of_forall_norm_lt (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hη : η * (5 + 2 * L) ≤ C₁ / 4) {D : Set Ω} (hD : MeasurableSet[ℱ n] D) (hAD : A ⊆ D)
    (hP : ∀ ω ∈ A, ∀ k ≥ n, ‖P k ω‖ ^ 2 < tailSum b n) :
    μ.real A ≤ (8 + 4 * L) * C₂ / ((8 + 4 * L) * C₂ + (C₁ / 2) ^ 2) * μ.real D := by
  set a : ℝ := tailSum b n
  have ha0 : 0 < a := h.tailSum_pos n hn
  have hL := h.const_nonneg
  have hZ : ∀ᵐ ω ∂μ, ∀ k ≥ n, ‖Z k ω‖ ^ 2 ≤ L * a := ae_all_iff.2 fun k ↦ by
    by_cases hk : n ≤ k
    · filter_upwards [h.norm_noise_sq_le n hn k hk] with ω hω _ using hω
    · exact Eventually.of_forall fun ω hk' ↦ absurd hk' hk
  have key := measureReal_le_of_eventually_sum_le (A := A) (l := C₁ / 2 * a)
    (S := (8 + 4 * L) * C₂ * a ^ 2)
    (fun k hk ↦ h.isIncrement_squareIncrement (v := fun k ↦ C₂ * b k) (hn.trans hk)
      (mul_nonneg hC₂ (h.nonneg k)) hn hk) hD (fun M ↦ ?_) (by positivity) ?_
  · refine key.trans_eq ?_
    rw [mul_pow, ← add_mul, mul_div_mul_right _ _ (by positivity)]
  · calc ∑ k ∈ Finset.Ico n M, (8 + 4 * L) * a * (C₂ * b k)
        = (8 + 4 * L) * a * C₂ * ∑ k ∈ Finset.Ico n M, b k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (8 + 4 * L) * a * C₂ * a :=
          mul_le_mul_of_nonneg_left (sum_Ico_le_tailSum h.nonneg h.summable n M) (by positivity)
      _ = (8 + 4 * L) * C₂ * a ^ 2 := by ring
  filter_upwards [hZ] with ω hω hωA
  refine ⟨hAD hωA, ?_⟩
  obtain ⟨hlim, hgood⟩ := hA ω hωA
  have hα : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hκ : ∀ k ≥ n, ‖P k ω + Z k ω‖ ≤ (2 + L) * √a := fun k hk ↦ by
    have h1 : ‖P k ω‖ ≤ √a := Real.le_sqrt_of_sq_le (hP ω hωA k hk).le
    have h2 : ‖Z k ω‖ ≤ (1 + L) * √a := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      calc ‖Z k ω‖ ^ 2 ≤ L * a := hω k hk
        _ ≤ (1 + L) ^ 2 * a := by
            gcongr
            nlinarith
        _ = ((1 + L) * √a) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha0.le]
    linarith [norm_add_le (P k ω) (Z k ω)]
  have hbound : ∀ M ≥ n, ∑ k ∈ Finset.Ico n M,
      squareIncrement μ ℱ P Z (fun k ↦ C₂ * b k) a k ω ≤
        ‖G M ω‖ ^ 2 + C₁ / 4 * a - C₁ * ∑ k ∈ Finset.Ico n M, b k := fun M hM ↦ by
    have h1 := sum_inner_add_norm_sq_le (g := fun k ↦ G k ω) (p := fun k ↦ P k ω)
      (z := fun k ↦ Z k ω) (u := fun k ↦ U k ω) (fun k hk ↦ h.recursion k (hn.trans hk) ω)
      (fun k hk ↦ (hgood k hk).1) hκ hM
    have h2 := (hgood n le_rfl).2.2.1 M
    have h3 := (hgood n le_rfl).2.2.2 M
    have h4 : ∑ k ∈ Finset.Ico n M, squareIncrement μ ℱ P Z (fun k ↦ C₂ * b k) a k ω =
        ∑ k ∈ Finset.Ico n M, (2 * ⟪P k ω, Z k ω⟫ + ‖Z k ω‖ ^ 2) +
          ∑ k ∈ Finset.Ico n M, (C₁ * b k - condSq μ ℱ Z k ω) -
            C₁ * ∑ k ∈ Finset.Ico n M, b k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk := (Finset.mem_Ico.1 hk).1
      rw [squareIncrement_of_le (hP ω hωA k hk) (hgood k hk).2.1]
      ring
    have h5 : 2 * ((2 + L) * √a) * ∑ k ∈ Finset.Ico n M, ‖U k ω‖ ≤
        2 * ((2 + L) * √a) * (η * √a) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : 2 * ((2 + L) * √a) * (η * √a) = η * (4 + 2 * L) * a := by
      calc 2 * ((2 + L) * √a) * (η * √a) = η * (4 + 2 * L) * (√a * √a) := by ring
        _ = η * (4 + 2 * L) * a := by rw [hα]
    have h7 : η * (5 + 2 * L) * a ≤ C₁ / 4 * a := mul_le_mul_of_nonneg_right hη ha0.le
    rw [h4]
    linarith
  have hlim2 : Tendsto (fun M ↦ ‖G M ω‖ ^ 2 + C₁ / 4 * a - C₁ * ∑ k ∈ Finset.Ico n M, b k) atTop
      (𝓝 (‖(0 : Vec d)‖ ^ 2 + C₁ / 4 * a - C₁ * a)) :=
    ((hlim.norm.pow 2).add_const _).sub ((tendsto_sum_Ico_tailSum h.summable n).const_mul C₁)
  have hlt : ‖(0 : Vec d)‖ ^ 2 + C₁ / 4 * a - C₁ * a < -(C₁ / 2 * a) := by
    rw [norm_zero]
    nlinarith [mul_pos hC₁ ha0]
  filter_upwards [hlim2.eventually_le_const hlt, eventually_ge_atTop n] with M h1 h2
  exact (hbound M h2).trans h1

/-- **Phase 2.** Let `n ≤ m`, and let `A ⊆ H ∈ ℱ_m` be an event on which `G_k → 0` and all times
`k ≥ n` are good. If `‖P_m‖² ≥ a_n` on `H`, then `μ(A) ≤ κ μ(H)` with a constant `κ < 1` that
depends only on `C₂`. -/
theorem measureReal_le_of_le_norm (hC₂ : 0 ≤ C₂) (hη : η ≤ 1 / 4) {m : ℕ} (hnm : n ≤ m)
    {H : Set Ω} (hH : MeasurableSet[ℱ m] H) (hAH : A ⊆ H)
    (hP : ∀ ω ∈ H, tailSum b n ≤ ‖P m ω‖ ^ 2) :
    μ.real A ≤ C₂ / (C₂ + (1 / 2) ^ 2) * μ.real H := by
  set a : ℝ := tailSum b n
  have ha0 : 0 < a := h.tailSum_pos n hn
  have hm : n₀ ≤ m := hn.trans hnm
  have key := measureReal_le_of_eventually_sum_le (A := A) (l := 1 / 2 * √a) (S := C₂ * a)
    (fun k hk ↦ h.isIncrement_radialIncrement (v := fun k ↦ C₂ * b k) (hm.trans hk)
      (mul_nonneg hC₂ (h.nonneg k))) hH (fun M ↦ ?_) (by positivity)
    (Eventually.of_forall fun ω hωA ↦ ⟨hAH hωA, ?_⟩)
  · refine key.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt ha0.le, ← add_mul, mul_div_mul_right _ _ ha0.ne']
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hnm)
      fun k _ _ ↦ h.nonneg k).trans (sum_Ico_le_tailSum h.nonneg h.summable n M)
  obtain ⟨hlim, hgood⟩ := hA ω hωA
  have hPm : √a ≤ ‖P m ω‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, hP ω (hAH hωA)⟩
  have hα : 0 < √a := Real.sqrt_pos.2 ha0
  have hlim2 : Tendsto (fun M ↦ ‖G M ω‖) atTop (𝓝 0) := by simpa using hlim.norm
  filter_upwards [hlim2.eventually_le_const (show 0 < 1 / 4 * √a by positivity),
    eventually_gt_atTop m] with M h1 hM
  obtain ⟨M, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
  have h2 := norm_add_sum_inner_le (g := fun k ↦ G k ω) (p := fun k ↦ P k ω)
    (z := fun k ↦ Z k ω) (u := fun k ↦ U k ω) (n := m)
    (fun k hk ↦ h.recursion k (hm.trans hk) ω) (fun k hk ↦ (hgood k (hnm.trans hk)).1)
    (Nat.lt_succ_iff.1 hM)
  have h3 : ∑ k ∈ Finset.Ico m (M + 1), ‖U k ω‖ ≤ η * √a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hnm)
      fun k _ _ ↦ norm_nonneg _).trans ((hgood n le_rfl).2.2.1 (M + 1))
  have h4 : ∑ k ∈ Finset.Ico m (M + 1), radialIncrement μ ℱ P Z (fun k ↦ C₂ * b k) k ω =
      ∑ k ∈ Finset.Ico m (M + 1), ⟪‖P k ω‖⁻¹ • P k ω, Z k ω⟫ :=
    Finset.sum_congr rfl fun k hk ↦
      radialIncrement_of_le (hgood k (hnm.trans (Finset.mem_Ico.1 hk).1)).2.1
  have h5 : η * √a ≤ 1 / 4 * √a := by gcongr
  rw [h4]
  linarith

end Phases

end NoisyRecursion

end RWSD.NonConvergence
