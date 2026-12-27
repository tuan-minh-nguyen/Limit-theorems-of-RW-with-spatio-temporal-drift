module

public import RWSD.Probability.InMeasure
public import RWSD.Probability.ScalarCLT
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The multivariate martingale central limit theorem

This is Proposition B.1 of the manuscript. As there, the theorem is reduced to real-valued
martingale difference arrays by considering the scalar products with a fixed vector, and by the
Cramér-Wold theorem. The scalar theorem is Corollary 3.1 in Hall and Heyde, *Martingale Limit Theory
and Its Application*, which is proved in `RWSD.Probability.ScalarCLT`. The conditions are stated for
the entries of the matrices. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {κ : Type*} [Fintype κ]

/-- The characteristic function of `Z` at `v` is the characteristic function of `⟪Z, v⟫` at `1`. -/
theorem charFun_map_inner_one {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
    {Z : Ω' → EuclideanSpace ℝ κ} (hZ : AEMeasurable Z P) (v : EuclideanSpace ℝ κ) :
    charFun (P.map fun ω ↦ ⟪Z ω, v⟫) 1 = charFun (P.map Z) v := by
  have hc : Continuous fun x : EuclideanSpace ℝ κ ↦ ⟪x, v⟫ := by fun_prop
  have hZv : AEMeasurable (fun ω ↦ ⟪Z ω, v⟫) P := hc.measurable.comp_aemeasurable hZ
  rw [charFun_apply, charFun_apply, integral_map hZ (by fun_prop), integral_map hZv (by fun_prop)]
  simp

/-- **The Cramér-Wold theorem.** If `⟪Y n, v⟫` converges in distribution to `⟪Z, v⟫` for every vector
`v`, then `Y n` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_forall_inner [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → EuclideanSpace ℝ κ} (hY : ∀ n, AEMeasurable (Y n) μ) {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {Z : Ω' → EuclideanSpace ℝ κ} (hZ : AEMeasurable Z P)
    (h : ∀ v : EuclideanSpace ℝ κ, TendstoInDistribution (fun n ω ↦ ⟪Y n ω, v⟫) atTop
      (fun ω ↦ ⟪Z ω, v⟫) (fun _ ↦ μ) P) :
    TendstoInDistribution Y atTop Z (fun _ ↦ μ) P where
  forall_aemeasurable := hY
  aemeasurable_limit := hZ
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun v ↦ ?_
    have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h v).tendsto 1
    simp only [ProbabilityMeasure.coe_mk, charFun_map_inner_one hZ,
      fun n ↦ charFun_map_inner_one (hY n)] at h1 ⊢
    exact h1

/-- If `Z` has the law `N(0, S)`, then `⟪Z, v⟫` has the law `N(0, vᵀ S v)`. -/
theorem hasLaw_inner_multivariateGaussian [DecidableEq κ] {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ κ) :
    HasLaw (fun x : EuclideanSpace ℝ κ ↦ ⟪x, v⟫)
      (gaussianReal 0 (v.ofLp ⬝ᵥ S.mulVec v.ofLp).toNNReal) (multivariateGaussian 0 S) where
  aemeasurable := by fun_prop
  map_eq := by
    have h0 : 0 ≤ v.ofLp ⬝ᵥ S.mulVec v.ofLp := by simpa using hS.dotProduct_mulVec_nonneg v.ofLp
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h1 : charFun ((multivariateGaussian 0 S).map fun x : EuclideanSpace ℝ κ ↦ ⟪x, v⟫) t =
        charFun (multivariateGaussian 0 S) (t • v) := by
      have hZ : AEMeasurable (fun x : EuclideanSpace ℝ κ ↦ ⟪x, v⟫) (multivariateGaussian 0 S) := by
        fun_prop
      rw [charFun_apply, charFun_apply, integral_map hZ (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [inner_smul_right]
      simp [mul_comm]
    rw [h1, charFun_multivariateGaussian hS, charFun_gaussianReal, Real.coe_toNNReal _ h0]
    congr 1
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    simp
    ring

/-- **Proposition B.1**, the martingale central limit theorem in `ℝ^κ`. The `n`-th row of the array
consists of the differences `x n i` with `i < k n`; `x n i` is revealed at the time `i + 1` of the
filtration `𝓕 n`. -/
theorem tendstoInDistribution_sum_martingaleDiff [DecidableEq κ] [IsProbabilityMeasure μ]
    {𝓕 : ℕ → Filtration ℕ m0} {x : ℕ → ℕ → Ω → EuclideanSpace ℝ κ} {k : ℕ → ℕ}
    (hmeas : ∀ n i, Measurable[𝓕 n (i + 1)] (x n i)) (hL2 : ∀ n i, MemLp (x n i) 2 μ)
    (hmd : ∀ n i, μ[x n i | 𝓕 n i] =ᵐ[μ] 0) {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hlind : ∀ ε > 0, ∀ a b, TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range (k n),
      (μ[{ω | ε < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω a * x n i ω b) | 𝓕 n i]) ω)
      atTop (fun _ ↦ 0))
    (hcov : ∀ a b, TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range (k n),
      (μ[fun ω ↦ x n i ω a * x n i ω b | 𝓕 n i]) ω) atTop (fun _ ↦ S a b)) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (k n), x n i ω) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 S) := by
  have hm : ∀ n i, Measurable (x n i) := fun n i ↦ (hmeas n i).mono ((𝓕 n).le _) le_rfl
  refine tendstoInDistribution_of_forall_inner (Z := id) (P := multivariateGaussian 0 S)
    (fun n ↦ (Finset.measurable_fun_sum _ fun i _ ↦ hm n i).aemeasurable) aemeasurable_id fun v ↦ ?_
  -- the entries of `x n i` and their products are integrable
  have hL2' : ∀ n i a, MemLp (fun ω ↦ x n i ω a) 2 μ := fun n i a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hL2 n i)
  have hint : ∀ n i a b, Integrable (fun ω ↦ x n i ω a * x n i ω b) μ := fun n i a b ↦
    (hL2' n i a).integrable_mul (hL2' n i b)
  have hset : ∀ n i ε, MeasurableSet {ω | ε < ‖x n i ω‖} := fun n i ε ↦
    measurableSet_lt measurable_const (hm n i).norm
  -- the array of the scalar products with `v`
  have hinner : ∀ y : EuclideanSpace ℝ κ, ⟪y, v⟫ = innerSL ℝ v y := fun y ↦ by
    rw [innerSL_apply_apply, real_inner_comm]
  let A : ScalarCLT.MartDiffArray μ :=
    { 𝓕 := 𝓕
      d := fun n i ω ↦ ⟪x n i ω, v⟫
      k := k
      memLp := fun n i ↦ by
        simp only [hinner]
        exact (innerSL ℝ v).comp_memLp' (hL2 n i)
      mgdiff := fun n i ↦ by
        have h1 := (innerSL ℝ v).comp_condExp_comm (m := 𝓕 n i)
          ((hL2 n i).integrable one_le_two)
        simp only [hinner]
        filter_upwards [h1, hmd n i] with ω h2 h3
        change (μ[⇑(innerSL ℝ v) ∘ x n i | 𝓕 n i]) ω = 0
        rw [← h2, Function.comp_apply, h3]
        simp
      adapted := fun n i ↦ by
        simp only [hinner]
        exact ((innerSL ℝ v).continuous.measurable.comp (hmeas n i)).stronglyMeasurable }
  have hsq : ∀ n i ω, ⟪x n i ω, v⟫ ^ 2 =
      ∑ q : κ × κ, (v q.1 * v q.2) * (x n i ω q.1 * x n i ω q.2) := by
    intro n i ω
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  -- convergence of the conditional variances
  have hV : TendstoInMeasure μ (fun n ↦ A.predVar n) atTop
      (fun _ ↦ v.ofLp ⬝ᵥ S.mulVec v.ofLp) := by
    have h1 := tendstoInMeasure_sum (μ := μ) (l := atTop) (Finset.univ : Finset (κ × κ))
      (fun q ↦ v q.1 * v q.2) (fun q _ ↦ hcov q.1 q.2)
    have h2 : (fun _ : Ω ↦ v.ofLp ⬝ᵥ S.mulVec v.ofLp) =
        fun _ ↦ ∑ q : κ × κ, (v q.1 * v q.2) * S q.1 q.2 := by
      funext _
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [h2]
    refine h1.congr (fun n ↦ ?_) ae_eq_rfl
    have h3 : ∀ i, (fun ω ↦ ∑ q : κ × κ, (v q.1 * v q.2) *
        (μ[fun ω ↦ x n i ω q.1 * x n i ω q.2 | 𝓕 n i]) ω) =ᵐ[μ] A.condVar n i := by
      intro i
      have e : (fun ω ↦ (A.d n i ω) ^ 2) =
          ∑ q : κ × κ, (v q.1 * v q.2) • fun ω ↦ x n i ω q.1 * x n i ω q.2 := by
        funext ω
        rw [Finset.sum_apply]
        exact hsq n i ω
      unfold ScalarCLT.MartDiffArray.condVar
      rw [e]
      have h4 := condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (κ × κ)))
        (f := fun q ↦ (v q.1 * v q.2) • fun ω ↦ x n i ω q.1 * x n i ω q.2)
        (fun q _ ↦ (hint n i q.1 q.2).smul _) (𝓕 n i)
      have h5 : ∀ᵐ ω ∂μ, ∀ q : κ × κ,
          (μ[(v q.1 * v q.2) • fun ω ↦ x n i ω q.1 * x n i ω q.2 | 𝓕 n i]) ω =
            (v q.1 * v q.2) * (μ[fun ω ↦ x n i ω q.1 * x n i ω q.2 | 𝓕 n i]) ω :=
        ae_all_iff.2 fun q ↦ condExp_smul _ _ _
      filter_upwards [h4, h5] with ω h6 h7
      rw [h6, Finset.sum_apply]
      exact Finset.sum_congr rfl fun q _ ↦ (h7 q).symm
    filter_upwards [ae_all_iff.2 h3] with ω h4
    simp only [ScalarCLT.MartDiffArray.predVar, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ h4 i
  -- the conditional Lindeberg condition
  have hL : ∀ ε, 0 < ε → TendstoInMeasure μ (A.lindeberg · ε) atTop 0 := by
    intro ε hε
    have hv : 0 < ‖v‖ + 1 := by positivity
    set δ := ε / (‖v‖ + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε hv
    have h1 := tendstoInMeasure_sum (μ := μ) (l := atTop) (Finset.univ : Finset (κ × κ))
      (fun q ↦ v q.1 * v q.2) (fun q _ ↦ hlind δ hδ0 q.1 q.2)
    simp only [mul_zero, Finset.sum_const_zero] at h1
    refine ScalarCLT.tendstoInMeasure_zero_of_le (fun n ↦ ?_) (fun n ↦ ?_) h1
    · have h2 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤
          (μ[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | 𝓕 n i]) ω :=
        ae_all_iff.2 fun i ↦ condExp_nonneg (ae_of_all _ fun ω ↦
          Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
      filter_upwards [h2] with ω h3
      exact Finset.sum_nonneg fun i _ ↦ h3 i
    · have h2 : ∀ i, (μ[{ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) | 𝓕 n i])
          ≤ᵐ[μ] fun ω ↦ ∑ q : κ × κ, (v q.1 * v q.2) *
            (μ[{ω | δ < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω q.1 * x n i ω q.2) | 𝓕 n i]) ω := by
        intro i
        have hd2 : Integrable (fun ω ↦ (A.d n i ω) ^ 2) μ := A.integrable_sq n i
        have hms : MeasurableSet {ω | ε < |A.d n i ω|} :=
          measurableSet_lt measurable_const (A.measurable_d n i).abs
        have hle : {ω | ε < |A.d n i ω|}.indicator (fun ω ↦ (A.d n i ω) ^ 2) ≤ᵐ[μ]
            {ω | δ < ‖x n i ω‖}.indicator (fun ω ↦ (A.d n i ω) ^ 2) := by
          refine ae_of_all _ fun ω ↦ ?_
          refine Set.indicator_le_indicator_of_subset (fun ω hω ↦ ?_) (fun _ ↦ sq_nonneg _) ω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have h3 : |⟪x n i ω, v⟫| ≤ ‖x n i ω‖ * ‖v‖ := abs_real_inner_le_norm _ _
          rw [hδ, div_lt_iff₀ hv]
          have h4 : ε < |⟪x n i ω, v⟫| := hω
          nlinarith [norm_nonneg (x n i ω)]
        have e : {ω | δ < ‖x n i ω‖}.indicator (fun ω ↦ (A.d n i ω) ^ 2) =
            ∑ q : κ × κ, (v q.1 * v q.2) •
              {ω | δ < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω q.1 * x n i ω q.2) := by
          funext ω
          rw [Finset.sum_apply]
          by_cases hω : ω ∈ {ω | δ < ‖x n i ω‖}
          · simp only [Pi.smul_apply, Set.indicator_of_mem hω, smul_eq_mul]
            exact hsq n i ω
          · simp only [Pi.smul_apply, Set.indicator_of_notMem hω, smul_zero,
              Finset.sum_const_zero]
        have h4 := condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (κ × κ)))
          (f := fun q ↦ (v q.1 * v q.2) •
            {ω | δ < ‖x n i ω‖}.indicator (fun ω ↦ x n i ω q.1 * x n i ω q.2))
          (fun q _ ↦ ((hint n i q.1 q.2).indicator (hset n i δ)).smul _) (𝓕 n i)
        have h5 : ∀ᵐ ω ∂μ, ∀ q : κ × κ,
            (μ[(v q.1 * v q.2) • {ω | δ < ‖x n i ω‖}.indicator
              (fun ω ↦ x n i ω q.1 * x n i ω q.2) | 𝓕 n i]) ω = (v q.1 * v q.2) *
              (μ[{ω | δ < ‖x n i ω‖}.indicator
                (fun ω ↦ x n i ω q.1 * x n i ω q.2) | 𝓕 n i]) ω :=
          ae_all_iff.2 fun q ↦ condExp_smul _ _ _
        have h6 := condExp_mono (m := 𝓕 n i) (hd2.indicator hms) (hd2.indicator (hset n i δ)) hle
        filter_upwards [h4, h5, h6] with ω h7 h8 h9
        refine h9.trans (le_of_eq ?_)
        rw [e, h7, Finset.sum_apply]
        exact Finset.sum_congr rfl fun q _ ↦ h8 q
      filter_upwards [ae_all_iff.2 h2] with ω h3
      simp only [ScalarCLT.MartDiffArray.lindeberg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ ↦ h3 i
  -- the scalar theorem
  have h0 : 0 ≤ v.ofLp ⬝ᵥ S.mulVec v.ofLp := by simpa using hS.dotProduct_mulVec_nonneg v.ofLp
  have h1 := A.mart_clt h0 (hasLaw_inner_multivariateGaussian hS v) hV hL
  have e : (fun n ω ↦ ⟪∑ i ∈ Finset.range (k n), x n i ω, v⟫) = A.rowSum := by
    funext n ω
    exact sum_inner _ _ _
  rw [e]
  exact h1

end RWSD
