module

public import RWSD.MulVec
public import RWSD.Probability.MartingaleL2
public import RWSD.Probability.MultivariateCLT

/-! # The central limit theorem for normalised martingales

This is Corollary B.2 of the manuscript. Let `M_n = Δ_1 + ⋯ + Δ_n` be a square integrable martingale
with values in `ℝ^κ`, and let `Λ_n` be its covariance matrix. The corollary gives conditions for the
convergence of `Λ_n^(-1/2) M_n` to `N(0, I)`. As in the manuscript, it follows from Proposition B.1
for the array `Λ_n^(-1/2) Δ_k`, `1 ≤ k ≤ n`. The proof does not use that `Λ_n^(-1/2)` is defined by
the covariance matrix, and we state the theorem for arbitrary matrices `R_n`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RWSD

variable {Ω : Type*} {κ τ : Type*} [Fintype κ]

/-- The entries of `𝔼[(B f) (B f)ᵀ ; s | m] = B 𝔼[f fᵀ ; s | m] Bᵀ`. -/
theorem condExp_indicator_mulVec_mul {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ κ} (hf : MemLp f 2 μ) {s : Set Ω} (hs : MeasurableSet s)
    (B : Matrix τ κ ℝ) (a c : τ) :
    μ[s.indicator (fun ω ↦ mulVec B (f ω) a * mulVec B (f ω) c) | m] =ᵐ[μ] fun ω ↦
      (B * (Matrix.of fun i j ↦ (μ[s.indicator (fun ω ↦ f ω i * f ω j) | m]) ω) *
        B.transpose) a c := by
  have hfi : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf
  have hi : ∀ q : κ × κ, Integrable (s.indicator fun ω ↦ f ω q.1 * f ω q.2) μ := fun q ↦
    ((hfi q.1).integrable_mul (hfi q.2)).indicator hs
  have h1 : s.indicator (fun ω ↦ mulVec B (f ω) a * mulVec B (f ω) c) = ∑ q : κ × κ,
      (B a q.1 * B c q.2) • s.indicator fun ω ↦ f ω q.1 * f ω q.2 := by
    funext ω
    rw [Finset.sum_apply]
    by_cases hω : ω ∈ s
    · simp only [Pi.smul_apply, Set.indicator_of_mem hω, smul_eq_mul, mulVec_apply]
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [Set.indicator_of_notMem hω]
  have h2 := condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (κ × κ)))
    (f := fun q ↦ (B a q.1 * B c q.2) • s.indicator fun ω ↦ f ω q.1 * f ω q.2)
    (fun q _ ↦ (hi q).smul _) m
  have h3 : ∀ᵐ ω ∂μ, ∀ q : κ × κ,
      (μ[(B a q.1 * B c q.2) • s.indicator (fun ω ↦ f ω q.1 * f ω q.2) | m]) ω =
        (B a q.1 * B c q.2) * (μ[s.indicator (fun ω ↦ f ω q.1 * f ω q.2) | m]) ω :=
    ae_all_iff.2 fun q ↦ condExp_smul _ _ _
  rw [h1]
  filter_upwards [h2, h3] with ω h4 h5
  rw [h4, Finset.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h5 (i, j), Matrix.of_apply]
  ring

/-- `∑ k, (B M_k Bᵀ) = B (∑ k, M_k) Bᵀ`. -/
theorem sum_mul_mul_transpose_apply (B : Matrix τ κ ℝ) (s : Finset ℕ) (M : ℕ → κ → κ → ℝ)
    (a c : τ) : ∑ k ∈ s, (B * Matrix.of (M k) * B.transpose) a c =
      (B * (Matrix.of fun i j ↦ ∑ k ∈ s, M k i j) * B.transpose) a c := by
  have h1 : (Matrix.of fun i j ↦ ∑ k ∈ s, M k i j) = ∑ k ∈ s, Matrix.of (M k) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [h1, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

/-- The sums of the conditional second moments of the vectors `R Δ_k` on events `s_k`, in terms of
the matrices `𝔼[Δ_k Δ_kᵀ ; s_k | ℱ_(k-1)]`. -/
theorem IsMartingaleDiff.sum_condExp_indicator_mulVec_mul {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {Δ : ℕ → Ω → EuclideanSpace ℝ κ} (h : IsMartingaleDiff μ ℱ Δ)
    (R : Matrix κ κ ℝ) {s : ℕ → Set Ω} (hs : ∀ k, MeasurableSet (s k)) (n : ℕ) (a c : κ) :
    (fun ω ↦ ∑ k ∈ Finset.range n, (μ[(s k).indicator (fun ω ↦
      mulVec R (Δ (k + 1) ω) a * mulVec R (Δ (k + 1) ω) c) | ℱ k]) ω) =ᵐ[μ] fun ω ↦
        (R * (Matrix.of fun i j ↦ ∑ k ∈ Finset.range n, (μ[(s k).indicator
          (fun ω ↦ Δ (k + 1) ω i * Δ (k + 1) ω j) | ℱ k]) ω) * R.transpose) a c := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, _ := ae_all_iff.2 fun k ↦
    condExp_indicator_mulVec_mul (m := ℱ k) (h.memLp_two (k + 1)) (hs k) R a c
  filter_upwards [h1] with ω hω
  rw [← sum_mul_mul_transpose_apply R _ (fun k i j ↦ (μ[(s k).indicator
    (fun ω ↦ Δ (k + 1) ω i * Δ (k + 1) ω j) | ℱ k]) ω)]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

/-- **Corollary B.2** of the manuscript, where `R n = Λ_n^(-1/2)`. The martingale is
`M_n = Δ_1 + ⋯ + Δ_n`, and the conditions are stated for the entries of the matrices. -/
theorem IsMartingaleDiff.tendstoInDistribution_mulVec_sum [DecidableEq κ]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {Δ : ℕ → Ω → EuclideanSpace ℝ κ} (h : IsMartingaleDiff μ ℱ Δ) {R : ℕ → Matrix κ κ ℝ}
    (hlind : ∀ ε > 0, ∀ a c, TendstoInMeasure μ (fun n ω ↦ (R n *
      (Matrix.of fun i j ↦ ∑ k ∈ Finset.range n,
        (μ[{ω | ε < ‖mulVec (R n) (Δ (k + 1) ω)‖}.indicator
          (fun ω ↦ Δ (k + 1) ω i * Δ (k + 1) ω j) | ℱ k]) ω) * (R n).transpose) a c)
      atTop (fun _ ↦ 0))
    (hcov : ∀ a c, TendstoInMeasure μ (fun n ω ↦ (R n *
      (Matrix.of fun i j ↦ ∑ k ∈ Finset.range n,
        (μ[fun ω ↦ Δ (k + 1) ω i * Δ (k + 1) ω j | ℱ k]) ω) * (R n).transpose) a c)
      atTop (fun _ ↦ (1 : Matrix κ κ ℝ) a c)) :
    TendstoInDistribution (fun n ω ↦ mulVec (R n) (∑ k ∈ Finset.Icc 1 n, Δ k ω)) atTop id
      (fun _ ↦ μ) (multivariateGaussian 0 1) := by
  -- the array `x n i = R n Δ_(i+1)`
  have hx : ∀ n i, MemLp (fun ω ↦ mulVec (R n) (Δ (i + 1) ω)) 2 μ := fun n i ↦
    (mulVecCLM (R n)).comp_memLp' (h.memLp_two (i + 1))
  have hxm : ∀ n i, Measurable[ℱ (i + 1)] fun ω ↦ mulVec (R n) (Δ (i + 1) ω) := fun n i ↦
    (measurable_mulVec (R n)).comp (h.measurable (i + 1))
  have hset : ∀ (ε : ℝ) n i, MeasurableSet {ω | ε < ‖mulVec (R n) (Δ (i + 1) ω)‖} := fun ε n i ↦
    measurableSet_lt measurable_const ((hxm n i).mono (ℱ.le _) le_rfl).norm
  have hsum : (fun n ω ↦ mulVec (R n) (∑ k ∈ Finset.Icc 1 n, Δ k ω)) =
      fun n ω ↦ ∑ i ∈ Finset.range n, mulVec (R n) (Δ (i + 1) ω) := by
    funext n ω
    rw [mulVec_sum, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ mulVec (R n) (Δ k ω)) 0 n 1]
    rfl
  rw [hsum]
  refine tendstoInDistribution_sum_martingaleDiff (𝓕 := fun _ ↦ ℱ) (k := fun n ↦ n)
    (x := fun n i ω ↦ mulVec (R n) (Δ (i + 1) ω)) hxm hx (fun n i ↦ ?_) Matrix.PosSemidef.one
    (fun ε hε a c ↦ ?_) fun a c ↦ ?_
  · have h1 := (mulVecCLM (R n)).comp_condExp_comm (m := ℱ i)
      ((h.memLp_two (i + 1)).integrable one_le_two)
    filter_upwards [h1, h.condExp_eq_zero i] with ω h2 h3
    change (μ[⇑(mulVecCLM (R n)) ∘ Δ (i + 1) | ℱ i]) ω = 0
    rw [← h2, Function.comp_apply, h3, Pi.zero_apply, map_zero]
  · exact (hlind ε hε a c).congr_left fun n ↦
      (h.sum_condExp_indicator_mulVec_mul (R n) (hset ε n) n a c).symm
  · refine (hcov a c).congr_left fun n ↦ ?_
    have h1 := h.sum_condExp_indicator_mulVec_mul (R n) (fun _ ↦ MeasurableSet.univ) n a c
    simp only [Set.indicator_univ] at h1
    exact h1.symm

end RWSD
