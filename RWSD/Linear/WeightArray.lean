module

public import RWSD.Linear.Lyapunov
public import RWSD.Probability.WeightedArray
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Arrays of matrices

Lemma 3.2 of the manuscript is applied to arrays `B n k`, `n ≥ 0`, `k ≥ 1`, of deterministic
matrices. `IsWeightArray Sig B S` collects its hypotheses: the matrices are uniformly small as
`n → ∞`, the sums of the squares of their norms are bounded, and `∑_k B n k Sig (B n k)ᵀ → S`.

If two arrays have this property and the mixed sums `∑_k B n k Sig (B' n k)ᵀ` tend to zero, then the
array of the block matrices with the rows of `B n k` and `B' n k` has this property as well, and the
limit is the block diagonal matrix. This is used for the joint convergence in Theorem 1.3. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}
  {Sig : Matrix (Fin d) (Fin d) ℝ} {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ']

/-- The hypotheses of Lemma 3.2 for the array `B n k`, `k ≥ 1`, with the limit covariance matrix
`S`. -/
structure IsWeightArray (Sig : Matrix (Fin d) (Fin d) ℝ) (B : ℕ → ℕ → Matrix κ (Fin d) ℝ)
    (S : Matrix κ κ ℝ) : Prop where
  exists_bound : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n k, ‖B n (k + 1)‖ ≤ b n
  summable : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2
  exists_tsum_le : ∃ C : ℝ, ∀ n, ∑' k, ‖B n (k + 1)‖ ^ 2 ≤ C
  tendsto_cov : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose) atTop (𝓝 S)

namespace IsWeightArray

variable {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {S : Matrix κ κ ℝ} {B' : ℕ → ℕ → Matrix κ' (Fin d) ℝ}
  {S' : Matrix κ' κ' ℝ}

theorem summable_cov (h : IsWeightArray Sig B S) (n : ℕ) :
    Summable fun k ↦ B n (k + 1) * Sig * (B n (k + 1)).transpose :=
  Summable.of_norm_bounded ((h.summable n).mul_right ‖Sig‖) fun _ ↦ norm_mul_mul_transpose_le _ _

/-- The limit covariance matrix is positive semidefinite. -/
theorem posSemidef (h : IsWeightArray Sig B S) (hSig : Sig.PosSemidef) : S.PosSemidef := by
  have h1 : ∀ n, (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose).PosSemidef := fun n ↦ by
    refine posSemidef_of_tendsto (h.summable_cov n).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun m ↦ Matrix.posSemidef_sum _ fun k _ ↦ ?_)
    have h2 := hSig.mul_mul_conjTranspose_same (B n (k + 1))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2
  exact posSemidef_of_tendsto h.tendsto_cov (Eventually.of_forall h1)

/-- **Lemma 3.2** in terms of `IsWeightArray`. If `T n` is the limit in `L²` of the partial sums
`∑_{k ≤ m} B n k U k`, then `T n` converges in distribution to `N(0, S)`. -/
theorem tendstoInDistribution [IsProbabilityMeasure μ] (h : IsWeightArray Sig B S)
    {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d} (hU : IsNoise μ ℱ U Sig) (hSig : Sig.PosSemidef)
    {T : ℕ → Ω → EuclideanSpace ℝ κ} (hTm : ∀ n, MemLp (T n) 2 μ)
    (hT : ∀ n, Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B n k) (U k ω) - T n ω‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    TendstoInDistribution T atTop id (fun _ ↦ μ) (multivariateGaussian 0 S) := by
  obtain ⟨b, hb, hB⟩ := h.exists_bound
  obtain ⟨C, hC⟩ := h.exists_tsum_le
  exact hU.tendstoInDistribution_tsum hb hB h.summable hC (h.posSemidef hSig) h.tendsto_cov hTm hT

end IsWeightArray

/-! ### Block matrices -/

/-- The vector `(x, y)`. -/
@[expose] def appendVec (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ') :
    EuclideanSpace ℝ (κ ⊕ κ') :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

omit [DecidableEq κ] [DecidableEq κ'] in
theorem norm_appendVec_sq (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ') :
    ‖appendVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem mulVec_fromRows (M : Matrix κ (Fin d) ℝ) (N : Matrix κ' (Fin d) ℝ) (x : Vec d) :
    mulVec (Matrix.fromRows M N) x = appendVec (mulVec M x) (mulVec N x) := by
  apply WithLp.ofLp_injective
  exact Matrix.fromRows_mulVec M N x.ofLp

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem appendVec_sub (x x' : EuclideanSpace ℝ κ) (y y' : EuclideanSpace ℝ κ') :
    appendVec x y - appendVec x' y' = appendVec (x - x') (y - y') := by
  ext (i | i) <;> rfl

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem sum_appendVec {τ : Type*} (s : Finset τ) (x : τ → EuclideanSpace ℝ κ)
    (y : τ → EuclideanSpace ℝ κ') :
    ∑ i ∈ s, appendVec (x i) (y i) = appendVec (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext (i | i) <;> simp [appendVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext (i | i) <;> rfl

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
theorem continuous_appendVec : Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ' ↦
    appendVec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  rcases i with i | i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd

omit [DecidableEq κ] [DecidableEq κ'] in
/-- `‖(M; N)‖² ≤ ‖M‖² + ‖N‖²` for the operator norm. -/
theorem norm_fromRows_sq_le (M : Matrix κ (Fin d) ℝ) (N : Matrix κ' (Fin d) ℝ) :
    ‖Matrix.fromRows M N‖ ^ 2 ≤ ‖M‖ ^ 2 + ‖N‖ ^ 2 := by
  have h0 : 0 ≤ ‖M‖ ^ 2 + ‖N‖ ^ 2 := by positivity
  have h1 : ‖Matrix.fromRows M N‖ ≤ Real.sqrt (‖M‖ ^ 2 + ‖N‖ ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    change ‖mulVec (Matrix.fromRows M N) x‖ ≤ _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mulVec_fromRows, norm_appendVec_sq, mul_pow, Real.sq_sqrt h0, add_mul]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le M x) 2
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le N x) 2
  calc ‖Matrix.fromRows M N‖ ^ 2 ≤ Real.sqrt (‖M‖ ^ 2 + ‖N‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖M‖ ^ 2 + ‖N‖ ^ 2 := Real.sq_sqrt h0

omit [DecidableEq κ] [DecidableEq κ'] [Fintype κ] [Fintype κ'] in
/-- A sum of block matrices is the block matrix of the sums. -/
theorem hasSum_fromBlocks {τ : Type*} {a : τ → Matrix κ κ ℝ} {b : τ → Matrix κ κ' ℝ}
    {c : τ → Matrix κ' κ ℝ} {e : τ → Matrix κ' κ' ℝ} {a' : Matrix κ κ ℝ} {b' : Matrix κ κ' ℝ}
    {c' : Matrix κ' κ ℝ} {e' : Matrix κ' κ' ℝ} (ha : HasSum a a') (hb : HasSum b b')
    (hc : HasSum c c') (he : HasSum e e') :
    HasSum (fun i ↦ Matrix.fromBlocks (a i) (b i) (c i) (e i)) (Matrix.fromBlocks a' b' c' e') := by
  refine Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · exact Pi.hasSum.1 (Pi.hasSum.1 ha i) j
  · exact Pi.hasSum.1 (Pi.hasSum.1 hb i) j
  · exact Pi.hasSum.1 (Pi.hasSum.1 hc i) j
  · exact Pi.hasSum.1 (Pi.hasSum.1 he i) j

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem fromRows_mul_mul_transpose (M : Matrix κ (Fin d) ℝ) (N : Matrix κ' (Fin d) ℝ) :
    Matrix.fromRows M N * Sig * (Matrix.fromRows M N).transpose =
      Matrix.fromBlocks (M * Sig * M.transpose) (M * Sig * N.transpose) (N * Sig * M.transpose)
        (N * Sig * N.transpose) := by
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]

omit [DecidableEq κ] in
/-- `‖M Sig Nᵀ‖ ≤ ‖Sig‖ (‖M‖² + ‖N‖²)`. -/
theorem norm_mul_mul_transpose_le' (M : Matrix κ (Fin d) ℝ) (N : Matrix κ' (Fin d) ℝ)
    (Sig : Matrix (Fin d) (Fin d) ℝ) :
    ‖M * Sig * N.transpose‖ ≤ (‖M‖ ^ 2 + ‖N‖ ^ 2) * ‖Sig‖ := by
  have h1 : ‖N.transpose‖ = ‖N‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖M * Sig * N.transpose‖ ≤ ‖M * Sig‖ * ‖N.transpose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖M‖ * ‖Sig‖ * ‖N‖ := by
        rw [h1]
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ = (‖M‖ * ‖N‖) * ‖Sig‖ := by ring
    _ ≤ (‖M‖ ^ 2 + ‖N‖ ^ 2) * ‖Sig‖ := by
        gcongr
        nlinarith [sq_nonneg (‖M‖ - ‖N‖), sq_nonneg ‖M‖, sq_nonneg ‖N‖]

/-- The array of the block matrices `(B n k; B' n k)`, if the mixed covariances tend to zero. -/
theorem IsWeightArray.fromRows {B : ℕ → ℕ → Matrix κ (Fin d) ℝ} {S : Matrix κ κ ℝ}
    {B' : ℕ → ℕ → Matrix κ' (Fin d) ℝ} {S' : Matrix κ' κ' ℝ} (h : IsWeightArray Sig B S)
    (h' : IsWeightArray Sig B' S') (hSig : Sig.transpose = Sig)
    (hmix : Tendsto (fun n ↦ ∑' k, B n (k + 1) * Sig * (B' n (k + 1)).transpose) atTop (𝓝 0)) :
    IsWeightArray Sig (fun n k ↦ Matrix.fromRows (B n k) (B' n k))
      (Matrix.fromBlocks S 0 0 S') := by
  have hsum : ∀ n, Summable fun k ↦ ‖B n (k + 1)‖ ^ 2 + ‖B' n (k + 1)‖ ^ 2 := fun n ↦
    (h.summable n).add (h'.summable n)
  have hsq : ∀ n, Summable fun k ↦ ‖Matrix.fromRows (B n (k + 1)) (B' n (k + 1))‖ ^ 2 := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ norm_fromRows_sq_le _ _) (hsum n)
  refine ⟨?_, hsq, ?_, ?_⟩
  · obtain ⟨b, hb, hB⟩ := h.exists_bound
    obtain ⟨b', hb', hB'⟩ := h'.exists_bound
    refine ⟨fun n ↦ b n + b' n, by simpa using hb.add hb', fun n k ↦ ?_⟩
    have h0 : 0 ≤ b n := (norm_nonneg _).trans (hB n k)
    have h0' : 0 ≤ b' n := (norm_nonneg _).trans (hB' n k)
    refine le_of_sq_le_sq ((norm_fromRows_sq_le _ _).trans ?_) (by positivity)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hB n k) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB' n k) 2
    nlinarith
  · obtain ⟨C, hC⟩ := h.exists_tsum_le
    obtain ⟨C', hC'⟩ := h'.exists_tsum_le
    refine ⟨C + C', fun n ↦ ?_⟩
    calc ∑' k, ‖Matrix.fromRows (B n (k + 1)) (B' n (k + 1))‖ ^ 2
        ≤ ∑' k, (‖B n (k + 1)‖ ^ 2 + ‖B' n (k + 1)‖ ^ 2) :=
          (hsq n).tsum_le_tsum (fun _ ↦ norm_fromRows_sq_le _ _) (hsum n)
      _ = ∑' k, ‖B n (k + 1)‖ ^ 2 + ∑' k, ‖B' n (k + 1)‖ ^ 2 :=
          (h.summable n).tsum_add (h'.summable n)
      _ ≤ C + C' := add_le_add (hC n) (hC' n)
  · have hm : ∀ n, Summable fun k ↦ B n (k + 1) * Sig * (B' n (k + 1)).transpose := fun n ↦
      Summable.of_norm_bounded ((hsum n).mul_right ‖Sig‖) fun _ ↦ norm_mul_mul_transpose_le' _ _ _
    have ht : ∀ n k, (B n (k + 1) * Sig * (B' n (k + 1)).transpose).transpose =
        B' n (k + 1) * Sig * (B n (k + 1)).transpose := fun n k ↦ by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSig,
        Matrix.mul_assoc]
    have h1 : ∀ n, ∑' k, Matrix.fromRows (B n (k + 1)) (B' n (k + 1)) * Sig *
        (Matrix.fromRows (B n (k + 1)) (B' n (k + 1))).transpose =
        Matrix.fromBlocks (∑' k, B n (k + 1) * Sig * (B n (k + 1)).transpose)
          (∑' k, B n (k + 1) * Sig * (B' n (k + 1)).transpose)
          (∑' k, B n (k + 1) * Sig * (B' n (k + 1)).transpose).transpose
          (∑' k, B' n (k + 1) * Sig * (B' n (k + 1)).transpose) := fun n ↦ by
      have h2 := (hm n).hasSum.matrix_transpose
      simp only [ht] at h2
      simp only [fromRows_mul_mul_transpose]
      exact (hasSum_fromBlocks (h.summable_cov n).hasSum (hm n).hasSum h2
        (h'.summable_cov n).hasSum).tsum_eq
    simp only [h1]
    have hmix' := (continuous_id.matrix_transpose.tendsto (0 : Matrix κ κ' ℝ)).comp hmix
    have hc : Continuous fun p : Matrix κ κ ℝ × Matrix κ κ' ℝ × Matrix κ' κ ℝ × Matrix κ' κ' ℝ ↦
        Matrix.fromBlocks p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      Continuous.matrix_fromBlocks continuous_fst (continuous_fst.comp continuous_snd)
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have h3 := (hc.tendsto (S, 0, 0, S')).comp
      (h.tendsto_cov.prodMk_nhds (hmix.prodMk_nhds (hmix'.prodMk_nhds h'.tendsto_cov)))
    exact h3

end RWSD
