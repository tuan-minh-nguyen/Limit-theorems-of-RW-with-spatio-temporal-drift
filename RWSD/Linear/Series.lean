module

public import RWSD.Linear.CenterArray
public import RWSD.Linear.Noise
public import RWSD.Probability.InMeasure

/-! # The three parts of the walk as series of martingale differences

Let `R` be a matrix with `R A = A' R`. By `mulVec_walk_eq_sum` we have `R S_n = Φ'(n) M_n` with the
martingale `M_n = ∑_{k ≤ n} Φ'(k)⁻¹ R U_k`.

* `IsSumInL2 μ U B T`: the random vector `T` is the sum in `L²` of the series `∑_{k ≥ 1} B k U k`.
* If the eigenvalues of `A'` have real parts greater than `1/2`, then `M_n` converges almost surely
  and in `L²` to a random vector `M`, and `(R S_n - Φ'(n) M) / √n` is the sum of the unstable array.
* For the critical part, `L_n n^(-A') R S_n` differs from the sum of the critical array by a random
  vector that tends to zero in `L²` (equation (92) of the manuscript). -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} {ι κ κ' : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [Fintype κ']

omit [Fintype κ] [DecidableEq ι] in
theorem neg_mulVec (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) : mulVec (-B) x = -mulVec B x := by
  ext a
  simp [Finset.sum_neg_distrib]

/-- The random vector `T` is the sum in `L²` of the series `∑_{k ≥ 1} B k U k`. -/
structure IsSumInL2 (μ : Measure Ω) (U : ℕ → Ω → Vec d) (B : ℕ → Matrix κ (Fin d) ℝ)
    (T : Ω → EuclideanSpace ℝ κ) : Prop where
  memLp_two : MemLp T 2 μ
  tendsto : Tendsto (fun m ↦ ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω) - T ω‖ ^ 2 ∂μ) atTop
    (𝓝 0)

variable {U : ℕ → Ω → Vec d}

theorem memLp_two_sum_mulVec (hU : ∀ k, MemLp (U k) 2 μ) (B : ℕ → Matrix κ (Fin d) ℝ)
    (s : Finset ℕ) : MemLp (fun ω ↦ ∑ k ∈ s, mulVec (B k) (U k ω)) 2 μ :=
  memLp_finsetSum s fun k _ ↦ (mulVecCLM (B k)).comp_memLp' (hU k)

/-- If `B k = 0` for `k > n`, the series is a finite sum. -/
theorem isSumInL2_of_eq_zero (hU : ∀ k, MemLp (U k) 2 μ) {B : ℕ → Matrix κ (Fin d) ℝ} {n : ℕ}
    (hB : ∀ k, n < k → B k = 0) :
    IsSumInL2 μ U B fun ω ↦ ∑ k ∈ Finset.Icc 1 n, mulVec (B k) (U k ω) where
  memLp_two := memLp_two_sum_mulVec hU B _
  tendsto := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 : ∀ ω, ∑ k ∈ Finset.Icc 1 m, mulVec (B k) (U k ω) -
        ∑ k ∈ Finset.Icc 1 n, mulVec (B k) (U k ω) = 0 := fun ω ↦ by
      rw [sub_eq_zero]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun k hk hk' ↦ ?_).symm
      have h2 : n < k := by
        by_contra hcon
        exact hk' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, not_lt.1 hcon⟩)
      rw [hB k h2, zero_mulVec]
    simp [h1]

/-- The sum of the array of block matrices consists of the two sums. -/
theorem IsSumInL2.append (hU : ∀ k, MemLp (U k) 2 μ) {B : ℕ → Matrix κ (Fin d) ℝ}
    {T : Ω → EuclideanSpace ℝ κ} {B' : ℕ → Matrix κ' (Fin d) ℝ} {T' : Ω → EuclideanSpace ℝ κ'}
    (h : IsSumInL2 μ U B T) (h' : IsSumInL2 μ U B' T') :
    IsSumInL2 μ U (fun k ↦ Matrix.fromRows (B k) (B' k)) fun ω ↦ appendVec (T ω) (T' ω) where
  memLp_two := by
    have hm : AEStronglyMeasurable (fun ω ↦ appendVec (T ω) (T' ω)) μ :=
      continuous_appendVec.comp_aestronglyMeasurable
        (h.memLp_two.aestronglyMeasurable.prodMk h'.memLp_two.aestronglyMeasurable)
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp only [norm_appendVec_sq]
    exact (h.memLp_two.integrable_norm_pow two_ne_zero).add
      (h'.memLp_two.integrable_norm_pow two_ne_zero)
  tendsto := by
    have h1 := h.tendsto.add h'.tendsto
    rw [add_zero] at h1
    refine h1.congr fun m ↦ ?_
    have i1 := ((memLp_two_sum_mulVec hU B (Finset.Icc 1 m)).sub h.memLp_two).integrable_norm_pow
      two_ne_zero
    have i2 := ((memLp_two_sum_mulVec hU B' (Finset.Icc 1 m)).sub h'.memLp_two).integrable_norm_pow
      two_ne_zero
    refine (integral_add i1 i2).symm.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    simp only [mulVec_fromRows, sum_appendVec, appendVec_sub, norm_appendVec_sq]
    rfl

/-! ### The stable part -/

variable {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {A Sig : Matrix (Fin d) (Fin d) ℝ}
  {R : Matrix ι (Fin d) ℝ} {A' : Matrix ι ι ℝ}

/-- `R S_n / √n = ∑_{k ≤ n} B n k U_k` for the stable array. -/
theorem inv_sqrt_smul_mulVec_walk (hR : R * A = A' * R) (hA' : ∀ z ∈ eigenvalues A', 0 < z.re)
    (n : ℕ) (ω : Ω) : (Real.sqrt n)⁻¹ • mulVec R (walk X n ω) =
      ∑ k ∈ Finset.Icc 1 n, mulVec (stableArray A' R n k) (noise X (linearDrift A X) k ω) := by
  rw [mulVec_walk_eq_sum hR hA' n ω, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [stableArray, if_pos (Finset.mem_Icc.1 hk).2, smul_mulVec]

theorem isSumInL2_stableArray [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hR : R * A = A' * R)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) (n : ℕ) :
    IsSumInL2 μ (noise X (linearDrift A X)) (stableArray A' R n)
      fun ω ↦ (Real.sqrt n)⁻¹ • mulVec R (walk X n ω) := by
  simp only [inv_sqrt_smul_mulVec_walk hR hA' n]
  exact isSumInL2_of_eq_zero ((h.isDrift hm).memLp_two_noise hm)
    fun k hk ↦ if_neg (not_le.2 hk)

/-! ### The unstable part -/

/-- The martingale `M_n = ∑_{k ≤ n} Φ'(k)⁻¹ R U_k`. -/
@[expose] noncomputable def linearMartingale (A : Matrix (Fin d) (Fin d) ℝ) (A' : Matrix ι ι ℝ)
    (R : Matrix ι (Fin d) ℝ) (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  ∑ k ∈ Finset.Icc 1 n, mulVec ((Phi A' k)⁻¹ * R) (noise X (linearDrift A X) k ω)

/-- `R S_n = Φ'(n) M_n`. -/
theorem mulVec_walk_eq (hR : R * A = A' * R) (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) (n : ℕ)
    (ω : Ω) :
    mulVec R (walk X n ω) = mulVec (Phi A' n) (linearMartingale A A' R X n ω) := by
  rw [mulVec_walk_eq_sum hR hA' n ω, linearMartingale, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_mulVec, Matrix.mul_assoc]

/-- Equation (72): if the eigenvalues of `A'` have real parts greater than `1/2`, the martingale
`M_n` converges almost surely and in `L²`. -/
theorem exists_tendsto_linearMartingale [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (R : Matrix ι (Fin d) ℝ)
    (hA' : ∀ z ∈ eigenvalues A', 1 / 2 < z.re) :
    ∃ M : Ω → EuclideanSpace ℝ ι, Measurable M ∧ MemLp M 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ linearMartingale A A' R X n ω) atTop (𝓝 (M ω))) ∧
      Tendsto (fun n ↦ ∫ ω, ‖linearMartingale A A' R X n ω - M ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hD := h.isDrift hm
  obtain ⟨K, hK0, hK⟩ := hD.exists_integral_noise_sq_le hm
  obtain ⟨b, hb1, hb⟩ := exists_gt_of_lt_re hA'
  obtain ⟨C, hC0, hC⟩ := exists_norm_Phi_mul_inv_le_of_ge
    (fun z hz ↦ (by linarith : 0 ≤ b).trans_lt (hb z hz)) hb
  have hPhi1 : Phi A' 1 = 1 := by simp [Phi]
  have hB : ∀ k : ℕ, ‖(Phi A' (k + 1))⁻¹ * R‖ ^ 2 ≤
      (C * ‖R‖) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := fun k ↦ by
    have h1 := hC 1 (k + 1) le_rfl (Nat.le_add_left 1 k)
    rw [hPhi1, Matrix.one_mul, Nat.cast_one, div_one] at h1
    have h2 : ‖(Phi A' (k + 1))⁻¹ * R‖ ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-b) * ‖R‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
    have h3 : (((k + 1 : ℕ) : ℝ) ^ (-b)) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ (-(2 * b)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf
    rw [mul_pow, mul_pow, h3, mul_pow]
    ring
  have hs : Summable fun k : ℕ ↦ (C * ‖R‖) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(2 * b)) * K :=
    (((summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by linarith : -(2 * b) < -1))).mul_left _).mul_right K
  have hdiff := hD.isMartingaleDiff_mulVec hm fun k ↦ (Phi A' k)⁻¹ * R
  have hsum : Summable fun k ↦
      ∫ ω, ‖mulVec ((Phi A' (k + 1))⁻¹ * R) (noise X (linearDrift A X) (k + 1) ω)‖ ^ 2 ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ by positivity) (fun k ↦ ?_) hs
    refine (hD.integral_norm_sq_mulVec_le hm hK _ (k + 1)).trans ?_
    gcongr
    exact hB k
  obtain ⟨M, hMm, hM2, hMlim, hMtail⟩ := hdiff.exists_limit hsum
  refine ⟨M, hMm, hM2, hMlim, ?_⟩
  have h1 := tendsto_sum_nat_add fun k ↦
    ∫ ω, ‖mulVec ((Phi A' (k + 1))⁻¹ * R) (noise X (linearDrift A X) (k + 1) ω)‖ ^ 2 ∂μ
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) h1
  simp only [norm_sub_rev _ (M _)]
  exact hMtail n

/-- The random vector `(R S_n - Φ'(n) M) / √n` is the sum of the unstable array, where `M` is the
limit of the martingale `M_n`. -/
theorem isSumInL2_unstableArray [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hR : R * A = A' * R)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {M : Ω → EuclideanSpace ℝ ι} (hM2 : MemLp M 2 μ)
    (hM : Tendsto (fun n ↦ ∫ ω, ‖linearMartingale A A' R X n ω - M ω‖ ^ 2 ∂μ) atTop (𝓝 0)) (n : ℕ) :
    IsSumInL2 μ (noise X (linearDrift A X)) (unstableArray A' R n)
      fun ω ↦ (Real.sqrt n)⁻¹ • (mulVec R (walk X n ω) - mulVec (Phi A' n) (M ω)) where
  memLp_two := by
    have h1 : MemLp (fun ω ↦ mulVec R (walk X n ω)) 2 μ :=
      (mulVecCLM R).comp_memLp' (hm.memLp_two_walk hX n)
    have h2 : MemLp (fun ω ↦ mulVec (Phi A' n) (M ω)) 2 μ := (mulVecCLM (Phi A' n)).comp_memLp' hM2
    exact (h1.sub h2).const_smul ((Real.sqrt n)⁻¹)
  tendsto := by
    have hU := (h.isDrift hm).memLp_two_noise hm
    have h0 := hM.const_mul (((Real.sqrt n)⁻¹ * ‖Phi A' n‖) ^ 2)
    rw [mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun m ↦ integral_nonneg fun _ ↦ by positivity) ?_ h0
    filter_upwards [eventually_ge_atTop n] with m hmn
    have hMm : MemLp (linearMartingale A A' R X m) 2 μ := memLp_two_sum_mulVec hU _ _
    -- the difference of the partial sum and of the limit
    have h1 : ∀ ω, ∑ k ∈ Finset.Icc 1 m, mulVec (unstableArray A' R n k)
        (noise X (linearDrift A X) k ω) =
          -((Real.sqrt n)⁻¹ • mulVec (Phi A' n)
            (linearMartingale A A' R X m ω - linearMartingale A A' R X n ω)) := fun ω ↦ by
      have h2 : linearMartingale A A' R X m ω - linearMartingale A A' R X n ω =
          ∑ k ∈ Finset.Ioc n m, mulVec ((Phi A' k)⁻¹ * R) (noise X (linearDrift A X) k ω) := by
        have h3 := Finset.sum_Ioc_consecutive
          (fun k ↦ mulVec ((Phi A' k)⁻¹ * R) (noise X (linearDrift A X) k ω)) (Nat.zero_le n) hmn
        change ∑ k ∈ Finset.Ioc 0 m, _ - ∑ k ∈ Finset.Ioc 0 n, _ = _
        rw [← h3, add_sub_cancel_left]
      have h4 := Finset.sum_Ioc_consecutive (fun k ↦ mulVec (unstableArray A' R n k)
        (noise X (linearDrift A X) k ω)) (Nat.zero_le n) hmn
      change ∑ k ∈ Finset.Ioc 0 m, _ = _
      rw [← h4, h2, mulVec_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_eq_zero fun k hk ↦ by
          rw [unstableArray, if_neg (not_lt.2 (Finset.mem_Ioc.1 hk).2), zero_mulVec], zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [unstableArray, if_pos (Finset.mem_Ioc.1 hk).1, neg_mulVec, smul_mulVec, mulVec_mulVec,
        Matrix.mul_assoc]
    have h5 : ∀ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (unstableArray A' R n k)
        (noise X (linearDrift A X) k ω) -
          (Real.sqrt n)⁻¹ • (mulVec R (walk X n ω) - mulVec (Phi A' n) (M ω))‖ ^ 2 ≤
        ((Real.sqrt n)⁻¹ * ‖Phi A' n‖) ^ 2 * ‖linearMartingale A A' R X m ω - M ω‖ ^ 2 := fun ω ↦ by
      have h6 : ∑ k ∈ Finset.Icc 1 m, mulVec (unstableArray A' R n k)
          (noise X (linearDrift A X) k ω) -
            (Real.sqrt n)⁻¹ • (mulVec R (walk X n ω) - mulVec (Phi A' n) (M ω)) =
          -((Real.sqrt n)⁻¹ • mulVec (Phi A' n) (linearMartingale A A' R X m ω - M ω)) := by
        rw [h1, mulVec_walk_eq hR hA' n ω, mulVec_sub, mulVec_sub, ← neg_add', ← smul_add]
        congr 2
        abel
      rw [h6, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow, mul_assoc]
      gcongr
      exact norm_mulVec_le _ _
    calc ∫ ω, ‖∑ k ∈ Finset.Icc 1 m, mulVec (unstableArray A' R n k)
          (noise X (linearDrift A X) k ω) -
            (Real.sqrt n)⁻¹ • (mulVec R (walk X n ω) - mulVec (Phi A' n) (M ω))‖ ^ 2 ∂μ
        ≤ ∫ ω, ((Real.sqrt n)⁻¹ * ‖Phi A' n‖) ^ 2 *
            ‖linearMartingale A A' R X m ω - M ω‖ ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (((hMm.sub hM2).integrable_norm_pow two_ne_zero).const_mul _) (ae_of_all _ h5)
      _ = _ := integral_const_mul _ _

/-- Equations (73) and (78) of the manuscript: `n^(-A') R S_n → Φ_∞ M` almost surely and in `L²`,
where `Φ_∞` is the limit of `n^(-A') Φ'(n)`. -/
theorem tendsto_natPow_neg_mulVec_walk [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hR : R * A = A' * R)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {M : Ω → EuclideanSpace ℝ ι} (hM2 : MemLp M 2 μ)
    (hMlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ linearMartingale A A' R X n ω) atTop (𝓝 (M ω)))
    (hM : Tendsto (fun n ↦ ∫ ω, ‖linearMartingale A A' R X n ω - M ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    {Φ : Matrix ι ι ℝ} (hΦ : Tendsto (fun n ↦ natPow n (-A') * Phi A' n) atTop (𝓝 Φ)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A') * R) (walk X n ω)) atTop
      (𝓝 (mulVec Φ (M ω)))) ∧
    Tendsto (fun n ↦ ∫ ω, ‖mulVec (natPow n (-A') * R) (walk X n ω) - mulVec Φ (M ω)‖ ^ 2 ∂μ) atTop
      (𝓝 0) := by
  have hU := (h.isDrift hm).memLp_two_noise hm
  have heq : ∀ n ω, mulVec (natPow n (-A') * R) (walk X n ω) =
      mulVec (natPow n (-A') * Phi A' n) (linearMartingale A A' R X n ω) := fun n ω ↦ by
    rw [← mulVec_mulVec, mulVec_walk_eq hR hA' n ω, mulVec_mulVec]
  -- the error at the time `n`
  have hsub : ∀ n ω, ‖mulVec (natPow n (-A') * R) (walk X n ω) - mulVec Φ (M ω)‖ ≤
      ‖natPow n (-A') * Phi A' n‖ * ‖linearMartingale A A' R X n ω - M ω‖ +
        ‖natPow n (-A') * Phi A' n - Φ‖ * ‖M ω‖ := fun n ω ↦ by
    have h1 : mulVec (natPow n (-A') * R) (walk X n ω) - mulVec Φ (M ω) =
        mulVec (natPow n (-A') * Phi A' n) (linearMartingale A A' R X n ω - M ω) +
          mulVec (natPow n (-A') * Phi A' n - Φ) (M ω) := by
      rw [heq, mulVec_sub, sub_mulVec]
      abel
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (norm_mulVec_le _ _) (norm_mulVec_le _ _))
  have hΦ' : Tendsto (fun n ↦ ‖natPow n (-A') * Phi A' n - Φ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hΦ
  constructor
  · filter_upwards [hMlim] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (hΦ.norm.mul (tendsto_iff_norm_sub_tendsto_zero.1 hω)).add
      (hΦ'.mul_const ‖M ω‖)
    rw [mul_zero, zero_mul, add_zero] at h1
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hsub n ω) h1
  · have h1 := ((hΦ.norm.pow 2).mul hM).const_mul 2 |>.add
      (((hΦ'.pow 2).mul_const (∫ ω, ‖M ω‖ ^ 2 ∂μ)).const_mul 2)
    have h0 : 2 * (‖Φ‖ ^ 2 * 0) + 2 * (0 ^ 2 * ∫ ω, ‖M ω‖ ^ 2 ∂μ) = 0 := by ring
    rw [h0] at h1
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) h1
    have hMn : MemLp (linearMartingale A A' R X n) 2 μ := memLp_two_sum_mulVec hU _ _
    have i1 := ((hMn.sub hM2).integrable_norm_pow two_ne_zero).const_mul
      (2 * ‖natPow n (-A') * Phi A' n‖ ^ 2)
    have i2 := (hM2.integrable_norm_pow two_ne_zero).const_mul
      (2 * ‖natPow n (-A') * Phi A' n - Φ‖ ^ 2)
    calc ∫ ω, ‖mulVec (natPow n (-A') * R) (walk X n ω) - mulVec Φ (M ω)‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * ‖natPow n (-A') * Phi A' n‖ ^ 2 * ‖linearMartingale A A' R X n ω - M ω‖ ^ 2 +
            2 * ‖natPow n (-A') * Phi A' n - Φ‖ ^ 2 * ‖M ω‖ ^ 2) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (i1.add i2)
            (ae_of_all _ fun ω ↦ ?_)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hsub n ω) 2
          refine h2.trans ?_
          simp only
          nlinarith [sq_nonneg (‖natPow n (-A') * Phi A' n‖ *
            ‖linearMartingale A A' R X n ω - M ω‖ - ‖natPow n (-A') * Phi A' n - Φ‖ * ‖M ω‖)]
      _ = _ := by
          have h3 : ∀ ω, ‖(linearMartingale A A' R X n - M) ω‖ =
            ‖linearMartingale A A' R X n ω - M ω‖ := fun _ ↦ rfl
          simp only [h3] at i1
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
          ring

/-- The estimate in (77) and (93) of the manuscript: with `a < 1` we have
`𝔼[‖(Φ'(n) - n^(A') Φ_∞) M / √n‖²] ≤ C n^(2a - 3) 𝔼[‖M‖²]`. -/
theorem exists_integral_centering_sq_le (hA' : ∀ z ∈ eigenvalues A', z.re < 1) {Φ : Matrix ι ι ℝ}
    {C : ℝ} (hΦ : ∀ n : ℕ, 1 ≤ n → ‖natPow n (-A') * Phi A' n - Φ‖ ≤ C / n)
    {M : Ω → EuclideanSpace ℝ ι} (hM : MemLp M 2 μ) :
    ∃ a C' : ℝ, a < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖(Real.sqrt n)⁻¹ • (mulVec (Phi A' n) (M ω) -
        mulVec (natPow n A') (mulVec Φ (M ω)))‖ ^ 2 ∂μ ≤
          C' * (n : ℝ) ^ (2 * a - 3) * ∫ ω, ‖M ω‖ ^ 2 ∂μ := by
  obtain ⟨a, -, ha, hAa⟩ := exists_lt_of_re_lt zero_lt_one hA'
  obtain ⟨D, hD0, hD⟩ := exists_norm_natPow_le hAa
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hΦ 1 le_rfl)
  refine ⟨a, (D * C) ^ 2, ha, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ x : EuclideanSpace ℝ ι, ‖(Real.sqrt n)⁻¹ • (mulVec (Phi A' n) x -
      mulVec (natPow n A') (mulVec Φ x))‖ ^ 2 ≤
        (D * C) ^ 2 * (n : ℝ) ^ (2 * a - 3) * ‖x‖ ^ 2 := fun x ↦ by
    have h2 : mulVec (Phi A' n) x - mulVec (natPow n A') (mulVec Φ x) =
        mulVec (natPow n A' * (natPow n (-A') * Phi A' n - Φ)) x := by
      rw [Matrix.mul_sub, sub_mulVec, ← Matrix.mul_assoc, natPow_mul_natPow_neg, Matrix.one_mul,
        mulVec_mulVec]
    have h3 : ‖(Real.sqrt n)⁻¹ • (mulVec (Phi A' n) x - mulVec (natPow n A') (mulVec Φ x))‖ ≤
        (Real.sqrt n)⁻¹ * (D * (n : ℝ) ^ a * (C / n) * ‖x‖) := by
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      refine (norm_mulVec_le _ _).trans ?_
      gcongr
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hD n hn) (hΦ n hn) (norm_nonneg _) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
    have h4 : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn0.le]
    have h5 : (n : ℝ) ^ (2 * a - 3) = ((n : ℝ) ^ a) ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_sub hn0, mul_comm 2 a, Real.rpow_mul hn0.le, Real.rpow_two, div_eq_mul_inv]
      norm_num
    rw [mul_pow, h4, h5]
    field_simp
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    ((hM.integrable_norm_pow two_ne_zero).const_mul _) (ae_of_all _ fun ω ↦ h1 (M ω))

/-- The last step of (77) and (93) in the manuscript: `(Φ'(n) - n^(A') Φ_∞) M / √n → 0` in
`L²`. -/
theorem tendsto_integral_centering_sq (hA' : ∀ z ∈ eigenvalues A', z.re < 1) {Φ : Matrix ι ι ℝ}
    {C : ℝ} (hΦ : ∀ n : ℕ, 1 ≤ n → ‖natPow n (-A') * Phi A' n - Φ‖ ≤ C / n)
    {M : Ω → EuclideanSpace ℝ ι} (hM : MemLp M 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖(Real.sqrt n)⁻¹ • (mulVec (Phi A' n) (M ω) -
      mulVec (natPow n A') (mulVec Φ (M ω)))‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨a, C', ha, h⟩ := exists_integral_centering_sq_le hA' hΦ hM
  have h1 : Tendsto (fun n : ℕ ↦ C' * (n : ℝ) ^ (2 * a - 3) * ∫ ω, ‖M ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_neg_atTop (y := 3 - 2 * a) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa using (h2.const_mul C').mul_const (∫ ω, ‖M ω‖ ^ 2 ∂μ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono h) h1

theorem tendstoInMeasure_centering (hA' : ∀ z ∈ eigenvalues A', z.re < 1) {Φ : Matrix ι ι ℝ}
    {C : ℝ} (hΦ : ∀ n : ℕ, 1 ≤ n → ‖natPow n (-A') * Phi A' n - Φ‖ ≤ C / n)
    {M : Ω → EuclideanSpace ℝ ι} (hM : MemLp M 2 μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • (mulVec (Phi A' n) (M ω) -
      mulVec (natPow n A') (mulVec Φ (M ω)))) atTop 0 := by
  refine tendstoInMeasure_zero_of_tendsto_integral_sq (fun n ↦ ?_)
    (tendsto_integral_centering_sq hA' hΦ hM)
  have h1 : MemLp (fun ω ↦ mulVec (Phi A' n) (M ω) - mulVec (natPow n A') (mulVec Φ (M ω))) 2 μ :=
    ((mulVecCLM (Phi A' n)).comp_memLp' hM).sub
      ((mulVecCLM (natPow n A')).comp_memLp' ((mulVecCLM Φ).comp_memLp' hM))
  exact h1.const_smul (Real.sqrt n)⁻¹

/-! ### The critical part -/

/-- Equation (92) of the manuscript: `L_n n^(-A') R S_n - ∑_{k ≤ n} B n k U_k → 0` in `L²` for the
critical array. -/
theorem tendsto_integral_center_sub [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hR : R * A = A' * R)
    (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {L : ℕ → Matrix κ ι ℝ} (hL : HasCriticalBound A' L) :
    Tendsto (fun n ↦ ∫ ω, ‖mulVec (L n * natPow n (-A') * R) (walk X n ω) -
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
  have hD := h.isDrift hm
  obtain ⟨K, hK0, hK⟩ := hD.exists_integral_noise_sq_le hm
  obtain ⟨C, hC0, hC⟩ := hL
  obtain ⟨Φ, -, -, C', hC'0, -, hC'⟩ := exists_Phi_limit hA'
  have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(3 : ℝ)) := Real.summable_nat_rpow.2 (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ (2 * C * C' * ‖R‖) ^ 2 * (∑' k : ℕ, (k : ℝ) ^ (-(3 : ℝ))) * K /
      Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := one_pos.trans (one_lt_log hn)
  -- the coefficients of the difference
  set E : ℕ → Matrix κ (Fin d) ℝ := fun k ↦ L n * natPow k (-A') *
    (natPow k A' * natPow n (-A') * Phi A' n * (Phi A' k)⁻¹ - 1) * R with hE
  have h1 : ∀ ω, mulVec (L n * natPow n (-A') * R) (walk X n ω) -
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω) =
        ∑ k ∈ Finset.Icc 1 n, mulVec (E k) (noise X (linearDrift A X) k ω) := fun ω ↦ by
    rw [← mulVec_mulVec, mulVec_walk_eq_sum hR hA' n ω, mulVec_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [centerArray, if_pos ⟨hn, (Finset.mem_Icc.1 hk).2⟩, mulVec_mulVec, ← sub_mulVec]
    congr 1
    have h2 : natPow k (-A') * (natPow k A' * natPow n (-A') * Phi A' n * (Phi A' k)⁻¹) =
        natPow n (-A') * (Phi A' n * (Phi A' k)⁻¹) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, natPow_neg_mul_natPow,
        Matrix.one_mul, Matrix.mul_assoc]
    have h3 : L n * natPow k (-A') * (natPow k A' * natPow n (-A') * Phi A' n * (Phi A' k)⁻¹) =
        L n * natPow n (-A') * (Phi A' n * (Phi A' k)⁻¹) := by
      rw [Matrix.mul_assoc (L n), h2, ← Matrix.mul_assoc (L n)]
    simp only [hE]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h3]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ k ∈ Finset.Icc 1 n, ‖E k‖ ^ 2 ≤
      (2 * C * C' * ‖R‖) ^ 2 / Real.log n * (k : ℝ) ^ (-(3 : ℝ)) := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hk2 := (Finset.mem_Icc.1 hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h3 : ‖natPow k A' * natPow n (-A') * Phi A' n * (Phi A' k)⁻¹ - 1‖ ≤ C' * (2 / k) := by
      refine (hC' n k (by omega) hk1).trans ?_
      have h4 : (1 : ℝ) / n ≤ 1 / k := one_div_le_one_div_of_le hk0 (by exact_mod_cast hk2)
      have h5 : (2 : ℝ) / k = 1 / k + 1 / k := by ring
      gcongr
      linarith
    have h4 : ‖E k‖ ≤ C / Real.sqrt (k * Real.log n) * (C' * (2 / k)) * ‖R‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      gcongr
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      gcongr
      exact hC n k hn hk1 hk2
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (le_of_eq ?_)
    have h5 : (k : ℝ) ^ (-(3 : ℝ)) = ((k : ℝ) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hk0.le]
      norm_num
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), h5]
    field_simp
  calc ∫ ω, ‖mulVec (L n * natPow n (-A') * R) (walk X n ω) -
        ∑ k ∈ Finset.Icc 1 n,
          mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω)‖ ^ 2 ∂μ
      = ∫ ω, ‖∑ k ∈ Finset.Icc 1 n, mulVec (E k) (noise X (linearDrift A X) k ω)‖ ^ 2 ∂μ := by
        simp only [h1]
    _ ≤ (∑ k ∈ Finset.Icc 1 n, ‖E k‖ ^ 2) * K := hD.integral_norm_sq_sum_mulVec_le hm hK E n
    _ ≤ (∑ k ∈ Finset.Icc 1 n, (2 * C * C' * ‖R‖) ^ 2 / Real.log n * (k : ℝ) ^ (-(3 : ℝ))) * K := by
        gcongr with k hk
        exact h2 k hk
    _ = (2 * C * C' * ‖R‖) ^ 2 / Real.log n * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 : ℝ))) * K := by
        rw [Finset.mul_sum]
    _ ≤ (2 * C * C' * ‖R‖) ^ 2 / Real.log n * (∑' k : ℕ, (k : ℝ) ^ (-(3 : ℝ))) * K := by
        gcongr
        exact hs.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = _ := by ring

end RWSD
