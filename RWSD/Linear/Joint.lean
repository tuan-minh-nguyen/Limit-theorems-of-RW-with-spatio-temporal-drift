module

public import RWSD.Linear.Series
public import RWSD.Linear.SubcriticalCovariance
public import RWSD.Linear.Supercritical

/-! # Joint convergence of the three parts

Let `Rs A = As Rs`, `Rc A = Ac Rc` and `Ru A = Au Ru`, where the eigenvalues of `As` have real parts
less than `1/2` and those of `Au` have real parts greater than `1/2`, and let `L_n` be matrices for
which the critical array satisfies the estimate (83) of the manuscript. We prove that the random
vectors

`(Rs S_n / √n, L_n n^(-Ac) Rc S_n, (Ru S_n - n^(Au) W) / √n)`

converge in distribution to a centred Gaussian vector with a block diagonal covariance matrix. This
is the last part of Section 3 of the manuscript. We form the array with the rows of the stable, the
critical and the unstable array; the mixed covariances tend to zero, and Lemma 3.2 applies. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω}
  {ιs ιc ιu κ κ' : Type*} [Fintype ιs] [DecidableEq ιs] [Fintype ιc] [DecidableEq ιc] [Fintype ιu]
  [DecidableEq ιu] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-! ### Auxiliary results -/

omit [DecidableEq κ] [DecidableEq κ'] in
theorem norm_appendVec_le (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ') :
    ‖appendVec x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_appendVec_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem _root_.Measurable.appendVec {f : Ω → EuclideanSpace ℝ κ} {g : Ω → EuclideanSpace ℝ κ'}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun ω ↦ appendVec (f ω) (g ω) :=
  continuous_appendVec.measurable.comp (hf.prodMk hg)

omit [DecidableEq κ] [DecidableEq κ'] in
/-- If `f n → 0` and `g n → 0` in measure, then `(f n, g n) → 0` in measure. -/
theorem tendstoInMeasure_appendVec {f : ℕ → Ω → EuclideanSpace ℝ κ}
    {g : ℕ → Ω → EuclideanSpace ℝ κ'} (hf : TendstoInMeasure μ f atTop 0)
    (hg : TendstoInMeasure μ g atTop 0) :
    TendstoInMeasure μ (fun n ω ↦ appendVec (f n ω) (g n ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h1 := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Pi.zero_apply, sub_zero, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  linarith [norm_appendVec_le (f n ω) (g n ω)]

/-- Convergence to zero in `L²` implies convergence to zero in measure. -/
theorem tendstoInMeasure_zero_of_tendsto_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Ω → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n ↦ (hf n).aestronglyMeasurable)
    aestronglyMeasurable_zero ?_
  simpa only [sub_zero] using h

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype ιs] [DecidableEq ιs] in
theorem hasSum_fromCols_zero {τ : Type*} {a : τ → Matrix ιs κ ℝ} {a' : Matrix ιs κ ℝ}
    (ha : HasSum a a') : HasSum (fun i ↦ Matrix.fromCols (a i) (0 : Matrix ιs κ' ℝ))
      (Matrix.fromCols a' 0) := by
  refine Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ ?_
  rcases j with j | j
  · exact Pi.hasSum.1 (Pi.hasSum.1 ha i) j
  · exact hasSum_zero

/-- If `R A = A' R`, then `R n^A = n^(A') R`. -/
theorem mul_natPow_eq {A : Matrix (Fin d) (Fin d) ℝ} {A' : Matrix ιs ιs ℝ}
    {R : Matrix ιs (Fin d) ℝ} (hR : R * A = A' * R) (n : ℕ) :
    R * natPow n A = natPow n A' * R := by
  have hpow : ∀ k : ℕ, R * (Real.log n • A) ^ k = (Real.log n • A') ^ k * R := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_smul, hR, pow_succ,
        Matrix.mul_assoc, Matrix.smul_mul]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log n • A)).map
    (Matrix.addMonoidHomMulLeft R) (continuous_const.matrix_mul continuous_id)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log n • A')).map
    (Matrix.addMonoidHomMulRight R) (continuous_id.matrix_mul continuous_const)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  change R * ((k.factorial : ℝ)⁻¹ • (Real.log n • A) ^ k) =
    ((k.factorial : ℝ)⁻¹ • (Real.log n • A') ^ k) * R
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

/-! ### The critical part alone -/

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)}
  {A Sig : Matrix (Fin d) (Fin d) ℝ}

omit [DecidableEq κ] in
/-- The difference between `L_n n^(-A') R S_n` and the sum of the critical array tends to zero in
measure. -/
theorem tendstoInMeasure_center_sub (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {R : Matrix ιc (Fin d) ℝ} {A' : Matrix ιc ιc ℝ}
    (hR : R * A = A' * R) (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {L : ℕ → Matrix κ ιc ℝ}
    (hL : HasCriticalBound A' L) :
    TendstoInMeasure μ (fun n ω ↦ mulVec (L n * natPow n (-A') * R) (walk X n ω) -
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω)) atTop
        0 := by
  have hU := (h.isDrift hm).memLp_two_noise hm
  have hmem1 : ∀ n, MemLp (fun ω ↦ mulVec (L n * natPow n (-A') * R) (walk X n ω)) 2 μ := fun n ↦
    (mulVecCLM (L n * natPow n (-A') * R)).comp_memLp' (hm.memLp_two_walk hX n)
  have hmem2 : ∀ n, MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k)
      (noise X (linearDrift A X) k ω)) 2 μ := fun n ↦
    memLp_two_sum_mulVec hU (centerArray A' L R n) (Finset.Icc 1 n)
  have hmem : ∀ n, MemLp (fun ω ↦ mulVec (L n * natPow n (-A') * R) (walk X n ω) -
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω)) 2 μ :=
    fun n ↦ (hmem1 n).sub (hmem2 n)
  have h1 := tendsto_eLpNorm_two_of_tendsto_integral hmem
    (tendsto_integral_center_sub hm h hR hA' hL)
  exact tendstoInMeasure_zero_of_tendsto_eLpNorm hmem h1

/-- If the critical array satisfies the estimate (83) and its covariances converge to `S`, then
`L_n n^(-A') R S_n` converges in distribution to `N(0, S)`. -/
theorem tendstoInDistribution_center (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {R : Matrix ιc (Fin d) ℝ} {A' : Matrix ιc ιc ℝ}
    (hR : R * A = A' * R) (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) {L : ℕ → Matrix κ ιc ℝ}
    (hL : HasCriticalBound A' L) {S : Matrix κ κ ℝ} (hS : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc 1 n, (L n * natPow k (-A')) * (R * Sig * R.transpose) *
        (L n * natPow k (-A')).transpose) atTop (𝓝 S)) :
    S.PosSemidef ∧ TendstoInDistribution
      (fun n ω ↦ mulVec (L n * natPow n (-A') * R) (walk X n ω)) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 S) := by
  have harr := isWeightArray_centerArray hL R hS
  have hU := (h.isDrift hm).memLp_two_noise hm
  have hsum : ∀ n, IsSumInL2 μ (noise X (linearDrift A X)) (centerArray A' L R n) fun ω ↦
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray A' L R n k) (noise X (linearDrift A X) k ω) :=
    fun n ↦ isSumInL2_of_eq_zero hU fun k hk ↦ centerArray_eq_zero_of_lt R hk
  refine ⟨harr.posSemidef h.posDef.posSemidef, ?_⟩
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id
    (harr.tendstoInDistribution (h.isNoise hm) h.posDef.posSemidef (fun n ↦ (hsum n).memLp_two)
      fun n ↦ (hsum n).tendsto) (tendstoInMeasure_center_sub hm h hR hA' hL) fun n ↦
        ((measurable_mulVec _).comp (measurable_walk hX n)).aemeasurable

/-! ### The joint convergence -/

/-- The joint convergence of the stable, the critical and the unstable part. -/
theorem exists_tendstoInDistribution_joint (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig)
    -- the stable part
    {Rs : Matrix ιs (Fin d) ℝ} {As : Matrix ιs ιs ℝ} (hRs : Rs * A = As * Rs)
    (hAs : ∀ z ∈ eigenvalues As, 0 < z.re) (hAs' : ∀ z ∈ eigenvalues As, z.re < 1 / 2)
    -- the critical part
    {Rc : Matrix ιc (Fin d) ℝ} {Ac : Matrix ιc ιc ℝ} (hRc : Rc * A = Ac * Rc)
    (hAc : ∀ z ∈ eigenvalues Ac, 0 < z.re) {L : ℕ → Matrix κ ιc ℝ} (hL : HasCriticalBound Ac L)
    {S : Matrix κ κ ℝ} (hS : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      (L n * natPow k (-Ac)) * (Rc * Sig * Rc.transpose) * (L n * natPow k (-Ac)).transpose) atTop
        (𝓝 S))
    -- the unstable part
    {Ru : Matrix ιu (Fin d) ℝ} {Au : Matrix ιu ιu ℝ} (hRu : Ru * A = Au * Ru)
    (hAu : ∀ z ∈ eigenvalues Au, 1 / 2 < z.re) (hAu' : ∀ z ∈ eigenvalues Au, z.re < 1) :
    ∃ (W : Ω → EuclideanSpace ℝ ιu) (Ξs : Matrix ιs ιs ℝ) (Ξu : Matrix ιu ιu ℝ),
      Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-Au) * Ru) (walk X n ω)) atTop (𝓝 (W ω))) ∧
      lyapunov As Ξs = Rs * Sig * Rs.transpose ∧
      (∀ Ξ', lyapunov As Ξ' = Rs * Sig * Rs.transpose → Ξ' = Ξs) ∧
      lyapunov Au Ξu = -(Ru * Sig * Ru.transpose) ∧
      (∀ Ξ', lyapunov Au Ξ' = -(Ru * Sig * Ru.transpose) → Ξ' = Ξu) ∧
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks S 0 0 Ξu)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        appendVec ((Real.sqrt n)⁻¹ • mulVec Rs (walk X n ω))
          (appendVec (mulVec (L n * natPow n (-Ac) * Rc) (walk X n ω))
            ((Real.sqrt n)⁻¹ • (mulVec Ru (walk X n ω) - mulVec (natPow n Au) (W ω))))) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0
          (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks S 0 0 Ξu))) := by
  have hU := (h.isDrift hm).memLp_two_noise hm
  have hAu0 : ∀ z ∈ eigenvalues Au, 0 < z.re := fun z hz ↦ by linarith [hAu z hz]
  have hSig : Sig.transpose = Sig := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.posDef.isHermitian
  -- the limits of the covariances
  obtain ⟨Ξs, hΞs, hΞs', -, -, hcovs⟩ :=
    exists_subcritical_covariance hAs hAs' (Rs * Sig * Rs.transpose)
  obtain ⟨Ξu, hΞu, hΞu', -, -, hcovu⟩ :=
    exists_supercritical_covariance hAu (Ru * Sig * Ru.transpose)
  -- the limit of the unstable part
  obtain ⟨M, hMm, hM2, hMlim, hM⟩ := exists_tendsto_linearMartingale (A' := Au) hm h Ru hAu
  obtain ⟨Φ, -, -, C, -, hC, -⟩ := exists_Phi_limit hAu0
  have hΦ : Tendsto (fun n ↦ natPow n (-Au) * Phi Au n) atTop (𝓝 Φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono hC) (tendsto_const_div_atTop_nhds_zero_nat C)
  have hae := (tendsto_natPow_neg_mulVec_walk hm h hRu hAu0 hM2 hMlim hM hΦ).1
  have hWm : Measurable fun ω ↦ mulVec Φ (M ω) := (measurable_mulVec Φ).comp hMm
  -- the arrays
  have hs := isWeightArray_stableArray Rs hAs hAs' hcovs
  have hc := isWeightArray_centerArray hL Rc hS
  have hu := isWeightArray_unstableArray Ru hAu hcovu
  have hcu := hc.fromRows hu hSig (by
    simp only [centerArray_mul_unstableArray, tsum_zero]
    exact tendsto_const_nhds)
  have hscu := hs.fromRows hcu hSig (by
    have hterm : ∀ n k, stableArray As Rs n (k + 1) * Sig *
        (Matrix.fromRows (centerArray Ac L Rc n (k + 1))
          (unstableArray Au Ru n (k + 1))).transpose =
        Matrix.fromCols (stableArray As Rs n (k + 1) * Sig *
          (centerArray Ac L Rc n (k + 1)).transpose) 0 := fun n k ↦ by
      rw [Matrix.transpose_fromRows, Matrix.mul_fromCols, stableArray_mul_unstableArray]
    have hsummable : ∀ n, Summable fun k ↦ stableArray As Rs n (k + 1) * Sig *
        (centerArray Ac L Rc n (k + 1)).transpose := fun n ↦
      summable_succ_of_eq_zero (n := n)
        (f := fun k ↦ stableArray As Rs n k * Sig * (centerArray Ac L Rc n k).transpose)
        fun k hk ↦ by simp [centerArray_eq_zero_of_lt Rc hk]
    simp only [hterm, fun n ↦ (hasSum_fromCols_zero (κ' := ιu) (hsummable n).hasSum).tsum_eq]
    have hcont : Continuous fun G : Matrix ιs κ ℝ ↦ Matrix.fromCols G (0 : Matrix ιs ιu ℝ) := by
      refine continuous_matrix fun i j ↦ ?_
      rcases j with j | j
      · exact continuous_id.matrix_elem i j
      · exact continuous_const
    have h1 := (hcont.tendsto 0).comp (tendsto_mixed_stable_center (Sig := Sig) Rs hAs hAs' hL Rc)
    rwa [Matrix.fromCols_zero] at h1)
  -- the series
  have hsums := fun n ↦ isSumInL2_stableArray hm h hRs hAs n
  have hsumc : ∀ n, IsSumInL2 μ (noise X (linearDrift A X)) (centerArray Ac L Rc n) fun ω ↦
      ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray Ac L Rc n k) (noise X (linearDrift A X) k ω) :=
    fun n ↦ isSumInL2_of_eq_zero hU fun k hk ↦ centerArray_eq_zero_of_lt Rc hk
  have hsumu := fun n ↦ isSumInL2_unstableArray hm h hRu hAu0 hM2 hM n
  have hsum := fun n ↦ (hsums n).append hU ((hsumc n).append hU (hsumu n))
  have hclt := hscu.tendstoInDistribution (h.isNoise hm) h.posDef.posSemidef
    (fun n ↦ (hsum n).memLp_two) fun n ↦ (hsum n).tendsto
  refine ⟨fun ω ↦ mulVec Φ (M ω), Ξs, Ξu, hWm, (mulVecCLM Φ).comp_memLp' hM2, hae, hΞs, hΞs', hΞu,
    hΞu', hscu.posSemidef h.posDef.posSemidef, ?_⟩
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hclt ?_ fun n ↦ ?_
  · -- the errors
    have hsub : ((fun (n : ℕ) ω ↦ appendVec ((Real.sqrt n)⁻¹ • mulVec Rs (walk X n ω))
        (appendVec (mulVec (L n * natPow n (-Ac) * Rc) (walk X n ω))
          ((Real.sqrt n)⁻¹ • (mulVec Ru (walk X n ω) - mulVec (natPow n Au) (mulVec Φ (M ω)))))) -
        fun (n : ℕ) ω ↦ appendVec ((Real.sqrt n)⁻¹ • mulVec Rs (walk X n ω))
          (appendVec (∑ k ∈ Finset.Icc 1 n, mulVec (centerArray Ac L Rc n k)
              (noise X (linearDrift A X) k ω))
            ((Real.sqrt n)⁻¹ • (mulVec Ru (walk X n ω) - mulVec (Phi Au n) (M ω))))) =
        fun (n : ℕ) ω ↦ appendVec 0 (appendVec
          (mulVec (L n * natPow n (-Ac) * Rc) (walk X n ω) -
            ∑ k ∈ Finset.Icc 1 n, mulVec (centerArray Ac L Rc n k) (noise X (linearDrift A X) k ω))
          ((Real.sqrt n)⁻¹ •
            (mulVec (Phi Au n) (M ω) - mulVec (natPow n Au) (mulVec Φ (M ω))))) := by
      funext n ω
      simp only [Pi.sub_apply]
      rw [appendVec_sub, appendVec_sub, sub_self, ← smul_sub]
      congr 3
      abel
    rw [hsub]
    refine tendstoInMeasure_appendVec (f := fun _ _ ↦ 0) (tendstoInMeasure_const 0)
      (tendstoInMeasure_appendVec (tendstoInMeasure_center_sub hm h hRc hAc hL) ?_)
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
      (ae_of_all _ fun ω ↦ tendsto_Phi_sub_natPow_mulVec hAu' hC (M ω))
    exact (Measurable.const_smul (M := ℝ) (((measurable_mulVec _).comp hMm).sub
      ((measurable_mulVec _).comp hWm)) _).aestronglyMeasurable
  · have hw := measurable_walk hX n
    exact ((Measurable.const_smul (M := ℝ) ((measurable_mulVec _).comp hw) _).appendVec
      (((measurable_mulVec _).comp hw).appendVec (Measurable.const_smul (M := ℝ)
        (((measurable_mulVec _).comp hw).sub ((measurable_mulVec _).comp hWm)) _))).aemeasurable

end RWSD
