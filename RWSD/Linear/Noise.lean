module

public import RWSD.Linear.Product
public import RWSD.MulVec
public import RWSD.Noise
public import RWSD.Probability.MartingaleL2
public import RWSD.Probability.WeightedArray
public import Mathlib.Analysis.PSeries

/-! # The walk with the linear drift

We consider the walk of Theorems 1.2 and 1.3 of the manuscript, whose conditional drift is
`A S_n / n`. Let `U_{n+1} = X_{n+1} - A S_n / n`. Iterating `S_{n+1} = (I + A/n) S_n + U_{n+1}` we
obtain

`S_n = ∑_{k ≤ n} Φ(n) Φ(k)⁻¹ U_k`, where `Φ(n) = ∏_{j=1}^{n-1} (I + A/j)`.

By the orthogonality of martingale differences `𝔼[‖S_n‖²] ≤ C n^(2a)` for some `a < 1`, and it
follows that the conditional covariance matrices of `U_k` converge to `Sig` in `L¹`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω} {X : ℕ → Ω → Vec d}
  {hX : ∀ n, Measurable (X n)} {A Sig : Matrix (Fin d) (Fin d) ℝ}

/-- The conditional drift `A S_n / n`. -/
@[expose] noncomputable def linearDrift (A : Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → Vec d) (n : ℕ)
    (ω : Ω) : Vec d :=
  (n : ℝ)⁻¹ • mulVec A (walk X n ω)

theorem LinearAssumption.isDrift [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) : IsDrift μ X hX (linearDrift A X) := by
  refine IsDrift.of_one_le hm.integral_eq_zero (fun n ↦ ?_) ?_ h.condExp_eq
  · exact Measurable.const_smul (M := ℝ)
      ((measurable_mulVec A).comp (measurable_walk_history hX le_rfl)) _
  · funext ω
    simp [linearDrift]

theorem LinearAssumption.pos_re (h : LinearAssumption μ (history X hX) X A Sig) :
    ∀ z ∈ eigenvalues A, 0 < z.re :=
  lt_re_of_lt_lambdaMin h.lambdaMin_pos

theorem LinearAssumption.re_lt_one (h : LinearAssumption μ (history X hX) X A Sig) :
    ∀ z ∈ eigenvalues A, z.re < 1 :=
  re_lt_of_lambdaMax_lt h.lambdaMax_lt_one

/-- Assumption 3 excludes the dimension zero, because `λ_min(A) > 0`. -/
theorem LinearAssumption.neZero (h : LinearAssumption μ (history X hX) X A Sig) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  have h1 : eigenvalues A = ∅ := by
    rw [eigenvalues, spectrum.of_subsingleton]
  have h2 := h.lambdaMin_pos
  rw [lambdaMin, h1, Set.image_empty, Real.sInf_empty] at h2
  exact lt_irrefl _ h2

/-- `S_{n+1} = (I + A/n) S_n + U_{n+1}`. -/
theorem walk_succ_eq (A : Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    walk X (n + 1) ω =
      mulVec (1 + (n : ℝ)⁻¹ • A) (walk X n ω) + noise X (linearDrift A X) (n + 1) ω := by
  rw [walk_succ, noise_succ, linearDrift, add_mulVec, one_mulVec, smul_mulVec]
  abel

/-- Let `R A = A' R`. Then `R S_n = ∑_{k ≤ n} Φ'(n) Φ'(k)⁻¹ R U_k`, where `Φ'` is the product for
the matrix `A'`. For `R = I` this is equation (58) of the manuscript. -/
theorem mulVec_walk_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι (Fin d) ℝ}
    {A' : Matrix ι ι ℝ} (hR : R * A = A' * R) (hA' : ∀ z ∈ eigenvalues A', 0 < z.re) (n : ℕ)
    (ω : Ω) :
    mulVec R (walk X n ω) = ∑ k ∈ Finset.Icc 1 n,
      mulVec (Phi A' n * (Phi A' k)⁻¹ * R) (noise X (linearDrift A X) k ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : R * (1 + (n : ℝ)⁻¹ • A) = (1 + (n : ℝ)⁻¹ • A') * R := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, hR]
    have h2 : Phi A' (n + 1) * (Phi A' (n + 1))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_Phi hA' (n + 1)))
    rw [walk_succ_eq A, mulVec_add, mulVec_mulVec, h1, ← mulVec_mulVec, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), h2, Matrix.one_mul, mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_mulVec]
    congr 1
    change _ = (1 + (n : ℝ)⁻¹ • A') * Phi A' n * (Phi A' k)⁻¹ * R
    simp only [Matrix.mul_assoc]

/-! ### Weighted sums of the noise -/

variable [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {D : ℕ → Ω → Vec d}

/-- The products of deterministic matrices with the noise are martingale differences. -/
theorem IsDrift.isMartingaleDiff_mulVec (h : IsDrift μ X hX D) (hm : MomentAssumption μ X)
    (B : ℕ → Matrix κ (Fin d) ℝ) :
    IsMartingaleDiff μ (history X hX) fun k ω ↦ mulVec (B k) (noise X D k ω) where
  measurable k := (measurable_mulVec (B k)).comp (h.measurable_noise k)
  memLp_two k := (mulVecCLM (B k)).comp_memLp' (h.memLp_two_noise hm k)
  condExp_eq_zero k := by
    have h1 := (mulVecCLM (B (k + 1))).comp_condExp_comm (m := history X hX k)
      ((h.memLp_two_noise hm (k + 1)).integrable one_le_two)
    filter_upwards [h1, h.condExp_noise hm k] with ω h2 h3
    change (μ[⇑(mulVecCLM (B (k + 1))) ∘ noise X D (k + 1) | history X hX k]) ω = 0
    rw [← h2, Function.comp_apply, h3, Pi.zero_apply, map_zero]

/-- `𝔼[‖B U_k‖²] ≤ ‖B‖² sup_j 𝔼[‖U_j‖²]`. -/
theorem IsDrift.integral_norm_sq_mulVec_le (h : IsDrift μ X hX D) (hm : MomentAssumption μ X)
    {K : ℝ} (hK : ∀ n, ∫ ω, ‖noise X D n ω‖ ^ 2 ∂μ ≤ K) (B : Matrix κ (Fin d) ℝ) (k : ℕ) :
    ∫ ω, ‖mulVec B (noise X D k ω)‖ ^ 2 ∂μ ≤ ‖B‖ ^ 2 * K := by
  have hU := h.memLp_two_noise hm k
  calc ∫ ω, ‖mulVec B (noise X D k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖B‖ ^ 2 * ‖noise X D k ω‖ ^ 2 ∂μ := by
        refine integral_mono (((mulVecCLM B).comp_memLp' hU).integrable_norm_pow two_ne_zero)
          ((hU.integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le B (noise X D k ω)) 2
        rwa [mul_pow] at h1
    _ ≤ ‖B‖ ^ 2 * K := by
        rw [integral_const_mul]
        gcongr
        exact hK k

/-- `𝔼[‖B_1 U_1 + ⋯ + B_n U_n‖²] ≤ K (‖B_1‖² + ⋯ + ‖B_n‖²)`. -/
theorem IsDrift.integral_norm_sq_sum_mulVec_le (h : IsDrift μ X hX D) (hm : MomentAssumption μ X)
    {K : ℝ} (hK : ∀ n, ∫ ω, ‖noise X D n ω‖ ^ 2 ∂μ ≤ K) (B : ℕ → Matrix κ (Fin d) ℝ) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Icc 1 n, mulVec (B k) (noise X D k ω)‖ ^ 2 ∂μ ≤
      (∑ k ∈ Finset.Icc 1 n, ‖B k‖ ^ 2) * K := by
  have h1 := (h.isMartingaleDiff_mulVec hm B).integral_norm_sq_sum 0 n
  rw [zero_add] at h1
  change ∫ ω, ‖∑ k ∈ Finset.Ico 1 (n + 1), mulVec (B k) (noise X D k ω)‖ ^ 2 ∂μ ≤ _
  rw [h1, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ h.integral_norm_sq_mulVec_le hm hK (B k) k

/-! ### The second moments of the walk -/

/-- `∑_{k ≤ n} (n/k)^(2a) ≤ C n^(2a)` if `a > 1/2`. -/
theorem exists_sum_div_rpow_sq_le {a : ℝ} (ha : 1 / 2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (((n : ℝ) / k) ^ a) ^ 2 ≤ C * (n : ℝ) ^ (2 * a) := by
  have hs : Summable fun k : ℕ ↦ (k : ℝ) ^ (-(2 * a)) :=
    Real.summable_nat_rpow.2 (by linarith)
  refine ⟨∑' k : ℕ, (k : ℝ) ^ (-(2 * a)), tsum_nonneg fun _ ↦ by positivity, fun n ↦ ?_⟩
  calc ∑ k ∈ Finset.Icc 1 n, (((n : ℝ) / k) ^ a) ^ 2
      = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(2 * a)) * (n : ℝ) ^ (2 * a) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [Real.div_rpow hn0 hk0, div_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hn0,
          ← Real.rpow_mul hk0, Real.rpow_neg hk0, div_eq_mul_inv, mul_comm a 2, mul_comm]
    _ = (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(2 * a))) * (n : ℝ) ^ (2 * a) := by
        rw [Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        exact hs.sum_le_tsum _ fun _ _ ↦ by positivity

/-- Equation (59) of the manuscript: `𝔼[‖S_n‖²] ≤ C n^(2a)` for some `a < 1`. -/
theorem IsDrift.exists_integral_walk_sq_le (hD : IsDrift μ X hX (linearDrift A X))
    (hm : MomentAssumption μ X) (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (hA1 : lambdaMax A < 1) :
    ∃ a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ n : ℕ, ∫ ω, ‖walk X n ω‖ ^ 2 ∂μ ≤ C * (n : ℝ) ^ (2 * a) := by
  obtain ⟨K, hK0, hK⟩ := hD.exists_integral_noise_sq_le hm
  set a := max (3 / 4) ((1 + lambdaMax A) / 2) with ha
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  have ha2 : 1 / 2 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha3 : lambdaMax A < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨C₁, hC₁, hPhi⟩ := exists_norm_Phi_mul_inv_le hA (re_lt_of_lambdaMax_lt ha3)
  obtain ⟨C₂, hC₂, hsum⟩ := exists_sum_div_rpow_sq_le ha2
  refine ⟨a, C₁ ^ 2 * C₂ * K, ha1, by positivity, fun n ↦ ?_⟩
  have h1 : ∀ ω, walk X n ω = ∑ k ∈ Finset.Icc 1 n,
      mulVec (Phi A n * (Phi A k)⁻¹) (noise X (linearDrift A X) k ω) := fun ω ↦ by
    have h2 := mulVec_walk_eq_sum (X := X) (A := A) (R := 1) (A' := A) (by simp) hA n ω
    simpa using h2
  calc ∫ ω, ‖walk X n ω‖ ^ 2 ∂μ = ∫ ω, ‖∑ k ∈ Finset.Icc 1 n,
        mulVec (Phi A n * (Phi A k)⁻¹) (noise X (linearDrift A X) k ω)‖ ^ 2 ∂μ := by simp only [h1]
    _ ≤ (∑ k ∈ Finset.Icc 1 n, ‖Phi A n * (Phi A k)⁻¹‖ ^ 2) * K :=
        hD.integral_norm_sq_sum_mulVec_le hm hK (fun k ↦ Phi A n * (Phi A k)⁻¹) n
    _ ≤ (∑ k ∈ Finset.Icc 1 n, (C₁ * ((n : ℝ) / k) ^ a) ^ 2) * K := by
        gcongr with k hk
        exact hPhi k n (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    _ = C₁ ^ 2 * (∑ k ∈ Finset.Icc 1 n, (((n : ℝ) / k) ^ a) ^ 2) * K := by
        rw [Finset.mul_sum]
        simp only [mul_pow]
    _ ≤ C₁ ^ 2 * (C₂ * (n : ℝ) ^ (2 * a)) * K := by
        gcongr
        exact hsum n
    _ = _ := by ring

/-- `𝔼[‖A S_n / n‖²] → 0`. -/
theorem IsDrift.tendsto_integral_linearDrift_sq (hD : IsDrift μ X hX (linearDrift A X))
    (hm : MomentAssumption μ X) (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (hA1 : lambdaMax A < 1) :
    Tendsto (fun n ↦ ∫ ω, ‖linearDrift A X n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC0, hC⟩ := hD.exists_integral_walk_sq_le hm hA hA1
  have h1 : Tendsto (fun n : ℕ ↦ ‖A‖ ^ 2 * C * (n : ℝ) ^ (-(2 - 2 * a))) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_neg_atTop (y := 2 - 2 * a) (by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa using h2.const_mul (‖A‖ ^ 2 * C)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS := hm.memLp_two_walk hX n
  calc ∫ ω, ‖linearDrift A X n ω‖ ^ 2 ∂μ ≤ ∫ ω, ((n : ℝ)⁻¹ * ‖A‖) ^ 2 * ‖walk X n ω‖ ^ 2 ∂μ := by
        refine integral_mono ((hD.memLp_two_drift hm n).integrable_norm_pow two_ne_zero)
          ((hS.integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ ?_
        have h2 : ‖linearDrift A X n ω‖ ≤ (n : ℝ)⁻¹ * ‖A‖ * ‖walk X n ω‖ := by
          rw [linearDrift, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
          gcongr
          exact norm_mulVec_le A _
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rwa [mul_pow] at h3
    _ ≤ ((n : ℝ)⁻¹ * ‖A‖) ^ 2 * (C * (n : ℝ) ^ (2 * a)) := by
        rw [integral_const_mul]
        gcongr
        exact hC n
    _ = ‖A‖ ^ 2 * C * ((n : ℝ) ^ (2 * a) * ((n : ℝ) ^ 2)⁻¹) := by
        field_simp
    _ = ‖A‖ ^ 2 * C * (n : ℝ) ^ (-(2 - 2 * a)) := by
        have h2 : ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hn0.le, Real.rpow_two]
        rw [h2, ← Real.rpow_add hn0]
        ring_nf

/-- Equation (60) of the manuscript: the conditional covariance matrices of the noise converge to
`Sig` in `L¹`. -/
theorem LinearAssumption.isNoise (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) :
    IsNoise μ (history X hX) (noise X (linearDrift A X)) Sig where
  measurable := (h.isDrift hm).measurable_noise
  condExp_eq_zero := (h.isDrift hm).condExp_noise hm
  exists_moment := (h.isDrift hm).exists_integral_noise_rpow_le hm
  tendsto_cov i j := by
    have hD := h.isDrift hm
    obtain ⟨ℰ, -, hℰ, hℰ0⟩ := h.exists_error
    -- the bound in terms of `ℰ_n` and of the drift
    have hbound : ∀ n ≥ 1, ∫⁻ ω, ‖(μ[fun ω ↦ noise X (linearDrift A X) (n + 1) ω i *
        noise X (linearDrift A X) (n + 1) ω j | history X hX n]) ω - Sig i j‖ₑ ∂μ ≤
          ∫⁻ ω, ‖ℰ n ω‖ₑ ∂μ + ENNReal.ofReal (∫ ω, ‖linearDrift A X n ω‖ ^ 2 ∂μ) := by
      intro n hn
      have hD2 := (hD.memLp_two_drift hm n).integrable_norm_pow two_ne_zero
      rw [ofReal_integral_eq_lintegral_ofReal hD2 (ae_of_all _ fun _ ↦ by positivity),
        ← lintegral_add_right' _ hD2.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      refine lintegral_mono_ae ?_
      filter_upwards [hD.condExp_noise_mul hm n i j, hℰ n hn i j] with ω h1 h2
      have h3 : (μ[fun ω ↦ noise X (linearDrift A X) (n + 1) ω i *
          noise X (linearDrift A X) (n + 1) ω j | history X hX n]) ω - Sig i j =
            ℰ n ω i j - linearDrift A X n ω i * linearDrift A X n ω j := by
        rw [h1, h2]
        ring
      have h4 : ‖linearDrift A X n ω i * linearDrift A X n ω j‖ ≤ ‖linearDrift A X n ω‖ ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le _ i) (PiLp.norm_apply_le _ j) (norm_nonneg _)
          (norm_nonneg _)
      rw [h3]
      refine (enorm_sub_le).trans (add_le_add ?_ ?_)
      · rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (abs_entry_le_norm (ℰ n ω) i j)
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h4
    have hlim : Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂μ +
        ENNReal.ofReal (∫ ω, ‖linearDrift A X n ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (hD.tendsto_integral_linearDrift_sq hm h.pos_re h.lambdaMax_lt_one)
      rw [ENNReal.ofReal_zero] at h1
      simpa using hℰ0.add h1
    have hlim' : Tendsto (fun n ↦ ∫⁻ ω, ‖(μ[fun ω ↦ noise X (linearDrift A X) (n + 1) ω i *
        noise X (linearDrift A X) (n + 1) ω j | history X hX n]) ω - Sig i j‖ₑ ∂μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ zero_le)
        ((eventually_ge_atTop 1).mono fun n hn ↦ hbound n hn)
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim'
    refine h1.congr fun n ↦ ?_
    have h2 : Integrable (fun ω ↦ (μ[fun ω ↦ noise X (linearDrift A X) (n + 1) ω i *
        noise X (linearDrift A X) (n + 1) ω j | history X hX n]) ω - Sig i j) μ :=
      integrable_condExp.sub (integrable_const _)
    exact (integral_norm_eq_lintegral_enorm h2.aestronglyMeasurable).symm

end RWSD
