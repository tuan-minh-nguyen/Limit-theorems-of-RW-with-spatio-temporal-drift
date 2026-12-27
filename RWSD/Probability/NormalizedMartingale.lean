module

public import RWSD.Probability.NormalizedCLT
public import RWSD.Probability.WeightedArray
public import RWSD.SDE.Basic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # A martingale normalised by its covariance matrix

Let `U_1, U_2, …` be martingale differences in `ℝ^d` with
`∑_{k ≤ n} 𝔼[U_k U_kᵀ | ℱ_{k-1}] = n Sig + o(n)` for a positive definite matrix `Sig`, let
`M_n = U_1 + ⋯ + U_n`, and let `Λ_n = 𝔼[M_n M_nᵀ]`. We prove that `M_n / √n` converges in
distribution to `N(0, Sig)`. These are the last steps in the proof of Theorem 1.1(a) of the
manuscript:

* `Λ_n = n Sig + o(n)`, equation (9);
* `Λ_n^(-1/2) M_n` converges in distribution to `N(0, I)` by Corollary B.2;
* `n^(-1/2) Λ_n^(1/2) → Sig^(1/2)`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω}

/-! ### The square root of a matrix -/

section SquareRoot

open scoped MatrixOrder

variable {S : Matrix (Fin d) (Fin d) ℝ}

theorem posSemidef_sqrtMatrix (S : Matrix (Fin d) (Fin d) ℝ) : (sqrtMatrix S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)

theorem sqrtMatrix_mul_self (hS : S.PosSemidef) : sqrtMatrix S * sqrtMatrix S = S :=
  CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.2 hS)

theorem transpose_sqrtMatrix (S : Matrix (Fin d) (Fin d) ℝ) :
    (sqrtMatrix S).transpose = sqrtMatrix S := by
  have h := (posSemidef_sqrtMatrix S).1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- `(c S)^(1/2) = √c S^(1/2)`. -/
theorem sqrtMatrix_smul {c : ℝ} (hc : 0 ≤ c) (hS : S.PosSemidef) :
    sqrtMatrix (c • S) = √c • sqrtMatrix S := by
  refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.2 ((posSemidef_sqrtMatrix S).smul
    (Real.sqrt_nonneg c)))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc, sqrtMatrix_mul_self hS]

/-- The square root of a positive definite matrix is invertible. -/
theorem isUnit_sqrtMatrix (hS : S.PosDef) : IsUnit (sqrtMatrix S) := by
  have h := hS.isUnit
  rw [← sqrtMatrix_mul_self hS.posSemidef] at h
  exact isUnit_of_mul_isUnit_left h

/-- The square root is a continuous function on the positive semidefinite matrices. -/
theorem tendsto_sqrtMatrix {ι : Type*} {l : Filter ι} {F : ι → Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hF : ∀ i, (F i).PosSemidef) (h : Tendsto F l (𝓝 S)) :
    Tendsto (fun i ↦ sqrtMatrix (F i)) l (𝓝 (sqrtMatrix S)) := by
  have h1 := CFC.continuousOn_sqrt (A := Matrix (Fin d) (Fin d) ℝ) S
    (Matrix.nonneg_iff_posSemidef.2 hS)
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨h, Eventually.of_forall fun i ↦ Matrix.nonneg_iff_posSemidef.2 (hF i)⟩)

/-- `N(0, S)` is the law of `S^(1/2) Z`, where `Z` has the law `N(0, I)`. -/
theorem map_mulVec_sqrtMatrix (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian (0 : Vec d) 1).map (mulVec (sqrtMatrix S)) =
      multivariateGaussian 0 S := by
  rw [multivariateGaussian_zero_one, multivariateGaussian]
  congr 1
  funext x
  rw [zero_add]
  rfl

end SquareRoot

/-- `(n^(-1/2) G) C (n^(-1/2) G)ᵀ = G (C/n) Gᵀ`. -/
theorem inv_sqrt_smul_mul_mul_transpose {x : ℝ} (hx : 0 ≤ x) (G C : Matrix (Fin d) (Fin d) ℝ) :
    (√x)⁻¹ • G * C * ((√x)⁻¹ • G).transpose = G * (x⁻¹ • C) * G.transpose := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt hx, Matrix.mul_smul, Matrix.smul_mul]

/-- The inverse is continuous at invertible matrices. -/
theorem tendsto_matrix_inv {ι : Type*} {l : Filter ι} {F : ι → Matrix (Fin d) (Fin d) ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S) (h : Tendsto F l (𝓝 S)) :
    Tendsto (fun i ↦ (F i)⁻¹) l (𝓝 S⁻¹) := by
  obtain ⟨u, rfl⟩ := hS
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (NormedRing.inverse_continuousAt u).tendsto.comp h

/-- If `Y_n` converges in distribution to `N(0, I)` and `F_n → S^(1/2)`, then `F_n Y_n` converges in
distribution to `N(0, S)`. -/
theorem tendstoInDistribution_mulVec [IsProbabilityMeasure μ] {Y : ℕ → Ω → Vec d}
    (hY : TendstoInDistribution Y atTop id (fun _ ↦ μ) (multivariateGaussian 0 1))
    {F : ℕ → Matrix (Fin d) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F atTop (𝓝 (sqrtMatrix S))) :
    TendstoInDistribution (fun n ω ↦ mulVec (F n) (Y n ω)) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 S) := by
  have hg : Continuous fun x : Vec d × (Fin d → Fin d → ℝ) ↦ mulVec (Matrix.of x.2) x.1 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    fun_prop
  have hF' : TendstoInMeasure μ (fun n (_ : Ω) (i j : Fin d) ↦ F n i j) atTop
      fun _ i j ↦ sqrtMatrix S i j :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ hF)
  have h1 : TendstoInDistribution (fun n ω ↦ mulVec (F n) (Y n ω)) atTop (mulVec (sqrtMatrix S))
      (fun _ ↦ μ) (multivariateGaussian (0 : Vec d) 1) :=
    hY.continuous_comp_prodMk_of_tendstoInMeasure_const hg hF' fun n ↦ aemeasurable_const
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h2 : (⟨(multivariateGaussian (0 : Vec d) S).map id,
      Measure.isProbabilityMeasure_map aemeasurable_id⟩ : ProbabilityMeasure (Vec d)) =
        ⟨(multivariateGaussian (0 : Vec d) 1).map (mulVec (sqrtMatrix S)),
          Measure.isProbabilityMeasure_map h1.aemeasurable_limit⟩ := by
    apply Subtype.ext
    simp only [Measure.map_id]
    exact (map_mulVec_sqrtMatrix S).symm
  rw [h2]
  exact h1.tendsto

/-! ### The covariance matrices -/

/-- The covariance matrix `Λ_n = ∑_{k ≤ n} 𝔼[U_k U_kᵀ]` of the martingale `M_n = U_1 + ⋯ + U_n`. -/
@[expose] noncomputable def covMatrix (μ : Measure Ω) (U : ℕ → Ω → Vec d) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω i * U k ω j ∂μ

theorem posSemidef_covMatrix {U : ℕ → Ω → Vec d} (hU : ∀ k, MemLp (U k) 2 μ) (n : ℕ) :
    (covMatrix μ U n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [covMatrix, mul_comm]
  · have hi : ∀ k i j, Integrable (fun ω ↦ U k ω i * U k ω j) μ := fun k i j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hU k)).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hU k))
    have h1 : star x ⬝ᵥ (covMatrix μ U n).mulVec x =
        ∑ k ∈ Finset.Icc 1 n, ∫ ω, (∑ i, x i * U k ω i) ^ 2 ∂μ := by
      have h2 : ∀ k, ∫ ω, (∑ i, x i * U k ω i) ^ 2 ∂μ =
          ∑ i, ∑ j, x i * x j * ∫ ω, U k ω i * U k ω j ∂μ := fun k ↦ by
        have h3 : ∀ ω, (∑ i, x i * U k ω i) ^ 2 =
            ∑ i, ∑ j, x i * x j * (U k ω i * U k ω j) := fun ω ↦ by
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [h3]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi k i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ (hi k i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      simp only [h2]
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    exact Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

namespace IsNoise

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {U : ℕ → Ω → Vec d}
  {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- Equation (9) of the manuscript: `Λ_n = n Sig + o(n)`. -/
theorem tendsto_covMatrix (h : IsNoise μ ℱ U Sig) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • covMatrix μ U n) atTop (𝓝 Sig) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  have h1 : Tendsto (fun k : ℕ ↦ ∫ ω, U (k + 1) ω i * U (k + 1) ω j ∂μ) atTop (𝓝 (Sig i j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (h.tendsto_cov i j)
    have h2 : ∫ ω, U (k + 1) ω i * U (k + 1) ω j ∂μ - Sig i j =
        ∫ ω, ((μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω - Sig i j) ∂μ := by
      rw [integral_sub integrable_condExp (integrable_const _), integral_condExp (ℱ.le k)]
      simp
    rw [h2]
    exact norm_integral_le_integral_norm _
  refine h1.cesaro.congr fun n ↦ ?_
  simp [covMatrix, sum_Icc_one_eq_sum_range]

theorem isMartingaleDiff (h : IsNoise μ ℱ U Sig) : IsMartingaleDiff μ ℱ U :=
  ⟨h.measurable, h.memLp_two, h.condExp_eq_zero⟩

/-- `n^(-1/2) Λ_n^(1/2) → Sig^(1/2)`. -/
theorem tendsto_sqrtMatrix_covMatrix (h : IsNoise μ ℱ U Sig) (hSig : Sig.PosSemidef) :
    Tendsto (fun n : ℕ ↦ sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n)) atTop (𝓝 (sqrtMatrix Sig)) :=
  tendsto_sqrtMatrix hSig (fun n ↦ (posSemidef_covMatrix h.memLp_two n).smul (by positivity))
    h.tendsto_covMatrix

/-- For large `n` the matrix `F_n = n^(-1/2) Λ_n^(1/2)` is invertible, and
`Λ_n^(-1/2) = n^(-1/2) F_n⁻¹`. -/
theorem eventually_inv_sqrtMatrix_covMatrix (h : IsNoise μ ℱ U Sig) (hSig : Sig.PosDef) :
    ∀ᶠ n : ℕ in atTop, IsUnit (sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n)) ∧
      (sqrtMatrix (covMatrix μ U n))⁻¹ =
        (√n)⁻¹ • (sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n))⁻¹ := by
  filter_upwards [(h.tendsto_sqrtMatrix_covMatrix hSig.posSemidef).eventually
    (Units.isOpen.mem_nhds (isUnit_sqrtMatrix hSig)), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hP : ((n : ℝ)⁻¹ • covMatrix μ U n).PosSemidef :=
    (posSemidef_covMatrix h.memLp_two n).smul (by positivity)
  have e1 : sqrtMatrix (covMatrix μ U n) = √n • sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n) := by
    rw [← sqrtMatrix_smul hn0.le hP, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  refine ⟨hn, ?_⟩
  rw [e1]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hn)]

/-- `Λ_n^(-1/2) M_n` converges in distribution to `N(0, I)`, by Corollary B.2 of the manuscript. We
assume that `∑_{k ≤ n} 𝔼[U_k U_kᵀ | ℱ_{k-1}] = n Sig + o(n)` almost surely. -/
theorem tendstoInDistribution_inv_sqrtMatrix_mulVec (h : IsNoise μ ℱ U Sig) (hSig : Sig.PosDef)
    (hcov : ∀ i j, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) atTop (𝓝 (Sig i j))) :
    TendstoInDistribution (fun n ω ↦ mulVec (sqrtMatrix (covMatrix μ U n))⁻¹
      (∑ k ∈ Finset.Icc 1 n, U k ω)) atTop id (fun _ ↦ μ) (multivariateGaussian 0 1) := by
  have hSu := isUnit_sqrtMatrix hSig
  have hSd := (Matrix.isUnit_iff_isUnit_det _).1 hSu
  have hFinv := tendsto_matrix_inv hSu (h.tendsto_sqrtMatrix_covMatrix hSig.posSemidef)
  have hRF := h.eventually_inv_sqrtMatrix_covMatrix hSig
  generalize hR : (fun n ↦ (sqrtMatrix (covMatrix μ U n))⁻¹) = R at *
  replace hR : ∀ n, (sqrtMatrix (covMatrix μ U n))⁻¹ = R n := fun n ↦ congrFun hR n
  simp only [hR] at hRF ⊢
  generalize hF : (fun n : ℕ ↦ (sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n))⁻¹) = G at *
  replace hF : ∀ n : ℕ, (sqrtMatrix ((n : ℝ)⁻¹ • covMatrix μ U n))⁻¹ = G n := fun n ↦ congrFun hF n
  simp only [hF] at hRF
  have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hRn : ∀ᶠ n : ℕ in atTop, ‖R n‖ = (√n)⁻¹ * ‖G n‖ := by
    filter_upwards [hRF] with n hn
    rw [hn.2, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine h.isMartingaleDiff.tendstoInDistribution_mulVec_sum (fun ε hε a c ↦ ?_) fun a c ↦ ?_
  · -- the conditional Lindeberg condition
    have hb : Tendsto (fun n ↦ ‖R n‖) atTop (𝓝 0) := by
      have h1 := hinv.mul hFinv.norm
      rw [zero_mul] at h1
      exact h1.congr' (hRn.mono fun n hn ↦ hn.symm)
    obtain ⟨C, hC⟩ : ∃ C, ∀ n : ℕ, (n : ℝ) * ‖R n‖ ^ 2 ≤ C := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖R n‖ ^ 2) atTop (𝓝 (‖(sqrtMatrix Sig)⁻¹‖ ^ 2)) := by
        refine (hFinv.norm.pow 2).congr' ?_
        filter_upwards [hRn, eventually_ge_atTop 1] with n hn hn1
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        rw [hn, mul_pow, inv_pow, Real.sq_sqrt hn0.le, ← mul_assoc, mul_inv_cancel₀ hn0.ne',
          one_mul]
      obtain ⟨C, hC⟩ := h1.bddAbove_range
      exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
    refine (h.tendstoInMeasure_lindeberg (B := fun n _ ↦ R n) (r := fun n ↦ n) hb
      (fun n k _ ↦ le_rfl) (C := C) (fun n ↦ ?_) hε a c).congr_left fun n ↦
        h.isMartingaleDiff.sum_condExp_indicator_mulVec_mul (R n) (fun k ↦ measurableSet_lt
          measurable_const ((measurable_mulVec _).comp (h.measurable' (k + 1))).norm) n a c
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact hC n
  · -- the conditional covariance matrices
    have h1 : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        (μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) atTop (𝓝 (Sig i j)) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hcov i j
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
    · have h2 := h.isMartingaleDiff.sum_condExp_indicator_mulVec_mul (R n)
        (fun _ ↦ MeasurableSet.univ) n a c
      simp only [Set.indicator_univ] at h2
      exact (integrable_finsetSum _ fun i _ ↦ integrable_condExp).aestronglyMeasurable.congr h2
    · filter_upwards [h1] with ω hω
      have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • Matrix.of fun i j ↦ ∑ k ∈ Finset.range n,
          (μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) atTop (𝓝 Sig) :=
        tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hω i j
      have hFt : Tendsto (fun n ↦ (G n).transpose) atTop (𝓝 (sqrtMatrix Sig)⁻¹.transpose) :=
        (continuous_id.matrix_transpose.tendsto (sqrtMatrix Sig)⁻¹).comp hFinv
      have h4 := (hFinv.mul h3).mul hFt
      have h5 : (sqrtMatrix Sig)⁻¹ * Sig * (sqrtMatrix Sig)⁻¹.transpose = 1 := by
        nth_rw 2 [← sqrtMatrix_mul_self hSig.posSemidef]
        rw [Matrix.transpose_nonsing_inv, transpose_sqrtMatrix, ← mul_assoc,
          Matrix.nonsing_inv_mul _ hSd, one_mul, Matrix.mul_nonsing_inv _ hSd]
      rw [h5] at h4
      have h7 : Tendsto (fun n : ℕ ↦ (G n * ((n : ℝ)⁻¹ • Matrix.of fun i j ↦
          ∑ k ∈ Finset.range n, (μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) *
            (G n).transpose) a c) atTop (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) a c)) :=
        ((continuous_apply_apply a c).tendsto _).comp h4
      refine h7.congr' ?_
      filter_upwards [hRF] with n hn
      rw [hn.2, inv_sqrt_smul_mul_mul_transpose (Nat.cast_nonneg n)]

/-- **The central limit theorem for the martingale** `M_n = U_1 + ⋯ + U_n` in the proof of Theorem
1.1(a) of the manuscript. It follows from the convergence of `Λ_n^(-1/2) M_n`, because
`n^(-1/2) Λ_n^(1/2) → Sig^(1/2)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum (h : IsNoise μ ℱ U Sig) (hSig : Sig.PosDef)
    (hcov : ∀ i j, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      (μ[fun ω ↦ U (k + 1) ω i * U (k + 1) ω j | ℱ k]) ω) atTop (𝓝 (Sig i j))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • ∑ k ∈ Finset.Icc 1 n, U k ω) atTop id
      (fun _ ↦ μ) (multivariateGaussian 0 Sig) := by
  have hclt := h.tendstoInDistribution_inv_sqrtMatrix_mulVec hSig hcov
  have hFS := h.tendsto_sqrtMatrix_covMatrix hSig.posSemidef
  have hRF := h.eventually_inv_sqrtMatrix_covMatrix hSig
  have hMm : ∀ n, Measurable fun ω ↦ ∑ k ∈ Finset.Icc 1 n, U k ω := fun n ↦
    Finset.measurable_fun_sum _ fun k _ ↦ h.measurable' k
  -- multiplication by `F_n = n^(-1/2) Λ_n^(1/2)`
  have h2 := tendstoInDistribution_mulVec hclt hFS
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h2 ?_ fun n ↦
    (Measurable.const_smul (M := ℝ) (hMm n) _).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ((Measurable.const_smul (M := ℝ) (hMm n) _).sub
    ((measurable_mulVec _).comp ((measurable_mulVec _).comp (hMm n)))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hRF] with n hn
  rw [Pi.sub_apply, Pi.sub_apply, mulVec_mulVec, hn.2, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hn.1), smul_mulVec, one_mulVec,
    sub_self]
  rfl

end IsNoise

end RWSD
