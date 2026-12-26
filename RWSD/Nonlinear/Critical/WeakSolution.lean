module

public import RWSD.MulVec
public import RWSD.Nonlinear.Critical.MartingaleCharacter
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # From the martingale problem to the stochastic differential equation

Let `Q` be a solution of the martingale problem for the operator `ℒ` on the path space, with bounded
second moments. We show that the canonical process `Y`, together with

`B_t = Sig^(-1/2) (Y_t - Y_0 - ∫_0^t F(Y_u) du)`,

is a weak solution of the equation `dY_t = F(Y_t) dt + Sig^(1/2) dB_t`. The manuscript refers to
Ethier and Kurtz, *Markov Processes*, for the equivalence of the martingale problem and the
equation. Since the diffusion matrix is constant, the equivalence follows directly from the
characteristic functions of the increments of `B`, which are computed in
`IsMartingaleSolution.setIntegral_exp_driftIncrement`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace RWSD

variable {d : ℕ} {α : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-! ### The square root of the covariance matrix -/

private theorem sqrtMatrix_mul_sqrtMatrix (hSig : Sig.PosDef) :
    sqrtMatrix Sig * sqrtMatrix Sig = Sig := by
  open scoped MatrixOrder in
  exact CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg

private theorem transpose_sqrtMatrix (Sig : Matrix (Fin d) (Fin d) ℝ) :
    (sqrtMatrix Sig).transpose = sqrtMatrix Sig := by
  open scoped MatrixOrder in
  have h1 : IsSelfAdjoint (CFC.sqrt Sig) := (CFC.sqrt_nonneg Sig).isSelfAdjoint
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h1

private theorem sqrtMatrix_mul_inv (hSig : Sig.PosDef) :
    sqrtMatrix Sig * (sqrtMatrix Sig)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  have h1 : (sqrtMatrix Sig).det * (sqrtMatrix Sig).det = Sig.det := by
    rw [← Matrix.det_mul, sqrtMatrix_mul_sqrtMatrix hSig]
  rw [isUnit_iff_ne_zero]
  intro h2
  rw [h2, mul_zero] at h1
  exact hSig.det_pos.ne h1

private theorem inner_mulVec_left (M : Matrix (Fin d) (Fin d) ℝ) (x y : Vec d) :
    ⟪mulVec M x, y⟫ = ⟪x, mulVec M.transpose y⟫ := by
  simp only [PiLp.inner_apply, mulVec_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private theorem halfCov_eq_inner (Sig : Matrix (Fin d) (Fin d) ℝ) (ξ : Vec d) :
    halfCov Sig ξ = 1 / 2 * ⟪ξ, mulVec Sig ξ⟫ := by
  simp only [halfCov, PiLp.inner_apply, mulVec_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `v(Sig^(-1/2) η) = ‖η‖² / 2`. -/
private theorem halfCov_inv_sqrtMatrix (hSig : Sig.PosDef) (η : Vec d) :
    halfCov Sig (mulVec (sqrtMatrix Sig)⁻¹ η) = 1 / 2 * ‖η‖ ^ 2 := by
  have h1 : mulVec Sig (mulVec (sqrtMatrix Sig)⁻¹ η) = mulVec (sqrtMatrix Sig) η := by
    rw [mulVec_mulVec]
    nth_rw 1 [← sqrtMatrix_mul_sqrtMatrix hSig]
    rw [Matrix.mul_assoc, sqrtMatrix_mul_inv hSig, Matrix.mul_one]
  rw [halfCov_eq_inner, h1, real_inner_comm, inner_mulVec_left, transpose_sqrtMatrix, mulVec_mulVec,
    sqrtMatrix_mul_inv hSig, one_mulVec, real_inner_self_eq_norm_sq]

/-! ### The Brownian motion -/

/-- The process `B_t = Sig^(-1/2) (Y_t - Y_0 - ∫_0^t F(Y_u) du)` on the path space. -/
noncomputable def limitNoise (α : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0)
    (w : C(ℝ≥0, Vec d)) : Vec d :=
  mulVec (sqrtMatrix Sig)⁻¹ (driftIncrement α 0 t w)

theorem driftIncrement_sub (hα : 0 < α) (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) :
    driftIncrement α 0 t w - driftIncrement α 0 s w = driftIncrement α s t w := by
  have hF : Continuous fun u : ℝ ↦ limitDrift α (w u.toNNReal) :=
    (DiffusionScheme.continuous_limitDrift hα).comp (w.continuous.comp continuous_real_toNNReal)
  simp only [driftIncrement]
  rw [← intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable 0 t)
    (hF.intervalIntegrable 0 s), NNReal.coe_zero]
  abel

theorem limitNoise_sub (hα : 0 < α) (s t : ℝ≥0) (w : C(ℝ≥0, Vec d)) :
    limitNoise α Sig t w - limitNoise α Sig s w =
      mulVec (sqrtMatrix Sig)⁻¹ (driftIncrement α s t w) := by
  rw [limitNoise, limitNoise, ← mulVec_sub, driftIncrement_sub hα]

theorem measurable_limitNoise (hα : 0 < α) (t : ℝ≥0) :
    Measurable[pathFiltration d t] (limitNoise (d := d) α Sig t) :=
  (measurable_mulVec _).comp (stronglyMeasurable_driftIncrement hα zero_le).measurable

theorem continuous_limitNoise (hα : 0 < α) (w : C(ℝ≥0, Vec d)) :
    Continuous fun t ↦ limitNoise α Sig t w := by
  have hF : Continuous fun u : ℝ ↦ limitDrift α (w u.toNNReal) :=
    (DiffusionScheme.continuous_limitDrift hα).comp (w.continuous.comp continuous_real_toNNReal)
  have h1 : Continuous fun t : ℝ≥0 ↦ ∫ u in ((0 : ℝ≥0) : ℝ)..t, limitDrift α (w u.toNNReal) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hF.intervalIntegrable a b) _).comp
      NNReal.continuous_coe
  exact (continuous_mulVec _).comp ((w.continuous.sub continuous_const).sub h1)

/-- The characteristic function of `N(0, r I)`. -/
theorem charFun_multivariateGaussian_smul_one {r : ℝ} (hr : 0 ≤ r) (η : Vec d) :
    charFun (multivariateGaussian 0 (r • (1 : Matrix (Fin d) (Fin d) ℝ))) η =
      Complex.exp (-(r * (1 / 2 * ‖η‖ ^ 2) : ℝ)) := by
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hr)]
  congr 1
  have h1 : η.ofLp ⬝ᵥ (r • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec η.ofLp = r * ‖η‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [h1, inner_zero_right]
  push_cast
  ring

section Solution

variable {Q : Measure C(ℝ≥0, Vec d)} [IsProbabilityMeasure Q] {K : ℝ}

/-- For `s ≤ t` and every event `A` of the past at the time `s` the image of the restriction of `Q`
to `A` under `B_t - B_s` is `Q(A) N(0, (t - s) I)`. -/
theorem IsMartingaleSolution.map_restrict_limitNoise_sub (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, Vec d)} (hA : MeasurableSet[pathFiltration d s] A) :
    (Q.restrict A).map (fun w ↦ limitNoise α Sig t w - limitNoise α Sig s w) =
      Q A • multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hm : Measurable fun w : C(ℝ≥0, Vec d) ↦ limitNoise α Sig t w - limitNoise α Sig s w :=
    ((measurable_limitNoise hα t).mono ((pathFiltration d).le t) le_rfl).sub
      ((measurable_limitNoise hα s).mono ((pathFiltration d).le s) le_rfl)
  have h1 : IsFiniteMeasure
      ((Q.restrict A).map fun w ↦ limitNoise α Sig t w - limitNoise α Sig s w) :=
    Measure.isFiniteMeasure_map _ _
  have h2 : IsFiniteMeasure
      (Q A • multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine Measure.ext_of_charFun (funext fun η ↦ ?_)
  have h3 := hQ.setIntegral_exp_driftIncrement hα hα1 hK0 hK (mulVec (sqrtMatrix Sig)⁻¹ η) hst hA
  rw [halfCov_inv_sqrtMatrix hSig] at h3
  have h4 : ∀ w, ⟪limitNoise α Sig t w - limitNoise α Sig s w, η⟫ =
      ⟪driftIncrement α s t w, mulVec (sqrtMatrix Sig)⁻¹ η⟫ := by
    intro w
    rw [limitNoise_sub hα, inner_mulVec_left, Matrix.transpose_nonsing_inv, transpose_sqrtMatrix]
  have hc : Continuous fun x : Vec d ↦ Complex.exp ((⟪x, η⟫ : ℝ) * Complex.I) :=
    continuous_expInner η
  rw [charFun_apply, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp_rw [h4]
  rw [h3, charFun_apply, integral_smul_measure, ← charFun_apply,
    charFun_multivariateGaussian_smul_one hts, Complex.real_smul, mul_comm]
  rfl

/-- The process `B` is a Brownian motion with respect to the filtration of the canonical process. -/
theorem IsMartingaleSolution.isBrownianMotion_limitNoise (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) :
    IsBrownianMotion Q (pathFiltration d) (limitNoise α Sig) where
  measurable := measurable_limitNoise hα
  ae_continuous := ae_of_all _ (continuous_limitNoise hα)
  ae_zero := ae_of_all _ fun w ↦ by
    rw [limitNoise, driftIncrement, sub_self, intervalIntegral.integral_same, sub_zero, mulVec_zero]
  map_sub s t hst := by
    have h1 := hQ.map_restrict_limitNoise_sub hα hα1 hSig hK0 hK hst MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at h1
  indep_sub s t hst := by
    have hm : Measurable fun w : C(ℝ≥0, Vec d) ↦ limitNoise α Sig t w - limitNoise α Sig s w :=
      ((measurable_limitNoise hα t).mono ((pathFiltration d).le t) le_rfl).sub
        ((measurable_limitNoise hα s).mono ((pathFiltration d).le s) le_rfl)
    have h1 := hQ.map_restrict_limitNoise_sub hα hα1 hSig hK0 hK hst MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, one_smul] at h1
    rw [Indep_iff]
    rintro _ A ⟨B, hB, rfl⟩ hA
    have h2 := congrArg (fun ν ↦ ν B)
      (hQ.map_restrict_limitNoise_sub hα hα1 hSig hK0 hK hst hA)
    simp only [Measure.smul_apply, smul_eq_mul] at h2
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), ← h1, Measure.map_apply hm hB]
      at h2
    rw [h2, mul_comm]

/-- The second part of **Lemma 3.7** of the manuscript: under a solution `Q` of the martingale
problem with bounded second moments the canonical process is a weak solution of
`dY_t = (-Y_t/2 + H(Y_t)) dt + Sig^(1/2) dB_t`. -/
theorem IsMartingaleSolution.isWeakSolution (hQ : IsMartingaleSolution α Sig Q)
    (hα : 0 < α) (hα1 : α < 1) (hSig : Sig.PosDef) (hK0 : 0 ≤ K)
    (hK : ∀ u : ℝ≥0, ∫⁻ w, ENNReal.ofReal ((1 + ‖w u‖) ^ 2) ∂Q ≤ ENNReal.ofReal K) :
    IsWeakSolution Q (pathFiltration d) (limitDrift α) (sqrtMatrix Sig)
      (fun (t : ℝ≥0) (w : C(ℝ≥0, Vec d)) ↦ w t) (limitNoise α Sig) where
  brownian := hQ.isBrownianMotion_limitNoise hα hα1 hSig hK0 hK
  measurable t := measurable_eval_pathFiltration le_rfl
  ae_continuous := ae_of_all _ fun w ↦ w.continuous
  ae_eq := ae_of_all _ fun w t ↦ by
    rw [limitNoise, mulVec_mulVec, sqrtMatrix_mul_inv hSig, one_mulVec, driftIncrement,
      NNReal.coe_zero]
    abel

end Solution

end RWSD
