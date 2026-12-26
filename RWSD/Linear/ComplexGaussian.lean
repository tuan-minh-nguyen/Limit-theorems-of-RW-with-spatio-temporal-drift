module

public import RWSD.Linear.Normalization
public import RWSD.Linear.WeightArray
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Gaussian vectors with a complex component

If the Jordan basis `Q` in Theorem 1.2(c) or in Theorem 1.3 of the manuscript is an arbitrary
complex matrix, then `D_n = Q diag(…) Q⁻¹` is a complex matrix and `D_n⁻¹ n^(-A_c) Pc S_n` is a
complex random vector. Its limit is a centred Gaussian vector `Z` with values in `ℂ^c`, that is, the
real vector `(Re Z, Im Z)` is Gaussian, and the covariance matrix `Q 𝒱 Q*` is `𝔼[Z Z*]`.

* `IsComplexGaussian γ C P` means that `γ` is the law of a centred Gaussian vector `Z` with values
  in `ℂ^c` such that `𝔼[Z Z*] = C` and `𝔼[Z Zᵀ] = P`.
* `IsBlockGaussian γ Ξs Ξc Ξu` means that `γ` is the law of a centred Gaussian vector `(Zs, Zc, Zu)`
  with values in `ℝ^s × ℂ^c × ℝ^u` whose covariance matrix is `diag(Ξs, Ξc, Ξu)`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

variable {ι κ ιs ιc ιu : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ιs]
  [DecidableEq ιs] [Fintype ιc] [DecidableEq ιc] [Fintype ιu] [DecidableEq ιu]

/-- The product `Z x` of a complex matrix and a real vector. -/
@[expose] noncomputable def complexMulVec (Z : Matrix κ ι ℂ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (Z.mulVec fun j ↦ (x j : ℂ))

/-- The measure `γ` is the law of a centred Gaussian vector `Z` with values in `ℂ^c` such that
`𝔼[Z Z*] = C` and `𝔼[Z Zᵀ] = P`. -/
structure IsComplexGaussian (γ : Measure (EuclideanSpace ℂ ιc)) (C P : Matrix ιc ιc ℂ) : Prop where
  isGaussian : IsGaussian γ
  integral_eq_zero : ∫ z, z ∂γ = 0
  covariance : ∀ i j, ∫ z, z i * conj (z j) ∂γ = C i j
  pseudoCovariance : ∀ i j, ∫ z, z i * z j ∂γ = P i j

/-- The measure `γ` is the law of a centred Gaussian vector `(Zs, Zc, Zu)` with values in
`ℝ^s × ℂ^c × ℝ^u` such that `𝔼[Zs Zsᵀ] = Ξs`, `𝔼[Zc Zc*] = Ξc`, `𝔼[Zu Zuᵀ] = Ξu` and all mixed
covariances are zero. -/
structure IsBlockGaussian
    (γ : Measure (EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc × EuclideanSpace ℝ ιu))
    (Ξs : Matrix ιs ιs ℝ) (Ξc : Matrix ιc ιc ℂ) (Ξu : Matrix ιu ιu ℝ) : Prop where
  isGaussian : IsGaussian γ
  integral_eq_zero : ∫ z, z ∂γ = 0
  stable : ∀ i j, ∫ z, z.1 i * z.1 j ∂γ = Ξs i j
  center : ∀ i j, ∫ z, z.2.1 i * conj (z.2.1 j) ∂γ = Ξc i j
  unstable : ∀ i j, ∫ z, z.2.2 i * z.2.2 j ∂γ = Ξu i j
  stable_center : ∀ i j, ∫ z, (z.1 i : ℂ) * z.2.1 j ∂γ = 0
  stable_unstable : ∀ i j, ∫ z, z.1 i * z.2.2 j ∂γ = 0
  center_unstable : ∀ i j, ∫ z, z.2.1 i * (z.2.2 j : ℂ) ∂γ = 0

/-! ### Second moments of a Gaussian vector -/

theorem integrable_mul_multivariateGaussian (S : Matrix ι ι ℝ) (a b : ι) :
    Integrable (fun x ↦ x a * x b) (multivariateGaussian 0 S) := by
  have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' h).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' h)

theorem integral_mul_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b : ι) :
    ∫ x, x a * x b ∂(multivariateGaussian 0 S) = S a b := by
  have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
  have h0 : ∀ a : ι, ∫ x, x a ∂(multivariateGaussian (0 : EuclideanSpace ℝ ι) S) = 0 := fun a ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (h.integrable one_le_two)
    simp only [id_eq, integral_id_multivariateGaussian, map_zero] at h1
    exact h1
  have ha : MemLp (fun x : EuclideanSpace ℝ ι ↦ x a) 2 (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' h
  have hb : MemLp (fun x : EuclideanSpace ℝ ι ↦ x b) 2 (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' h
  have h2 := covariance_eval_multivariateGaussian (μ := 0) hS a b
  rw [covariance_eq_sub ha hb, h0 a, zero_mul, sub_zero] at h2
  exact h2

theorem integral_ofReal_add_ofReal_mul_I {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ x, ((f x : ℂ) + (g x : ℂ) * Complex.I) ∂ν =
      ((∫ x, f x ∂ν : ℝ) : ℂ) + ((∫ x, g x ∂ν : ℝ) : ℂ) * Complex.I := by
  rw [integral_add hf.ofReal (hg.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

/-- `𝔼[(X_a + i X_b) (X_a' - i X_b')]` for a centred Gaussian vector `X` with the covariance matrix
`S`. -/
theorem integral_complex_mul_conj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b a' b' : ι) :
    ∫ x : EuclideanSpace ℝ ι, ((x a : ℂ) + (x b : ℂ) * Complex.I) *
        conj ((x a' : ℂ) + (x b' : ℂ) * Complex.I) ∂(multivariateGaussian 0 S) =
      ((S a a' + S b b' : ℝ) : ℂ) + ((S b a' - S a b' : ℝ) : ℂ) * Complex.I := by
  have hE := integral_mul_multivariateGaussian hS
  have hI := integrable_mul_multivariateGaussian S
  have h1 : ∀ x : EuclideanSpace ℝ ι, ((x a : ℂ) + (x b : ℂ) * Complex.I) *
      conj ((x a' : ℂ) + (x b' : ℂ) * Complex.I) =
        ((x a * x a' + x b * x b' : ℝ) : ℂ) + ((x b * x a' - x a * x b' : ℝ) : ℂ) * Complex.I :=
    fun x ↦ by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination (-(x b : ℂ) * (x b' : ℂ)) * Complex.I_sq
  refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
  refine (integral_ofReal_add_ofReal_mul_I
    (f := fun x : EuclideanSpace ℝ ι ↦ x a * x a' + x b * x b')
    (g := fun x : EuclideanSpace ℝ ι ↦ x b * x a' - x a * x b')
    ((hI _ _).add (hI _ _)) ((hI _ _).sub (hI _ _))).trans ?_
  rw [integral_add (hI _ _) (hI _ _), integral_sub (hI _ _) (hI _ _), hE, hE, hE, hE]

/-- `𝔼[(X_a + i X_b) (X_a' + i X_b')]` for a centred Gaussian vector `X` with the covariance matrix
`S`. -/
theorem integral_complex_mul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b a' b' : ι) :
    ∫ x : EuclideanSpace ℝ ι, ((x a : ℂ) + (x b : ℂ) * Complex.I) *
        ((x a' : ℂ) + (x b' : ℂ) * Complex.I) ∂(multivariateGaussian 0 S) =
      ((S a a' - S b b' : ℝ) : ℂ) + ((S b a' + S a b' : ℝ) : ℂ) * Complex.I := by
  have hE := integral_mul_multivariateGaussian hS
  have hI := integrable_mul_multivariateGaussian S
  have h1 : ∀ x : EuclideanSpace ℝ ι, ((x a : ℂ) + (x b : ℂ) * Complex.I) *
      ((x a' : ℂ) + (x b' : ℂ) * Complex.I) =
        ((x a * x a' - x b * x b' : ℝ) : ℂ) + ((x b * x a' + x a * x b' : ℝ) : ℂ) * Complex.I :=
    fun x ↦ by
      push_cast
      linear_combination ((x b : ℂ) * (x b' : ℂ)) * Complex.I_sq
  refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
  refine (integral_ofReal_add_ofReal_mul_I
    (f := fun x : EuclideanSpace ℝ ι ↦ x a * x a' - x b * x b')
    (g := fun x : EuclideanSpace ℝ ι ↦ x b * x a' + x a * x b')
    ((hI _ _).sub (hI _ _)) ((hI _ _).add (hI _ _))).trans ?_
  rw [integral_sub (hI _ _) (hI _ _), integral_add (hI _ _) (hI _ _), hE, hE, hE, hE]

omit [Fintype ι] [DecidableEq ι] in
theorem reImCov_conj_eq [Fintype ι] (C P : Matrix ι ι ℂ) (i j : ι) :
    ((reImCov C P (Sum.inl i) (Sum.inl j) + reImCov C P (Sum.inr i) (Sum.inr j) : ℝ) : ℂ) +
      ((reImCov C P (Sum.inr i) (Sum.inl j) - reImCov C P (Sum.inl i) (Sum.inr j) : ℝ) : ℂ) *
        Complex.I = C i j := by
  have e1 : reImCov C P (Sum.inl i) (Sum.inl j) = 1 / 2 * ((C i j).re + (P i j).re) := rfl
  have e2 : reImCov C P (Sum.inr i) (Sum.inr j) = 1 / 2 * ((C i j).re - (P i j).re) := rfl
  have e3 : reImCov C P (Sum.inr i) (Sum.inl j) = 1 / 2 * ((C i j).im + (P i j).im) := rfl
  have e4 : reImCov C P (Sum.inl i) (Sum.inr j) = 1 / 2 * ((P i j).im - (C i j).im) := rfl
  rw [e1, e2, e3, e4]
  conv_rhs => rw [← Complex.re_add_im (C i j)]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem reImCov_eq [Fintype ι] (C P : Matrix ι ι ℂ) (i j : ι) :
    ((reImCov C P (Sum.inl i) (Sum.inl j) - reImCov C P (Sum.inr i) (Sum.inr j) : ℝ) : ℂ) +
      ((reImCov C P (Sum.inr i) (Sum.inl j) + reImCov C P (Sum.inl i) (Sum.inr j) : ℝ) : ℂ) *
        Complex.I = P i j := by
  have e1 : reImCov C P (Sum.inl i) (Sum.inl j) = 1 / 2 * ((C i j).re + (P i j).re) := rfl
  have e2 : reImCov C P (Sum.inr i) (Sum.inr j) = 1 / 2 * ((C i j).re - (P i j).re) := rfl
  have e3 : reImCov C P (Sum.inr i) (Sum.inl j) = 1 / 2 * ((C i j).im + (P i j).im) := rfl
  have e4 : reImCov C P (Sum.inl i) (Sum.inr j) = 1 / 2 * ((P i j).im - (C i j).im) := rfl
  rw [e1, e2, e3, e4]
  conv_rhs => rw [← Complex.re_add_im (P i j)]
  push_cast
  ring

/-! ### The complex vector `x + i y` -/

/-- The real linear map `(x, y) ↦ x + i y` from `ℝ^κ × ℝ^κ` to `ℂ^κ`. -/
@[expose] noncomputable def toComplexVec (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ (κ ⊕ κ) →L[ℝ] EuclideanSpace ℂ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z (Sum.inl i) : ℂ) + (z (Sum.inr i) : ℂ) * Complex.I
      map_add' := fun x y ↦ by
        ext i
        simp
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp
        ring }

omit [DecidableEq κ] in
theorem toComplexVec_apply (z : EuclideanSpace ℝ (κ ⊕ κ)) (i : κ) :
    toComplexVec κ z i = (z (Sum.inl i) : ℂ) + (z (Sum.inr i) : ℂ) * Complex.I := rfl

omit [DecidableEq κ] [DecidableEq ι] in
/-- If the rows of a real matrix are the real and the imaginary parts of the rows of `Z`, then the
complex vector that belongs to its product with `x` is `Z x`. -/
theorem toComplexVec_mulVec (Z : Matrix κ ι ℂ) (x : EuclideanSpace ℝ ι) :
    toComplexVec κ (mulVec (reImRows Z) x) = complexMulVec Z x := by
  ext i
  have h1 : (complexMulVec Z x) i = ∑ j, Z i j * (x j : ℂ) := rfl
  have h2 : (mulVec (reImRows Z) x) (Sum.inl i) = ∑ j, (Z i j).re * x j := rfl
  have h3 : (mulVec (reImRows Z) x) (Sum.inr i) = ∑ j, (Z i j).im * x j := rfl
  rw [toComplexVec_apply, h1, h2, h3, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  nth_rw 3 [← Complex.re_add_im (Z i j)]
  push_cast
  ring

/-- The image of a centred real Gaussian vector with the covariance matrix `reImCov C P` is a
centred Gaussian vector `Z` with values in `ℂ^c` such that `𝔼[Z Z*] = C` and `𝔼[Z Zᵀ] = P`. -/
theorem isComplexGaussian_map {C P : Matrix ιc ιc ℂ} (hS : (reImCov C P).PosSemidef) :
    IsComplexGaussian ((multivariateGaussian 0 (reImCov C P)).map (toComplexVec ιc)) C P := by
  have hF := (toComplexVec ιc).continuous
  have c1 : ∀ i, Continuous fun z : EuclideanSpace ℂ ιc ↦ z i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
  have hmap : ∀ {f : EuclideanSpace ℂ ιc → ℂ}, Continuous f →
      ∫ z, f z ∂((multivariateGaussian 0 (reImCov C P)).map (toComplexVec ιc)) =
        ∫ x, f (toComplexVec ιc x) ∂(multivariateGaussian 0 (reImCov C P)) := fun hf ↦
    integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable
  refine ⟨inferInstance, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine (integral_map hF.measurable.aemeasurable continuous_id.aestronglyMeasurable).trans ?_
    have h1 := (toComplexVec ιc).integral_comp_comm
      ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (reImCov C P))).integrable one_le_two)
    simp only [id_eq, integral_id_multivariateGaussian, map_zero] at h1
    exact h1
  · refine (hmap ((c1 i).mul (Complex.continuous_conj.comp (c1 j)))).trans ?_
    exact (integral_complex_mul_conj hS (Sum.inl i) (Sum.inr i) (Sum.inl j) (Sum.inr j)).trans
      (reImCov_conj_eq C P i j)
  · refine (hmap ((c1 i).mul (c1 j))).trans ?_
    exact (integral_complex_mul hS (Sum.inl i) (Sum.inr i) (Sum.inl j) (Sum.inr j)).trans
      (reImCov_eq C P i j)

/-! ### The limit law in Theorem 1.3 -/

/-- The real linear map `(x, (y, y'), z) ↦ (x, y + i y', z)`. -/
@[expose] noncomputable def toBlockVec (ιs ιc ιu : Type*) [Fintype ιs] [Fintype ιc] [Fintype ιu] :
    EuclideanSpace ℝ (ιs ⊕ ((ιc ⊕ ιc) ⊕ ιu)) →L[ℝ]
      EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc × EuclideanSpace ℝ ιu :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.toLp 2 fun i ↦ z (Sum.inl i),
        toComplexVec ιc (WithLp.toLp 2 fun i ↦ z (Sum.inr (Sum.inl i))),
        WithLp.toLp 2 fun i ↦ z (Sum.inr (Sum.inr i)))
      map_add' := fun x y ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          simp
        · simp only [Prod.snd_add, Prod.fst_add]
          rw [← map_add]
          congr 1
        · ext i
          simp
      map_smul' := fun c x ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i
          simp
        · simp only [RingHom.id_apply, Prod.smul_snd, Prod.smul_fst]
          rw [← map_smul]
          congr 1
        · ext i
          simp }

omit [DecidableEq ιs] [DecidableEq ιc] [DecidableEq ιu] in
theorem toBlockVec_appendVec (x : EuclideanSpace ℝ ιs) (y : EuclideanSpace ℝ (ιc ⊕ ιc))
    (z : EuclideanSpace ℝ ιu) :
    toBlockVec ιs ιc ιu (appendVec x (appendVec y z)) = (x, toComplexVec ιc y, z) := rfl

omit [DecidableEq ιs] [DecidableEq ιc] [DecidableEq ιu] in
theorem integral_map_toBlockVec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ν : Measure (EuclideanSpace ℝ (ιs ⊕ ((ιc ⊕ ιc) ⊕ ιu))))
    {f : EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc × EuclideanSpace ℝ ιu → G} (hf : Continuous f) :
    ∫ z, f z ∂(ν.map (toBlockVec ιs ιc ιu)) = ∫ x, f (toBlockVec ιs ιc ιu x) ∂ν :=
  integral_map (toBlockVec ιs ιc ιu).continuous.measurable.aemeasurable hf.aestronglyMeasurable

/-- The image of a centred real Gaussian vector with the covariance matrix
`diag(Ξs, reImCov C P, Ξu)` is a centred Gaussian vector with a complex component and the covariance
matrix `diag(Ξs, C, Ξu)`. -/
theorem isBlockGaussian_map {Ξs : Matrix ιs ιs ℝ} {C P : Matrix ιc ιc ℂ} {Ξu : Matrix ιu ιu ℝ}
    (hS : (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov C P) 0 0 Ξu)).PosSemidef) :
    IsBlockGaussian ((multivariateGaussian 0
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov C P) 0 0 Ξu))).map
        (toBlockVec ιs ιc ιu)) Ξs C Ξu := by
  set S := Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov C P) 0 0 Ξu) with hSdef
  have hE := integral_mul_multivariateGaussian hS
  have hI := integrable_mul_multivariateGaussian S
  have c1 : ∀ i, Continuous fun z : EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc ×
      EuclideanSpace ℝ ιu ↦ z.1 i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have c2 : ∀ i, Continuous fun z : EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc ×
      EuclideanSpace ℝ ιu ↦ z.2.1 i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp (continuous_fst.comp continuous_snd)
  have c3 : ∀ i, Continuous fun z : EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc ×
      EuclideanSpace ℝ ιu ↦ z.2.2 i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_snd)
  refine ⟨inferInstance, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_⟩
  · refine (integral_map_toBlockVec _ continuous_id).trans ?_
    have h1 := (toBlockVec ιs ιc ιu).integral_comp_comm
      ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).integrable one_le_two)
    simp only [id_eq, integral_id_multivariateGaussian, map_zero] at h1
    exact h1
  · refine (integral_map_toBlockVec _ ((c1 i).mul (c1 j))).trans ?_
    exact hE (Sum.inl i) (Sum.inl j)
  · refine (integral_map_toBlockVec _ ((c2 i).mul (Complex.continuous_conj.comp (c2 j)))).trans ?_
    exact (integral_complex_mul_conj hS (Sum.inr (Sum.inl (Sum.inl i)))
      (Sum.inr (Sum.inl (Sum.inr i))) (Sum.inr (Sum.inl (Sum.inl j)))
        (Sum.inr (Sum.inl (Sum.inr j)))).trans (reImCov_conj_eq C P i j)
  · refine (integral_map_toBlockVec _ ((c3 i).mul (c3 j))).trans ?_
    exact hE (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
  · refine (integral_map_toBlockVec _
      ((Complex.continuous_ofReal.comp (c1 i)).mul (c2 j))).trans ?_
    have h1 : ∀ x : EuclideanSpace ℝ (ιs ⊕ ((ιc ⊕ ιc) ⊕ ιu)),
        ((toBlockVec ιs ιc ιu x).1 i : ℂ) * (toBlockVec ιs ιc ιu x).2.1 j =
          ((x (Sum.inl i) * x (Sum.inr (Sum.inl (Sum.inl j))) : ℝ) : ℂ) +
            ((x (Sum.inl i) * x (Sum.inr (Sum.inl (Sum.inr j))) : ℝ) : ℂ) * Complex.I := fun x ↦ by
      change (x (Sum.inl i) : ℂ) * ((x (Sum.inr (Sum.inl (Sum.inl j))) : ℂ) +
        (x (Sum.inr (Sum.inl (Sum.inr j))) : ℂ) * Complex.I) = _
      push_cast
      ring
    refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
    refine (integral_ofReal_add_ofReal_mul_I (hI _ _) (hI _ _)).trans ?_
    rw [hE, hE]
    simp [hSdef]
  · refine (integral_map_toBlockVec _ ((c1 i).mul (c3 j))).trans ?_
    refine (hE (Sum.inl i) (Sum.inr (Sum.inr j))).trans ?_
    simp [hSdef]
  · refine (integral_map_toBlockVec _
      ((c2 i).mul (Complex.continuous_ofReal.comp (c3 j)))).trans ?_
    have h1 : ∀ x : EuclideanSpace ℝ (ιs ⊕ ((ιc ⊕ ιc) ⊕ ιu)),
        (toBlockVec ιs ιc ιu x).2.1 i * ((toBlockVec ιs ιc ιu x).2.2 j : ℂ) =
          ((x (Sum.inr (Sum.inl (Sum.inl i))) * x (Sum.inr (Sum.inr j)) : ℝ) : ℂ) +
            ((x (Sum.inr (Sum.inl (Sum.inr i))) * x (Sum.inr (Sum.inr j)) : ℝ) : ℂ) *
              Complex.I := fun x ↦ by
      change ((x (Sum.inr (Sum.inl (Sum.inl i))) : ℂ) +
        (x (Sum.inr (Sum.inl (Sum.inr i))) : ℂ) * Complex.I) * (x (Sum.inr (Sum.inr j)) : ℂ) = _
      push_cast
      ring
    refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
    refine (integral_ofReal_add_ofReal_mul_I (hI _ _) (hI _ _)).trans ?_
    rw [hE, hE]
    simp [hSdef]

/-- The second moments `𝔼[Zc Zcᵀ]` of the complex component. -/
theorem integral_center_mul_center {Ξs : Matrix ιs ιs ℝ} {C P : Matrix ιc ιc ℂ}
    {Ξu : Matrix ιu ιu ℝ}
    (hS : (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov C P) 0 0 Ξu)).PosSemidef)
    (i j : ιc) : ∫ z, z.2.1 i * z.2.1 j ∂((multivariateGaussian 0
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks (reImCov C P) 0 0 Ξu))).map
        (toBlockVec ιs ιc ιu)) = P i j := by
  have c2 : ∀ i, Continuous fun z : EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc ×
      EuclideanSpace ℝ ιu ↦ z.2.1 i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp (continuous_fst.comp continuous_snd)
  refine (integral_map_toBlockVec _ ((c2 i).mul (c2 j))).trans ?_
  exact (integral_complex_mul hS (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inl (Sum.inr i)))
    (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inl (Sum.inr j)))).trans (reImCov_eq C P i j)

/-- Convergence in distribution to `ν` implies the convergence of the images under a continuous map
to the image of `ν`. -/
theorem tendstoInDistribution_map {Ω E F : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {Y : ℕ → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] (h : TendstoInDistribution Y atTop id (fun _ ↦ μ) ν) {f : E → F}
    (hf : Continuous f) [IsProbabilityMeasure (ν.map f)] :
    TendstoInDistribution (fun n ω ↦ f (Y n ω)) atTop id (fun _ ↦ μ) (ν.map f) := by
  have h1 := h.continuous_comp hf
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h2 := h1.tendsto
  have h3 : (⟨(ν.map f).map id, Measure.isProbabilityMeasure_map aemeasurable_id⟩ :
      ProbabilityMeasure F) = ⟨ν.map (f ∘ id), Measure.isProbabilityMeasure_map
        h1.aemeasurable_limit⟩ := by
    apply Subtype.ext
    simp only [Measure.map_id, Function.comp_id]
  rw [h3]
  exact h2

end RWSD
