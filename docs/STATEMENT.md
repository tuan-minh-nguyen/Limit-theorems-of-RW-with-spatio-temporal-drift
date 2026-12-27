# Theorems 1.1, 1.2 and 1.3 in Lean

Source: [paper/main.tex](../paper/main.tex), [Theorem 1.1](../paper/main.tex#L206), [Theorem 1.2](../paper/main.tex#L242) and [Theorem 1.3](../paper/main.tex#L291). This document quotes the Lean theorems of the library and compares them with the manuscript.

## The walk and the assumptions

`Ω` is a measurable space with a measure `μ`, and `X : ℕ → Ω → Vec d` is the sequence of the increments $X_1,X_2,\dots$ The theorems assume that `X 0` is measurable as well; it does not occur in any other way. The definitions are in [Model.lean](../RWSD/Model.lean):

```lean
def walk (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : Vec d :=
  ∑ k ∈ Finset.Icc 1 n, X k ω

def history (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n)) : Filtration ℕ m0 where
  seq n := ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance
  mono' _ _ h := biSup_mono fun _ hk ↦ Finset.Icc_subset_Icc_right h hk
  le' _ := iSup₂_le fun k _ ↦ (hX k).comap_le

structure MomentAssumption (μ : Measure Ω) (X : ℕ → Ω → Vec d) : Prop where
  integral_eq_zero : ∫ ω, X 1 ω ∂μ = 0
  exists_moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂μ) < ∞

noncomputable def driftField (α : ℝ) (s : Vec d) : Vec d :=
  ‖s‖ ^ (α - 1) • s

structure NonlinearAssumption (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Vec d)
    (α β : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) : Prop where
  posDef : Sig.PosDef
  condExp_eq : ∀ n ≥ 1, μ[X (n + 1) | ℱ n] =ᵐ[μ]
    fun ω ↦ ((n : ℝ) ^ β)⁻¹ • driftField α (walk X n ω)
  condExp_mul_eq : ∀ n ≥ 1, ∀ i j, μ[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[μ]
    fun _ ↦ Sig i j

def eigenvalues (A : Matrix ι ι ℝ) : Set ℂ :=
  spectrum ℂ (A.map (algebraMap ℝ ℂ))

noncomputable def lambdaMax (A : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' eigenvalues A)

noncomputable def lambdaMin (A : Matrix ι ι ℝ) : ℝ :=
  sInf (Complex.re '' eigenvalues A)

noncomputable def natPow (n : ℕ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (Real.log n • A)

structure LinearAssumption (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Vec d)
    (A Sig : Matrix (Fin d) (Fin d) ℝ) : Prop where
  lambdaMin_pos : 0 < lambdaMin A
  lambdaMax_lt_one : lambdaMax A < 1
  posDef : Sig.PosDef
  condExp_eq : ∀ n ≥ 1, μ[X (n + 1) | ℱ n] =ᵐ[μ]
    fun ω ↦ (n : ℝ)⁻¹ • mulVec A (walk X n ω)
  exists_error : ∃ ℰ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ,
    (∀ n ≥ 1, ∀ i j, Measurable[ℱ n] fun ω ↦ ℰ n ω i j) ∧
    (∀ n ≥ 1, ∀ i j, μ[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[μ]
      fun ω ↦ Sig i j + ℰ n ω i j) ∧
    Tendsto (fun n ↦ ∫⁻ ω, ‖ℰ n ω‖ₑ ∂μ) atTop (𝓝 0)
```

`Vec d` is the Euclidean space $\mathbb R^d$, `μ[f | m]` is the conditional expectation, `mulVec B x` is the product of a matrix and a vector, and the norm of a matrix is the operator norm.

## Theorem 1.1

```lean
theorem tendstoInDistribution_above_critical (hα : 0 < α) (_hαβ : α ≤ β) (hβ : β ≤ 1)
    (hcrit : α < 2 * β - 1) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
      (multivariateGaussian 0 Sig)

theorem exists_tendstoInDistribution_on_critical [NeZero d] (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∃ (π : Measure (Vec d)) (_ : IsProbabilityMeasure π),
      IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π ∧
      (∀ π' : Measure (Vec d), IsProbabilityMeasure π' →
        IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
        π

theorem IsStationaryDistribution.map_eq_withDensity_of_isProbabilityMeasure {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (hπ : IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π) :
    π.map (fun x ↦ x 0) = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((∫ y : ℝ, Real.exp (-((Sig 0 0)⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1)))))⁻¹ *
        Real.exp (-((Sig 0 0)⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1)))))

theorem ae_tendsto_below_critical [NeZero d] (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hcrit : 2 * β - 1 < α) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 - β) / (1 - α))) * ‖walk X n ω‖) atTop
      (𝓝 (((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))))

theorem ae_tendsto_infDist_sphere_below_critical [NeZero d] (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1)
    (hcrit : 2 * β - 1 < α) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Metric.infDist
      ((n : ℝ) ^ (-((1 - β) / (1 - α))) • walk X n ω)
        (Metric.sphere (0 : Vec d) (((1 - β) / (1 - α)) ^ (-(1 / (1 - α)))))) atTop (𝓝 0)
```

`TendstoInDistribution Y atTop id (fun _ ↦ μ) γ` means that the random vectors `Y n` converge in distribution to the law `γ`, and `multivariateGaussian 0 Ξ` is $\mathcal N(0,\Xi)$ for a positive semidefinite matrix $\Xi$. All matrices for which it is used below are positive semidefinite. The stochastic differential equation in part (b) is described in [SDE/Basic.lean](../RWSD/SDE/Basic.lean):

```lean
structure IsBrownianMotion (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Vec d) :
    Prop where
  measurable : ∀ t, Measurable[ℱ t] (B t)
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω
  ae_zero : ∀ᵐ ω ∂P, B 0 ω = 0
  map_sub : ∀ s t, s ≤ t → P.map (fun ω ↦ B t ω - B s ω) =
    multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))
  indep_sub : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P

structure IsWeakSolution (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (b : Vec d → Vec d)
    (σ : Matrix (Fin d) (Fin d) ℝ) (X B : ℝ≥0 → Ω → Vec d) : Prop where
  brownian : IsBrownianMotion P ℱ B
  measurable : ∀ t, Measurable[ℱ t] (X t)
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  ae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X t ω = X 0 ω + (∫ s in (0 : ℝ)..t, b (X s.toNNReal ω)) + mulVec σ (B t ω)

def IsStationaryDistribution (b : Vec d → Vec d) (σ : Matrix (Fin d) (Fin d) ℝ)
    (π : Measure (Vec d)) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (X B : ℝ≥0 → Ω → Vec d), IsProbabilityMeasure P ∧ IsWeakSolution P ℱ b σ X B ∧
      ∀ t, P.map (X t) = π

noncomputable def limitDrift (α : ℝ) (x : Vec d) : Vec d :=
  -(1 / 2 : ℝ) • x + driftField α x
```

`sqrtMatrix Sig` is the positive square root $\Sigma^{1/2}$.

## Theorem 1.2

`lyapunov A Ξ` is the left side $(\frac12I_d-A)\Xi+\Xi(\frac12I_d-A^\top)$ of the Lyapunov equation.

```lean
theorem exists_tendstoInDistribution_subcritical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hA : lambdaMax A < 1 / 2) :
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.PosDef ∧ lyapunov A Ξ = Sig ∧
      (∀ Ξ' : Matrix (Fin d) (Fin d) ℝ, lyapunov A Ξ' = Sig → Ξ' = Ξ) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 Ξ)

theorem exists_tendsto_supercritical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hA : 1 / 2 < lambdaMin A) :
    ∃ W : Ω → Vec d, Measurable W ∧ MemLp W 2 μ ∧
      (∀ v : Vec d, v ≠ 0 → 0 < Var[fun ω ↦ ⟪v, W ω⟫; μ]) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (walk X n ω)) atTop (𝓝 (W ω))) ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ mulVec (natPow n (-A)) (walk X n ω) - W ω) 2 μ) atTop
        (𝓝 0) ∧
      ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, (-Ξ).PosDef ∧ lyapunov A Ξ = Sig ∧
        (∀ Ξ' : Matrix (Fin d) (Fin d) ℝ, lyapunov A Ξ' = Sig → Ξ' = Ξ) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • (walk X n ω - mulVec (natPow n A) (W ω))) atTop id
          (fun _ ↦ μ) (multivariateGaussian 0 (-Ξ))
```

Part (c) is proved in two versions. In the first one the matrices $D_n$ are real.

```lean
theorem exists_tendstoInDistribution_critical (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {lam : ℂ} (hlam : lam.re = 1 / 2)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹)
    {D : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * jordanScale d n * Q⁻¹) :
    ∃ Ξ : Matrix (Fin d) (Fin d) ℝ, Ξ.PosSemidef ∧
      Ξ.map (algebraMap ℝ ℂ) =
        Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.conjTranspose) * Q.conjTranspose ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ mulVec ((D n)⁻¹ * natPow n (-A)) (walk X n ω)) atTop id (fun _ ↦ μ)
        (multivariateGaussian 0 Ξ)

theorem exists_tendstoInDistribution_critical_complex (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) {lam : ℂ} (hlam : lam.re = 1 / 2)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsUnit Q)
    (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanBlock d lam * Q⁻¹)
    {D : ℕ → Matrix (Fin d) (Fin d) ℂ} (hD : ∀ n, D n = Q * jordanScale d n * Q⁻¹) :
    ∃ (γ : Measure (EuclideanSpace ℂ (Fin d))) (_ : IsProbabilityMeasure γ),
      IsComplexGaussian γ
        (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.conjTranspose) * Q.conjTranspose)
        (Q * jordanCov (Q⁻¹ * Sig.map (algebraMap ℝ ℂ) * Q⁻¹.transpose) * Q.transpose) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        complexMulVec ((D n)⁻¹ * (natPow n (-A)).map (algebraMap ℝ ℂ)) (walk X n ω)) atTop id
        (fun _ ↦ μ) γ
```

The matrices are defined in [Linear/Defs.lean](../RWSD/Linear/Defs.lean) and [Linear/CriticalCase.lean](../RWSD/Linear/CriticalCase.lean). For an index `i : Fin k`, which is counted from zero, `coIndex i` is the number $k-1-i$, and `blockLast i` is the last index.

```lean
def jordanBlock (k : ℕ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦ if i = j then z else if (i : ℕ) + 1 = j then 1 else 0

noncomputable def jordanScale (k n : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.log n ^ ((coIndex i : ℝ) + 1 / 2) : ℝ) : ℂ)

noncomputable def jordanCov {k : ℕ} (K : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦ (-1) ^ ((i : ℕ) + j) /
    ((coIndex i).factorial * (coIndex j).factorial * (coIndex i + coIndex j + 1) : ℂ) *
      K (blockLast i) (blockLast j)

structure IsComplexGaussian (γ : Measure (EuclideanSpace ℂ ιc)) (C P : Matrix ιc ιc ℂ) : Prop where
  isGaussian : IsGaussian γ
  integral_eq_zero : ∫ z, z ∂γ = 0
  covariance : ∀ i j, ∫ z, z i * conj (z j) ∂γ = C i j
  pseudoCovariance : ∀ i j, ∫ z, z i * z j ∂γ = P i j
```

## Theorem 1.3

The subspaces $E_s$, $E_c$, $E_u$ are `spectralSubspace A (Iio (1/2))`, `spectralSubspace A {1/2}` and `spectralSubspace A (Ioi (1/2))`. The definitions are in [SpectralSubspace.lean](../RWSD/Linear/SpectralSubspace.lean), [Normalization.lean](../RWSD/Linear/Normalization.lean) and [Linear/Defs.lean](../RWSD/Linear/Defs.lean).

```lean
noncomputable def complexGenEigenspace (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    Submodule ℂ (Fin d → ℂ) :=
  Module.End.maxGenEigenspace (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z

noncomputable def genEigenspace (A : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) : Submodule ℝ (Vec d) :=
  ((complexGenEigenspace A z ⊔ complexGenEigenspace A (conj z)).restrictScalars ℝ).comap complexify

noncomputable def spectralSubspace (A : Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) :
    Submodule ℝ (Vec d) :=
  ⨆ (z : ℂ) (_ : z.re ∈ s), genEigenspace A z

structure IsSpectralProjections (A Ps Pc Pu : Matrix (Fin d) (Fin d) ℝ) : Prop where
  mem_stable : ∀ x, mulVec Ps x ∈ spectralSubspace A (Iio (1 / 2))
  mem_center : ∀ x, mulVec Pc x ∈ spectralSubspace A {1 / 2}
  mem_unstable : ∀ x, mulVec Pu x ∈ spectralSubspace A (Ioi (1 / 2))
  add_eq_one : Ps + Pc + Pu = 1

noncomputable def basisMatrix (b : OrthonormalBasis ι ℝ E) : Matrix ι (Fin d) ℝ :=
  fun i j ↦ (b i : Vec d) j

noncomputable def restrictMatrix (A : Matrix (Fin d) (Fin d) ℝ) (b : OrthonormalBasis ι ℝ E) :
    Matrix ι ι ℝ :=
  basisMatrix b * A * (basisMatrix b).transpose

structure IsCriticalJordanForm {R : ℕ} (A : Matrix ι ι ℝ) (m : Fin R → ℕ) (lam : Fin R → ℂ)
    (Q : Matrix ι (Σ r, Fin (m r)) ℂ) (Q' : Matrix (Σ r, Fin (m r)) ι ℂ) : Prop where
  mul_inv : Q * Q' = 1
  inv_mul : Q' * Q = 1
  eq_mul : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q'
  re_eq : ∀ r, (lam r).re = 1 / 2

def jordanMatrix (m : Fin R → ℕ) (lam : Fin R → ℂ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  Matrix.blockDiagonal' fun r ↦ jordanBlock (m r) (lam r)

noncomputable def logScale (m : Fin R → ℕ) (n : ℕ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  Matrix.diagonal fun q ↦ ((Real.log n ^ ((coIndex q.2 : ℝ) + 1 / 2) : ℝ) : ℂ)

noncomputable def criticalMatrix (m : Fin R → ℕ) (lam lam' : Fin R → ℂ)
    (K : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  open scoped Classical in
  fun a b ↦ if lam a.1 = lam' b.1 then
    (-1) ^ (coIndex a.2 + coIndex b.2) /
      ((coIndex a.2).factorial * (coIndex b.2).factorial * (coIndex a.2 + coIndex b.2 + 1) : ℂ) *
        K ⟨a.1, blockLast a.2⟩ ⟨b.1, blockLast b.2⟩
  else 0
```

The map `complexify` is the inclusion of $\mathbb R^d$ in $\mathbb C^d$, `conj` is the complex conjugation, `appendVec x y` is the vector $(x,y)$, and `Matrix.fromBlocks` is a block matrix. For real matrices $D_n$ the theorem is

```lean
theorem exists_tendstoInDistribution_spectral (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hP : IsSpectralProjections A Ps Pc Pu)
    (bs : OrthonormalBasis ιs ℝ (spectralSubspace A (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis ιc ℝ (spectralSubspace A {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    (hJ : IsCriticalJordanForm (restrictMatrix A bc) m lam Q Q') {D : ℕ → Matrix ιc ιc ℝ}
    (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * logScale m n * Q') :
    ∃ (W : Ω → Vec d) (Ξs : Matrix ιs ιs ℝ) (Ξc : Matrix ιc ιc ℝ) (Ξu : Matrix ιu ιu ℝ),
      Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (mulVec Pu (walk X n ω))) atTop (𝓝 (W ω))) ∧
      lyapunov (restrictMatrix A bs) Ξs =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose ∧
      (∀ Ξ', lyapunov (restrictMatrix A bs) Ξ' =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose → Ξ' = Ξs) ∧
      Ξc.map (algebraMap ℝ ℂ) = Q * criticalMatrix m lam lam
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.conjTranspose) * Q.conjTranspose ∧
      lyapunov (restrictMatrix A bu) Ξu =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) ∧
      (∀ Ξ', lyapunov (restrictMatrix A bu) Ξ' =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) → Ξ' = Ξu) ∧
      (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks Ξc 0 0 Ξu)).PosSemidef ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        appendVec ((Real.sqrt n)⁻¹ • mulVec (basisMatrix bs * Ps) (walk X n ω))
          (appendVec
            (mulVec ((D n)⁻¹ * natPow n (-restrictMatrix A bc) * (basisMatrix bc * Pc))
              (walk X n ω))
            ((Real.sqrt n)⁻¹ • (mulVec (basisMatrix bu * Pu) (walk X n ω) -
              mulVec (natPow n (restrictMatrix A bu)) (mulVec (basisMatrix bu) (W ω)))))) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0
          (Matrix.fromBlocks Ξs 0 0 (Matrix.fromBlocks Ξc 0 0 Ξu)))
```

For complex matrices $D_n$ the limit is a Gaussian vector in $\mathbb R^s\times\mathbb C^c\times\mathbb R^u$, where $s$, $c$ and $u$ are the dimensions of the subspaces. The product `Z x` of a complex matrix and a real vector is `complexMulVec Z x`.

```lean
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

theorem exists_tendstoInDistribution_spectral_complex (hm : MomentAssumption μ X)
    (h : LinearAssumption μ (history X hX) X A Sig) (hP : IsSpectralProjections A Ps Pc Pu)
    (bs : OrthonormalBasis ιs ℝ (spectralSubspace A (Set.Iio (1 / 2))))
    (bc : OrthonormalBasis ιc ℝ (spectralSubspace A {1 / 2}))
    (bu : OrthonormalBasis ιu ℝ (spectralSubspace A (Set.Ioi (1 / 2))))
    (hJ : IsCriticalJordanForm (restrictMatrix A bc) m lam Q Q')
    {D : ℕ → Matrix ιc ιc ℂ} (hD : ∀ n, D n = Q * logScale m n * Q') :
    ∃ (W : Ω → Vec d) (Ξs : Matrix ιs ιs ℝ) (Ξu : Matrix ιu ιu ℝ)
      (γ : Measure (EuclideanSpace ℝ ιs × EuclideanSpace ℂ ιc × EuclideanSpace ℝ ιu))
      (_ : IsProbabilityMeasure γ),
      Measurable W ∧ MemLp W 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ mulVec (natPow n (-A)) (mulVec Pu (walk X n ω))) atTop (𝓝 (W ω))) ∧
      lyapunov (restrictMatrix A bs) Ξs =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose ∧
      (∀ Ξ', lyapunov (restrictMatrix A bs) Ξ' =
        basisMatrix bs * Ps * Sig * (basisMatrix bs * Ps).transpose → Ξ' = Ξs) ∧
      lyapunov (restrictMatrix A bu) Ξu =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) ∧
      (∀ Ξ', lyapunov (restrictMatrix A bu) Ξ' =
        -(basisMatrix bu * Pu * Sig * (basisMatrix bu * Pu).transpose) → Ξ' = Ξu) ∧
      IsBlockGaussian γ Ξs (Q * criticalMatrix m lam lam
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.conjTranspose) * Q.conjTranspose) Ξu ∧
      (∀ i j, ∫ z, z.2.1 i * z.2.1 j ∂γ = (Q * criticalMatrix m lam (fun r ↦ conj (lam r))
        (Q' * (basisMatrix bc * Pc * Sig * (basisMatrix bc * Pc).transpose).map (algebraMap ℝ ℂ) *
          Q'.transpose) * Q.transpose) i j) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        ((Real.sqrt n)⁻¹ • mulVec (basisMatrix bs * Ps) (walk X n ω),
          complexMulVec ((D n)⁻¹ * (natPow n (-restrictMatrix A bc)).map (algebraMap ℝ ℂ))
            (mulVec (basisMatrix bc * Pc) (walk X n ω)),
          (Real.sqrt n)⁻¹ • (mulVec (basisMatrix bu * Pu) (walk X n ω) -
            mulVec (natPow n (restrictMatrix A bu)) (mulVec (basisMatrix bu) (W ω))))) atTop id
        (fun _ ↦ μ) γ
```

## The same statements in terms of Mathlib

[Theorems.lean](../StatementCheck/Theorems.lean) contains Theorems 1.1, 1.2 and 1.3 without any definition of this repository, and [Lemmas.lean](../StatementCheck/Lemmas.lean) contains the lemmas and propositions in the same form. All hypotheses and all objects are written out there, so that each statement can be read next to the manuscript. Lean checks that these 32 statements follow from the corresponding theorems of the library.

| Manuscript | Restatement |
| --- | --- |
| [Theorem 1.1](../paper/main.tex#L206) | [`theorem_1_1_a`](../StatementCheck/Theorems.lean), [`theorem_1_1_b`](../StatementCheck/Theorems.lean), [`theorem_1_1_b_density`](../StatementCheck/Theorems.lean), [`theorem_1_1_c`](../StatementCheck/Theorems.lean) |
| [Theorem 1.2](../paper/main.tex#L242) | [`theorem_1_2_a`](../StatementCheck/Theorems.lean), [`theorem_1_2_b`](../StatementCheck/Theorems.lean), [`theorem_1_2_c`](../StatementCheck/Theorems.lean), and [`theorem_1_2_c_real`](../StatementCheck/Theorems.lean) for real $D_n$ |
| The formula for $\mathrm{vec}(\Xi)$ after [Theorem 1.2](../paper/main.tex#L242) | [`vec_lyapunov_solution`](../StatementCheck/Theorems.lean) |
| [Theorem 1.3](../paper/main.tex#L291) | [`theorem_1_3`](../StatementCheck/Theorems.lean), and [`theorem_1_3_real`](../StatementCheck/Theorems.lean) for real $D_n$ |

[Definitions.lean](../StatementCheck/Definitions.lean) shows that the definitions of the library have the intended meaning: $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ are the smallest and the largest real part of an eigenvalue ([`isLeast_lambdaMin`](../StatementCheck/Definitions.lean), [`isGreatest_lambdaMax`](../StatementCheck/Definitions.lean)), $\Sigma^{1/2}$ is the only positive semidefinite square root ([`sqrtMatrix_eq`](../StatementCheck/Definitions.lean)), the space $E(\lambda)$ is the kernel of the real matrix $((A-\lambda)(A-\bar\lambda))^d$ ([`genEigenspace_eq_ker`](../StatementCheck/Definitions.lean), [`spectralSubspace_eq`](../StatementCheck/Definitions.lean)), and the projections $P_s$, $P_c$, $P_u$ exist and are unique ([`existsUnique_isSpectralProjections`](../StatementCheck/Definitions.lean)). The Skorokhod space, which is not available in Mathlib, is defined in [SkorokhodSpace.lean](../RWSD/Probability/SkorokhodSpace.lean). The restatements of Lemmas 2.4 and 2.7 describe its points and its open sets instead. The space of the library has this description ([`skorokhodSpace_conditions`](../StatementCheck/Definitions.lean)), and every other space with this description is homeomorphic to it ([`exists_homeomorph_skorokhodSpace`](../StatementCheck/Definitions.lean)).

## Comparison with the manuscript

### Premises

The table contains every variable, hypothesis and instance argument of the theorems of the library that are quoted above. *Standing* means a standing assumption of Section 1.1 of the manuscript, *stated* means a premise that is stated in the theorem or in the text that introduces it, *typing* means a declaration of the objects without mathematical content, and *reading* means that a passage of the manuscript is made precise. The restatements in the previous section have further variables for the objects of the manuscript, such as $S_n$, $\mathcal F_n$ and $\lambda_{\min}(A)$, and for each of them a hypothesis that contains its definition.

| Argument in Lean | Class | Manuscript |
| --- | --- | --- |
| `Ω`, `m0 : MeasurableSpace Ω`, `μ : Measure Ω`, `d : ℕ` | typing | the probability space and the dimension |
| `[IsProbabilityMeasure μ]` | standing | $\mathbb P$ is a probability measure |
| `X : ℕ → Ω → Vec d`, `hX` | standing | the increments are random vectors, [Section 1.1](../paper/main.tex#L163) |
| `hm : MomentAssumption μ X` | standing | [Assumption 1](../paper/main.tex#L191) |
| `α`, `β`, `Sig`, `h : NonlinearAssumption …` | stated | [Assumption 2](../paper/main.tex#L201), in Theorem 1.1 |
| `A`, `Sig`, `h : LinearAssumption …` | stated | [Assumption 3](../paper/main.tex#L233), in Theorems 1.2 and 1.3 |
| `hα`, `hα1`, `hαβ`, `hβ`, `hcrit` | stated | the ranges of $\alpha$ and $\beta$ in Assumption 2 and Theorem 1.1 |
| `hA` | stated | $\lambda_{\max}(A)\lt\frac12$ or $\lambda_{\min}(A)\gt\frac12$ in Theorem 1.2 |
| `[NeZero d]` in Theorem 1.1(b) and (c) | typing | $d\ge1$; part (c) is false for $d=0$ |
| `lam`, `hlam`, `Q`, `hQ`, `hJ` in Theorem 1.2(c) | stated | the Jordan form of $A$ |
| `Ps`, `Pc`, `Pu`, `hP` in Theorem 1.3 | stated | the projections on $E_s$, $E_c$ and $E_u$ |
| `ιs`, `ιc`, `ιu`, `bs`, `bc`, `bu` | stated | the fixed orthonormal bases of the subspaces and their index sets |
| `[Fintype ιs]`, `[DecidableEq ιs]`, and the same for `ιc` and `ιu` | typing | the index sets are finite |
| `R`, `m`, `lam`, `Q`, `Q'`, `hJ` in Theorem 1.3 | stated | the Jordan decomposition $A_c=QJ_cQ^{-1}$, with $Q'=Q^{-1}$ |
| `D`, `hD` in the versions for complex $D_n$ | stated | the definition of $D_n$ |
| `D`, `hD` in the versions for real $D_n$ | reading | the definition of $D_n$, and that $D_n$ is a real matrix |
| `hSig`, `π`, `[IsProbabilityMeasure π]`, `hπ` for the density | stated | $\Sigma$ is positive definite and $\pi$ is a stationary distribution |

### Readings

In the following places the text of the manuscript leaves a choice, or Lean needs a more precise formulation.

* **The matrices $D_n$** are real only if the columns of $Q$ are compatible with the complex conjugation, which the manuscript assumes tacitly when it writes $\mathcal N(0,Q\mathcal VQ^\ast)$ for a law on $\mathbb R^d$. For an arbitrary $Q$ the vector $D_n^{-1}n^{-A}S_n$ is in general complex. Lean covers both cases. In the general case the limit is a centred Gaussian vector $Z$ with values in $\mathbb C^d$ and with $\mathbb E[ZZ^\ast]=Q\mathcal VQ^\ast$. This matrix alone does not determine the law of $Z$. Lean gives the matrix $\mathbb E[ZZ^\top]$ as well, and the two matrices together determine the law. The same applies to Theorem 1.3.
* **The matrix $Q^\ast$** is the conjugate transpose of $Q$. The manuscript introduces it as the complex conjugate, but the products in Theorems 1.2(c) and 1.3 are covariance matrices only for the conjugate transpose.
* **Stationary distributions.** A probability measure $\pi$ is a stationary distribution of the equation (1) if there is a weak solution whose law at every time is $\pi$. The probability space, the filtration and the Brownian motion are part of the solution, and the filtration is not required to be complete or right-continuous. In the definition the probability space is of the type `Type`; this is no restriction ([`IsWeakSolution.isStationaryDistribution_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean)). The definition is equivalent to the invariance of $\pi$ under the semigroup in Lemma 2.2 ([`IsLimitSemigroup.isStationaryDistribution_iff`](../RWSD/SDE/Ergodicity.lean)). The uniqueness in Theorem 1.1(b) is that among all such measures.
* **Non-degenerate** in Theorem 1.2(b) means that $\langle v,W\rangle$ has a positive variance for every vector $v\ne0$, that is, the covariance matrix of $W$ is positive definite.
* **Localisation** in Theorem 1.1(c) means that the distance between $n^{-\gamma}S_n$ and the sphere $\mathcal C_r$ converges to zero almost surely.
* **Theorem 1.3** is a statement about one sequence of random vectors with values in a product space, not about three sequences. In Lean the covariances $P_s\Sigma P_s^\top$, $P_c\Sigma P_c^\top$ and $P_u\Sigma P_u^\top$, the restrictions $A_s$, $A_c$, $A_u$ and the vectors $P_sS_n$, $P_cS_n$, $P_uS_n$ are written in the coordinates of the orthonormal bases, as stated in the manuscript before the theorem.

### Conventions

* **Expectations.** The moments in Assumption 1 and the expectations $\mathbb E\lVert\mathcal E_n\rVert$ in Assumption 3 are integrals with values in $[0,\infty]$, which exist without any integrability assumption. Mathlib assigns the value $0$ to the usual integral and to the usual conditional expectation of a random variable that is not integrable. This does not occur here, since the increments have moments of order $p\gt2$ by Assumption 1. In the results without a walk the integrability follows from (56) in Lemma 3.2 and from (96) in Proposition A.2; it is a hypothesis in Proposition B.1 and Corollary B.2; the conditional expectation in Proposition C.1 has values in $[0,\infty]$; and Theorem D.3 contains the statement that $V$ is integrable with respect to $\pi$.
* **Conditional covariances** are stated for the entries $X_{n+1,i}X_{n+1,j}$ of the matrix, and all identities for conditional expectations hold almost surely.
* **Norms.** The norm of a vector is the Euclidean norm and the norm of a matrix is the operator norm. Since all norms on a space of matrices are equivalent, the choice does not matter.
* **Small values of $n$.** Lean defines $1/0=0$, $\log0=0$ and $B^{-1}=0$ if the matrix $B$ is not invertible. This concerns the terms $S_n/\sqrt n$, $n^{-\gamma}S_n$ and $n^{-A}S_n$ for $n=0$ and the matrices $D_n=0$ and $D_n^{-1}$ for $n\le1$, and it does not change the limits. In the lemmas it concerns $\Lambda_n^{-1/2}$ for small $n$ in Corollary B.2; the matrices $\Phi(k)$ are invertible by Lemma 3.1. The assumptions are imposed for $n\ge1$, as in the manuscript.
* **Powers.** The restatements define $H(s)=\lVert s\rVert^{\alpha-1}s$ for $s\ne0$ and $H(0)=0$, as in the manuscript. The definition `driftField` uses the first formula also for $s=0$, where it gives $0$.
* **Indices.** The coordinates are counted from zero, so that $d-i$ and $m_r-i$ in the manuscript are `coIndex i` in Lean, and the sign $(-1)^{i+j}$ does not change.
* **Convergence in distribution** is the weak convergence of the laws, `TendstoInDistribution` in Mathlib.

### The lemmas

The table refers to [Lemmas.lean](../StatementCheck/Lemmas.lean). The corresponding theorems of the library are listed in [PROOF.md](PROOF.md).

| Manuscript | Lean | Differences |
| --- | --- | --- |
| [Lemma 2.1](../paper/main.tex#L382) | [`lemma_2_1`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.2](../paper/main.tex#L649) | [`lemma_2_2`](../StatementCheck/Lemmas.lean) | The semigroup is described by $P_0=\mathrm{id}$, $P_{s+t}=P_sP_t$, the law of the solution that starts at $x$, and the Markov property. The estimate is stated with any bound $K\ge\lvert f\rvert$ instead of $\lVert f\rVert_\infty$. The filtrations need not be complete or right-continuous. The probability spaces of the solutions are of the type `Type`; in the library the uniqueness in law holds for all probability spaces ([`IsWeakSolution.map_eq_of_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean)). |
| [Lemma 2.3](../paper/main.tex#L702) | [`lemma_2_3`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.4](../paper/main.tex#L779) | [`lemma_2_4`](../StatementCheck/Lemmas.lean) | none. The two conditions of Aldous' criterion, which the manuscript verifies in the proof, are [`lemma_2_4_conditions`](../StatementCheck/Lemmas.lean). |
| [Lemma 2.5](../paper/main.tex#L1022) | [`lemma_2_5`](../StatementCheck/Lemmas.lean) | The supremum is over $0\lt t\le T$, since there is no jump at the time $0$. |
| [Lemma 2.6](../paper/main.tex#L1135) | [`lemma_2_6`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.7](../paper/main.tex#L1420) | [`lemma_2_7`](../StatementCheck/Lemmas.lean) | The limit is any weak solution with the initial law $\nu$. Its law is unique by Lemma 2.2. |
| [Lemma 2.8](../paper/main.tex#L1669) | [`lemma_2_8`](../StatementCheck/Lemmas.lean) | none |
| [Lemma 2.9](../paper/main.tex#L1722), [Lemma 2.10](../paper/main.tex#L1873), [Lemma 2.11](../paper/main.tex#L1918) | [`lemma_2_9`](../StatementCheck/Lemmas.lean), [`lemma_2_10`](../StatementCheck/Lemmas.lean), [`lemma_2_11`](../StatementCheck/Lemmas.lean) | none. The case $m=0$ is included. |
| [Lemma 2.12](../paper/main.tex#L2059) | [`lemma_2_12`](../StatementCheck/Lemmas.lean) | The statement holds almost surely on the event $\lbrace\sigma_{m,\varepsilon}=\infty\rbrace$. The words "almost surely" are missing in the manuscript. The case $m=0$ is included. |
| [Proposition 2.13](../paper/main.tex#L2159) | [`proposition_2_13`](../StatementCheck/Lemmas.lean) | none, apart from $d\ge1$ |
| [Lemma 3.1](../paper/main.tex#L2272) | [`lemma_3_1`](../StatementCheck/Lemmas.lean) | The invertibility of $\Phi(n)$, which the manuscript shows in the proof, is a part of the statement. |
| [Lemma 3.2](../paper/main.tex#L2360) | [`lemma_3_2`](../StatementCheck/Lemmas.lean) | The filtration is arbitrary, not only that of the walk. |
| [Proposition A.2](../paper/main.tex#L2761) | [`proposition_A_2`](../StatementCheck/Lemmas.lean) | none |
| [Proposition B.1](../paper/main.tex#L2937) | [`proposition_B_1`](../StatementCheck/Lemmas.lean) | The random vectors $X_{n,i}$ are square integrable. The manuscript does not mention this, but it is a hypothesis of the theorem of Hall and Heyde that it applies. |
| [Corollary B.2](../paper/main.tex#L2964) | [`corollary_B_2`](../StatementCheck/Lemmas.lean) | none |
| [Proposition C.1](../paper/main.tex#L2984) | [`proposition_C_1`](../StatementCheck/Lemmas.lean) | No integrability is assumed. The conditional expectation is that of a random variable with values in $[0,\infty]$, and the inequality is written without a difference. |
| [Theorem D.3](../paper/main.tex#L3149) | [`theorem_D_3`](../StatementCheck/Lemmas.lean) | The constant $d$ is called `K`, the constant $\gamma$ in the conclusion is called `q`, and the weighted norm on the right side is replaced by any bound `L`. The statement contains that $V$ is integrable with respect to $\pi$. |

The dimension is at least one in Lemmas 2.2 and 2.7 and in Proposition 2.13. The manuscript does not say this, but Theorem 1.1(c) is false for $d=0$. Proposition A.1 and Theorems D.1 and D.2, which the manuscript takes from the literature, are not formalised. Proposition D.4, which the manuscript proves for a general equation, is proved only for the equation (1), as a part of Lemma 2.2. See [PROOF.md](PROOF.md#results-that-the-manuscript-cites).

### The hypotheses can be satisfied

[Examples.lean](../StatementCheck/Examples.lean) contains walks that satisfy the assumptions.

* Let $d\ge1$ and $0\lt\alpha\le\beta$, and let $L$ be a positive number with $dL^\alpha\le L$. There is a walk that satisfies Assumptions 1 and 2 for the matrix $\Sigma=\frac{L^2}dI_d$ ([`exists_nonlinearAssumption`](../StatementCheck/Examples.lean)). If $\alpha\lt1$, then every $L\ge d^{1/(1-\alpha)}$ is admissible ([`mul_rpow_le_of_le`](../StatementCheck/Examples.lean)). This covers the parameters of all three parts of Theorem 1.1.
* Let $A$ be a matrix with $0\lt\lambda_{\min}(A)\le\lambda_{\max}(A)\lt1$, and let $\Sigma$ be a positive definite matrix. There is a walk that satisfies Assumptions 1 and 3 ([`exists_linearAssumption`](../StatementCheck/Examples.lean)). This covers Theorem 1.2(a) and (b).
* For Theorem 1.2(c) we can take $A=\frac12I_d+N$ and $Q=I_d$ ([`exists_linearAssumption_jordanBlock`](../StatementCheck/Examples.lean)).
* For Theorem 1.3 the projections $P_s$, $P_c$ and $P_u$ exist for every matrix $A$ ([`existsUnique_isSpectralProjections`](../StatementCheck/Definitions.lean)). The Jordan decomposition of $A_c$ is a hypothesis; the theorem of linear algebra that it always exists is not proved here. An example with eigenvalues that are not real is the matrix $A$ with the rows $(\frac12,-1)$ and $(1,\frac12)$. It has the eigenvalues $\frac12\pm\mathrm i$, the matrix $Q$ is complex, and the matrices $D_n$ are real ([`exists_linearAssumption_rotation`](../StatementCheck/Examples.lean)).

Assumption 2 cannot be satisfied for every positive definite matrix $\Sigma$. The square of the norm of the conditional mean of $X_{n+1}$ is at most its conditional second moment $\mathrm{tr}(\Sigma)$. Hence $\lVert S_n\rVert^{2\alpha}\le n^{2\beta}\mathrm{tr}(\Sigma)$ almost surely for $n\ge1$. Since $\mathbb E\lVert S_2\rVert^2\ge\mathrm{tr}(\Sigma)$, we obtain $\mathrm{tr}(\Sigma)^{1-\alpha}\ge4^{-\beta}$ for $n=2$ ([`rpow_neg_le_trace_rpow`](../StatementCheck/Examples.lean)). If this inequality does not hold, then no walk satisfies Assumptions 1 and 2, and Theorem 1.1 (apart from the density in part (b)), Lemmas 2.1 and 2.3–2.12 and Proposition 2.13 are empty statements. The inequality is necessary, but not sufficient.

### How the comparison was made

The comparison is a reading of the two texts and not a machine check. It was made on 26 and 27 December 2026 by AI agents, all of them instances of Claude.

The agent that wrote the Lean code also wrote this document. Two other agents had not seen this work and were asked to refute the correspondence, one of them for Theorems 1.1–1.3 and the other one for the lemmas. Each of them wrote the statements of the manuscript in Lean from the LaTeX source alone, and opened the Lean files of this repository only afterwards. They classified every argument of the restatements, and they proved in Lean that their own versions follow from the restatements in `StatementCheck/`. (These files are not a part of the repository.)

* In the first round they found no statement that contradicts the manuscript, but several differences. For matrices $D_n$ that are not real the restatements of Theorems 1.2(c) and 1.3 did not determine the law of the limit. Lemma 2.4 was stated with the two conditions of Aldous' criterion, and Lemma 2.7 with finite-dimensional distributions. Proposition C.1 had a hypothesis on the integrability. The formula for $\mathrm{vec}(\Xi)$, the Markov property in Lemma 2.2 and the invertibility of $\Phi(n)$ were missing. These points were corrected.
* In the second round they examined the changed statements and found no further difference. The remarks on the manuscript in the sections "Readings" and "The hypotheses can be satisfied" are in part due to them.

The restatements have not changed since the second round. The file [statements.json](statements.json) records the compared passages of the manuscript, the text of the restatements, a code for the meaning that Lean gives to them, and the versions of Lean and Mathlib. The workflow "Statement check" fails if one of these is different in the current files.
