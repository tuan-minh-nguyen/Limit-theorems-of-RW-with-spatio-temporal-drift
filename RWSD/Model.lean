module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

/-! # Random walks with spatio-temporal drift: the model

We fix a probability space `(Ω, μ)` and random vectors `X 1, X 2, …` with values in `ℝ^d`. The
value `X 0` is not used. This file contains the objects that occur in the statements of the three
main theorems of the manuscript:

* `walk X n`, the random walk `S_n = X_1 + ⋯ + X_n`, and `history X`, the filtration
  `ℱ_n = σ(X_1, …, X_n)`;
* `MomentAssumption`, Assumption 1 of the manuscript;
* `driftField α`, the vector field `H(s) = ‖s‖^(α-1) s`, and `NonlinearAssumption`, Assumption 2;
* `lambdaMin A` and `lambdaMax A`, the smallest and the largest real part of the eigenvalues of a
  real matrix, the matrix power `natPow n A = n^A`, and `LinearAssumption`, Assumption 3.

The conditional second moments `𝔼[X_{n+1} X_{n+1}ᵀ | ℱ_n]` are written entry by entry. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace RWSD

/-- The space `ℝ^d` with the Euclidean norm. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- The random walk `S_n = X_1 + ⋯ + X_n`, with `S_0 = 0`. -/
def walk (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) : Vec d :=
  ∑ k ∈ Finset.Icc 1 n, X k ω

/-- The filtration `ℱ_n = σ(X_1, …, X_n)`; the `σ`-algebra `ℱ_0` is trivial. -/
def history (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n)) : Filtration ℕ m0 where
  seq n := ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance
  mono' _ _ h := biSup_mono fun _ hk ↦ Finset.Icc_subset_Icc_right h hk
  le' _ := iSup₂_le fun k _ ↦ (hX k).comap_le

/-- **Assumption 1** of the manuscript: `𝔼[X_1] = 0`, and `sup_{n ≥ 1} 𝔼[‖X_n‖^p] < ∞` for some
`p > 2`. -/
structure MomentAssumption (μ : Measure Ω) (X : ℕ → Ω → Vec d) : Prop where
  integral_eq_zero : ∫ ω, X 1 ω ∂μ = 0
  exists_moment : ∃ p : ℝ, 2 < p ∧ (⨆ n ≥ 1, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂μ) < ∞

/-! ### The nonlinear drift -/

/-- The vector field `H(s) = ‖s‖^(α-1) s` for `s ≠ 0`, and `H(0) = 0`. -/
noncomputable def driftField (α : ℝ) (s : Vec d) : Vec d :=
  ‖s‖ ^ (α - 1) • s

/-- **Assumption 2** of the manuscript, without the range of the parameters: the matrix `Sig` is
positive definite, and for every `n ≥ 1` we have `𝔼[X_{n+1} | ℱ_n] = H(S_n) / n^β` and
`𝔼[X_{n+1} X_{n+1}ᵀ | ℱ_n] = Sig`. -/
structure NonlinearAssumption (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → Vec d)
    (α β : ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ) : Prop where
  posDef : Sig.PosDef
  condExp_eq : ∀ n ≥ 1, μ[X (n + 1) | ℱ n] =ᵐ[μ]
    fun ω ↦ ((n : ℝ) ^ β)⁻¹ • driftField α (walk X n ω)
  condExp_mul_eq : ∀ n ≥ 1, ∀ i j, μ[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | ℱ n] =ᵐ[μ]
    fun _ ↦ Sig i j

/-! ### The linear drift -/

section Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The eigenvalues in `ℂ` of the real matrix `A`. -/
def eigenvalues (A : Matrix ι ι ℝ) : Set ℂ :=
  spectrum ℂ (A.map (algebraMap ℝ ℂ))

/-- The largest real part of the eigenvalues of `A`. -/
noncomputable def lambdaMax (A : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' eigenvalues A)

/-- The smallest real part of the eigenvalues of `A`. -/
noncomputable def lambdaMin (A : Matrix ι ι ℝ) : ℝ :=
  sInf (Complex.re '' eigenvalues A)

/-- The matrix power `n^A = exp(log(n) A)`. -/
noncomputable def natPow (n : ℕ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (Real.log n • A)

/-- The product `B x` of a real matrix and a vector, as a map between Euclidean spaces. -/
def mulVec (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (B.mulVec x.ofLp)

end Matrix

/-- **Assumption 3** of the manuscript: the eigenvalues of `A` have real parts in `(0, 1)`, the
matrix `Sig` is positive definite, and for every `n ≥ 1` we have `𝔼[X_{n+1} | ℱ_n] = A S_n / n` and
`𝔼[X_{n+1} X_{n+1}ᵀ | ℱ_n] = Sig + ℰ_n`, where `ℰ_n` is an `ℱ_n`-measurable random matrix and
`𝔼[‖ℰ_n‖] → 0`. The norm is the operator norm. -/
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

end RWSD
