module

public import RWSD.SDE.Basic

/-! # Diffusion schemes

On the critical line the rescaled walk `G_j = S_j / √j` satisfies the recursion

`G_{j+1} - G_j = (F(G_j) + R_j) / (j+1) + U_{j+1} / √(j+1)`, where `F(x) = -x/2 + H(x)`.

The arguments of the manuscript for the convergence of the interpolated processes use only the
properties of this recursion that are collected in `DiffusionScheme`. We state them for an array:
in the row `n` the process `(G n j)` starts at the time `j = n`. For the walk all rows coincide. The
Euler scheme with Gaussian noise, started at the time `n` from a given law, is another example; it
yields the existence of weak solutions of the limiting equation. -/

@[expose] public section

open MeasureTheory

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}

/-- The times `t_n = 1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def clock (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹

/-- The properties of the recursion `G_{j+1} - G_j = (F(G_j) + R_j) / (j+1) + U_{j+1} / √(j+1)`
that are used in the proof of the diffusion approximation. The row `n ≥ 1` of the array is a process
`(G n j)` with `j ≥ n`, adapted to the filtration `𝓕 n`. -/
structure DiffusionScheme (P : Measure Ω) (𝓕 : ℕ → Filtration ℕ m0) (α : ℝ)
    (Sig : Matrix (Fin d) (Fin d) ℝ) (G U : ℕ → ℕ → Ω → Vec d) : Prop where
  measurable : ∀ n j, n ≤ j → Measurable[𝓕 n j] (G n j)
  measurable_noise : ∀ n j, n ≤ j → Measurable[𝓕 n (j + 1)] (U n (j + 1))
  /-- The drift part `(F(G_j) + R_j) / (j+1)` of the increment is `ℱ_j`-measurable. -/
  measurable_drift : ∀ n ≥ 1, ∀ j ≥ n, Measurable[𝓕 n j] fun ω ↦
    G n (j + 1) ω - G n j ω - (Real.sqrt ((j : ℝ) + 1))⁻¹ • U n (j + 1) ω
  /-- The recursion, where the remainder `R_j / (j+1)` is at most `C (1 + ‖G_j‖) / (j (j+1))`. -/
  recursion : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ j ≥ n, ∀ ω,
    ‖G n (j + 1) ω - G n j ω - ((j : ℝ) + 1)⁻¹ • limitDrift α (G n j ω)
      - (Real.sqrt ((j : ℝ) + 1))⁻¹ • U n (j + 1) ω‖ ≤ C / (j * (j + 1)) * (1 + ‖G n j ω‖)
  condExp_noise : ∀ n ≥ 1, ∀ j ≥ n, P[U n (j + 1) | 𝓕 n j] =ᵐ[P] 0
  /-- The conditional covariance matrix of the noise is `Sig` up to `C (1 + ‖G_j‖²) / j`. -/
  condExp_noise_mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ j ≥ n, ∀ a b, ∀ᵐ ω ∂P,
    |(P[fun ω ↦ U n (j + 1) ω a * U n (j + 1) ω b | 𝓕 n j]) ω - Sig a b|
      ≤ C / j * (1 + ‖G n j ω‖ ^ 2)
  /-- The noise is bounded in `L^p` for some `p > 2`. -/
  noise_moment : ∃ p : ℝ, 2 < p ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n,
    Integrable (fun ω ↦ ‖U n (j + 1) ω‖ ^ p) P ∧ ∫ ω, ‖U n (j + 1) ω‖ ^ p ∂P ≤ K
  /-- The process is bounded in `L²`; for the walk this is Lemma 2.3 of the manuscript. -/
  moment : ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 1, ∀ j ≥ n,
    Integrable (fun ω ↦ ‖G n j ω‖ ^ 2) P ∧ ∫ ω, ‖G n j ω‖ ^ 2 ∂P ≤ K

end RWSD
