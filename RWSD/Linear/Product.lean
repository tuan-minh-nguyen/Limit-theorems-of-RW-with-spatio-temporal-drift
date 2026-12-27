module

public import RWSD.Linear.Logarithm
public import RWSD.Linear.Spectrum

/-! # The products `Φ(n) = ∏_{j=1}^{n-1} (I + A/j)`

This file contains Lemma 3.1 of the manuscript. Let `A` be a real matrix whose eigenvalues have
positive real parts, and set `Ψ(n) = n^(-A) Φ(n)`. As in the manuscript, all matrices in question
commute, and for `n ≥ j₀ > 2 ‖A‖` we have equation (53),
`Ψ(n) = Φ(j₀) exp{(∑_{j₀ ≤ j < n} 1/j - log n) A + ∑_{j₀ ≤ j < n} (log(I + A/j) - A/j)}`.
The two terms in the exponent converge with errors of order `1/n`. Hence `Ψ(n)` converges to an
invertible matrix with the same rate. The bounds for `Φ(n) Φ(k)⁻¹ = (n/k)^A Ψ(n) Ψ(k)⁻¹` follow from
the growth of the powers of `A`. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

/-! ### Convergence with the rate `1/n` -/

/-- If `‖y_{n+1} - y_n‖ ≤ C / n²` for `n ≥ n₀ ≥ 1`, then `y_n` converges, and the error is at most
`2C / n`. -/
theorem exists_limit_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {y : ℕ → E} {C : ℝ} (hC : 0 ≤ C) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h : ∀ n ≥ n₀, ‖y (n + 1) - y n‖ ≤ C / (n : ℝ) ^ 2) :
    ∃ z : E, ∀ n ≥ n₀, ‖y n - z‖ ≤ 2 * C / n := by
  -- the telescoping bound for `1 / n²`
  have h1 : ∀ n : ℕ, 1 ≤ n → C / (n : ℝ) ^ 2 ≤ 2 * C * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have h2 : 2 * C * ((n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹) - C / (n : ℝ) ^ 2 =
        C * (n - 1) / ((n : ℝ) ^ 2 * (n + 1)) := by
      field_simp
      ring
    have h3 : 0 ≤ C * (n - 1) / ((n : ℝ) ^ 2 * (n + 1)) :=
      div_nonneg (mul_nonneg hC (by linarith)) (by positivity)
    linarith
  have h2 : ∀ n m : ℕ, n₀ ≤ n → n ≤ m →
      ‖y m - y n‖ ≤ 2 * C * ((n : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
    intro n m hn hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h3 : y (m + 1) - y n = (y (m + 1) - y m) + (y m - y n) := by abel
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add ((h m (hn.trans hm)).trans
        (h1 m (hn₀.trans (hn.trans hm)))) ih).trans (le_of_eq ?_))
      ring
  have h3 : ∀ n m : ℕ, n₀ ≤ n → n ≤ m → ‖y m - y n‖ ≤ 2 * C / n := by
    intro n m hn hnm
    refine (h2 n m hn hnm).trans ?_
    rw [div_eq_mul_inv]
    have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    gcongr
    linarith
  have h4 : CauchySeq fun n ↦ y (n + n₀) := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ ↦ 2 * C / ((n + n₀ : ℕ) : ℝ)) (fun n m hnm ↦ ?_) ?_
    · rw [dist_comm, dist_eq_norm]
      exact h3 _ _ (by omega) (by omega)
    · exact (tendsto_add_atTop_iff_nat n₀).2 (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h4
  refine ⟨z, fun n hn ↦ ?_⟩
  have h5 : Tendsto (fun m ↦ ‖y (m + n₀) - y n‖) atTop (𝓝 ‖z - y n‖) := (hz.sub_const (y n)).norm
  rw [norm_sub_rev]
  refine le_of_tendsto h5 ?_
  filter_upwards [eventually_ge_atTop n] with m hm using h3 n _ hn (by omega)

/-- `0 ≤ 1/n - log(1 + 1/n) ≤ 1/n²` for `n ≥ 1`. -/
theorem inv_sub_log_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) ∈ Set.Icc 0 (1 / (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n = Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hn0.ne']
    congr 1
    push_cast
    field_simp
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + (n : ℝ)⁻¹ by positivity)
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + (n : ℝ)⁻¹ by positivity)
  have h3 : (n : ℝ)⁻¹ - (1 - (1 + (n : ℝ)⁻¹)⁻¹) ≤ 1 / (n : ℝ) ^ 2 := by
    have h4 : (n : ℝ)⁻¹ - (1 - (1 + (n : ℝ)⁻¹)⁻¹) = 1 / (n : ℝ) ^ 2 * (1 + (n : ℝ)⁻¹)⁻¹ := by
      field_simp
      ring
    rw [h4]
    refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
    linarith [inv_pos.2 hn0]
  rw [h0]
  constructor <;> linarith

/-- `‖exp(Z) - 1‖ ≤ ‖Z‖ e^{‖Z‖}`. -/
theorem norm_exp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (Z : 𝔸) : ‖NormedSpace.exp Z - 1‖ ≤ ‖Z‖ * Real.exp ‖Z‖ := by
  have h1 : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹ • Z ^ j)) (NormedSpace.exp Z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 : HasSum (fun j : ℕ ↦ ‖Z‖ * (‖Z‖ ^ j / (j.factorial : ℝ))) (‖Z‖ * Real.exp ‖Z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖Z‖).mul_left _
  have h4 := h2.norm_le_of_bounded h3 fun j ↦ by
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have h5 : ‖Z ^ (j + 1)‖ ≤ ‖Z‖ ^ (j + 1) := norm_pow_le' Z (by omega)
    have h6 : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    calc ((j + 1).factorial : ℝ)⁻¹ * ‖Z ^ (j + 1)‖
        ≤ (j.factorial : ℝ)⁻¹ * ‖Z‖ ^ (j + 1) := by gcongr
      _ = ‖Z‖ * (‖Z‖ ^ j / (j.factorial : ℝ)) := by ring
  simpa using h4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The products `Φ(n)` -/

/-- A matrix that commutes with `Y` commutes with `Y⁻¹`. -/
theorem commute_nonsing_inv_right {X Y : Matrix ι ι ℝ} (h : Commute X Y) : Commute X Y⁻¹ := by
  by_cases hY : IsUnit Y.det
  · have := Y.invertibleOfIsUnitDet hY
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact h.invOf_right
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hY]
    exact Commute.zero_right _

/-- `e^{(s+t)A} = e^{sA} e^{tA}`. -/
theorem exp_add_smul (s t : ℝ) (A : Matrix ι ι ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

/-- The matrix `A` commutes with `e^{sA}`. -/
theorem commute_exp_smul (s : ℝ) (A : Matrix ι ι ℝ) : Commute A (NormedSpace.exp (s • A)) :=
  ((Commute.refl A).smul_right s).exp_right

/-- The matrix `A` commutes with `n^(-A)`. -/
theorem commute_natPow_neg (A : Matrix ι ι ℝ) (n : ℕ) : Commute A (natPow n (-A)) := by
  rw [natPow, smul_neg, ← neg_smul]
  exact commute_exp_smul _ A

/-- `n^A n^(-A) = I`. -/
theorem natPow_mul_natPow_neg (n : ℕ) (A : Matrix ι ι ℝ) : natPow n A * natPow n (-A) = 1 := by
  rw [natPow, natPow, smul_neg, ← neg_smul, ← exp_add_smul]
  simp

/-- `n^(-A) n^A = I`. -/
theorem natPow_neg_mul_natPow (n : ℕ) (A : Matrix ι ι ℝ) : natPow n (-A) * natPow n A = 1 := by
  rw [natPow, natPow, smul_neg, ← neg_smul, ← exp_add_smul]
  simp

/-- The matrix `A` commutes with `I + c A`. -/
theorem commute_one_add_smul (A : Matrix ι ι ℝ) (c : ℝ) : Commute A (1 + c • A) :=
  (Commute.one_right A).add_right ((Commute.refl A).smul_right c)

/-- The matrix `A` commutes with `Φ(n)`. -/
theorem commute_Phi (A : Matrix ι ι ℝ) (n : ℕ) : Commute A (Phi A n) := by
  induction n with
  | zero => exact Commute.one_right A
  | succ n ih => exact (commute_one_add_smul A _).mul_right ih

/-- The matrices `I + A/n` are invertible, since `-n` is not an eigenvalue of `A`. -/
theorem isUnit_one_add_smul {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (n : ℕ) :
    IsUnit (1 + (n : ℝ)⁻¹ • A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ((-(n : ℝ) : ℝ) : ℂ) ∉ eigenvalues A := by
    intro h
    have h2 := hA _ h
    rw [Complex.ofReal_re] at h2
    linarith
  rw [eigenvalues, spectrum.notMem_iff] at h1
  have h2 : algebraMap ℂ (Matrix ι ι ℂ) ((-(n : ℝ) : ℝ) : ℂ) - A.map (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).mapMatrix ((-(n : ℝ)) • (1 + (n : ℝ)⁻¹ • A)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs with h
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [h2, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff, Matrix.det_smul] at h1
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right h1)

/-- If the eigenvalues of `A` have positive real parts, then the products `Φ(n)` are invertible. -/
theorem isUnit_Phi {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (n : ℕ) :
    IsUnit (Phi A n) := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => exact (isUnit_one_add_smul hA n).mul ih

/-! ### The normalised products -/

/-- The normalised products `Ψ(n) = n^(-A) Φ(n)`. -/
@[expose] noncomputable def scaledPhi (A : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  natPow n (-A) * Phi A n

/-- The matrix `A` commutes with `Ψ(n)`. -/
theorem commute_scaledPhi (A : Matrix ι ι ℝ) (n : ℕ) : Commute A (scaledPhi A n) :=
  (commute_natPow_neg A n).mul_right (commute_Phi A n)

/-- The matrices `n^A` are invertible. -/
theorem isUnit_natPow (A : Matrix ι ι ℝ) (n : ℕ) : IsUnit (natPow n A) :=
  Matrix.isUnit_exp _

/-- If the eigenvalues of `A` have positive real parts, then the matrices `Ψ(n)` are invertible. -/
theorem isUnit_scaledPhi {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) (n : ℕ) :
    IsUnit (scaledPhi A n) :=
  (isUnit_natPow _ n).mul (isUnit_Phi hA n)

/-- The exponent in equation (53) of the manuscript. -/
@[expose] noncomputable def productExponent (A : Matrix ι ι ℝ) (j₀ n : ℕ) : Matrix ι ι ℝ :=
  (∑ j ∈ Finset.Ico j₀ n, (j : ℝ)⁻¹ - Real.log n) • A +
    ∑ j ∈ Finset.Ico j₀ n, (logOneAdd ((j : ℝ)⁻¹ • A) - (j : ℝ)⁻¹ • A)

/-- A matrix that commutes with `A` commutes with the exponent. -/
theorem commute_productExponent {A Y : Matrix ι ι ℝ} (h : Commute Y A) (j₀ n : ℕ) :
    Commute Y (productExponent A j₀ n) :=
  (h.smul_right _).add_right (Commute.sum_right _ _ _ fun _ _ ↦
    (commute_logOneAdd (h.smul_right _)).sub_right (h.smul_right _))

/-- **Equation (53)** of the manuscript: if `j₀ ≥ 1` and `‖A/j‖ < 1` for `j ≥ j₀`, then
`n^(-A) Φ(n) = Φ(j₀) exp{(∑_{j₀ ≤ j < n} 1/j - log n) A + ∑_{j₀ ≤ j < n} (log(I + A/j) - A/j)}`
for `n ≥ j₀`. -/
theorem scaledPhi_eq_mul_exp (A : Matrix ι ι ℝ) {j₀ n : ℕ}
    (hj : ∀ j ≥ j₀, ‖(j : ℝ)⁻¹ • A‖ < 1) (hn : j₀ ≤ n) :
    scaledPhi A n = Phi A j₀ * NormedSpace.exp (productExponent A j₀ n) := by
  -- the factors commute, and their logarithms can be added
  have hc : ∀ (Y : Matrix ι ι ℝ), Commute Y A → ∀ s : Finset ℕ,
      Commute Y (∑ j ∈ s, logOneAdd ((j : ℝ)⁻¹ • A)) := fun Y hY s ↦
    Commute.sum_right _ _ _ fun _ _ ↦ commute_logOneAdd (hY.smul_right _)
  have h1 : Phi A n = Phi A j₀ *
      NormedSpace.exp (∑ j ∈ Finset.Ico j₀ n, logOneAdd ((j : ℝ)⁻¹ • A)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h2 : Commute (logOneAdd ((n : ℝ)⁻¹ • A))
          (∑ j ∈ Finset.Ico j₀ n, logOneAdd ((j : ℝ)⁻¹ • A)) :=
        hc _ (commute_logOneAdd ((Commute.refl A).smul_right _)).symm _
      have h3 : Commute (1 + (n : ℝ)⁻¹ • A) (Phi A j₀) :=
        (Commute.one_left _).add_left ((commute_Phi A j₀).smul_left _)
      rw [Phi, ih, Finset.sum_Ico_succ_top hn, add_comm (∑ j ∈ Finset.Ico j₀ n, _),
        Matrix.exp_add_of_commute _ _ h2, exp_logOneAdd (hj n hn), ← mul_assoc, h3.eq, mul_assoc]
  have h2 : productExponent A j₀ n = Real.log n • (-A) +
      ∑ j ∈ Finset.Ico j₀ n, logOneAdd ((j : ℝ)⁻¹ • A) := by
    rw [productExponent, Finset.sum_sub_distrib, ← Finset.sum_smul]
    module
  have h3 : Commute (Real.log n • (-A)) (∑ j ∈ Finset.Ico j₀ n, logOneAdd ((j : ℝ)⁻¹ • A)) :=
    hc _ ((Commute.refl A).neg_left.smul_left _) _
  rw [scaledPhi, h1, h2, Matrix.exp_add_of_commute _ _ h3, ← mul_assoc, ← mul_assoc, natPow,
    (((commute_Phi A j₀).neg_left.smul_left (Real.log n)).exp_left).eq]

/-- The exponent in equation (53) converges, with an error of order `1/n`. -/
theorem exists_productExponent_limit (A : Matrix ι ι ℝ) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hj : ∀ j ≥ j₀, ‖(j : ℝ)⁻¹ • A‖ ≤ 1 / 2) :
    ∃ Y : Matrix ι ι ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ j₀, ‖productExponent A j₀ n - Y‖ ≤ C / n := by
  obtain ⟨Y, hY⟩ := exists_limit_of_norm_sub_le (y := productExponent A j₀) (C := ‖A‖ + ‖A‖ ^ 2)
    (by positivity) hj₀ fun n hn ↦ by
      have hn1 : 1 ≤ n := hj₀.trans hn
      have h1 : productExponent A j₀ (n + 1) - productExponent A j₀ n =
          ((n : ℝ)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n)) • A +
            (logOneAdd ((n : ℝ)⁻¹ • A) - (n : ℝ)⁻¹ • A) := by
        rw [productExponent, productExponent, Finset.sum_Ico_succ_top hn,
          Finset.sum_Ico_succ_top hn]
        module
      obtain ⟨h2, h3⟩ := inv_sub_log_mem_Icc hn1
      rw [h1]
      calc _ ≤ 1 / (n : ℝ) ^ 2 * ‖A‖ + ‖(n : ℝ)⁻¹ • A‖ ^ 2 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ (norm_logOneAdd_sub_le (hj n hn)))
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h2]
            gcongr
        _ = (‖A‖ + ‖A‖ ^ 2) / (n : ℝ) ^ 2 := by
            rw [norm_smul, norm_inv, Real.norm_natCast]
            ring
  exact ⟨Y, 2 * (‖A‖ + ‖A‖ ^ 2), by positivity, hY⟩

/-- **Equation (50)** of the manuscript: the normalised products converge to an invertible matrix,
which commutes with `A`, with an error of order `1/n`. -/
theorem exists_norm_scaledPhi_sub_le {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) :
    ∃ Φ : Matrix ι ι ℝ, IsUnit Φ ∧ Commute A Φ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ‖scaledPhi A n - Φ‖ ≤ C / n := by
  -- the choice of `j₀`
  obtain ⟨j₀, hj₀, hj⟩ : ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j ≥ j₀, ‖(j : ℝ)⁻¹ • A‖ ≤ 1 / 2 := by
    refine ⟨max 1 ⌈2 * ‖A‖⌉₊, le_max_left _ _, fun j hj ↦ ?_⟩
    have hj1 : (0 : ℝ) < j := by exact_mod_cast (le_max_left _ _).trans hj
    have h1 : 2 * ‖A‖ ≤ j := Nat.ceil_le.1 ((le_max_right _ _).trans hj)
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hj1]
    linarith
  obtain ⟨Y, C, hC0, hC⟩ := exists_productExponent_limit A hj₀ hj
  have hAY : ∀ Z : Matrix ι ι ℝ, Commute Z A → Commute Z Y := fun Z hZ ↦ by
    have h1 : Tendsto (productExponent A j₀) atTop (𝓝 Y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _)
        ((eventually_ge_atTop j₀).mono hC) (tendsto_const_div_atTop_nhds_zero_nat C)
    exact tendsto_nhds_unique (tendsto_const_nhds.mul h1)
      ((h1.mul tendsto_const_nhds).congr fun n ↦ (commute_productExponent hZ j₀ n).eq.symm)
  -- the estimate for `n ≥ j₀`
  set Φ : Matrix ι ι ℝ := Phi A j₀ * NormedSpace.exp Y with hΦ
  have h1 : ∀ n ≥ j₀, ‖scaledPhi A n - Φ‖ ≤ ‖Φ‖ * (C * Real.exp C) / n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hj₀.trans hn
    have h2 : Commute Y (productExponent A j₀ n - Y) :=
      (commute_productExponent (hAY A (Commute.refl A)).symm j₀ n).sub_right (Commute.refl Y)
    have h3 : scaledPhi A n - Φ = Φ * (NormedSpace.exp (productExponent A j₀ n - Y) - 1) := by
      rw [scaledPhi_eq_mul_exp A (fun j hj' ↦ (hj j hj').trans_lt (by norm_num)) hn, mul_sub,
        mul_one, hΦ, mul_assoc, ← Matrix.exp_add_of_commute _ _ h2, add_sub_cancel]
    have h4 : ‖productExponent A j₀ n - Y‖ ≤ C := (hC n hn).trans (div_le_self hC0 hn1)
    rw [h3]
    calc _ ≤ ‖Φ‖ * (C / n * Real.exp C) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_exp_sub_one_le _).trans ?_
          gcongr
          exact hC n hn
      _ = ‖Φ‖ * (C * Real.exp C) / n := by ring
  -- the finitely many indices `n < j₀`
  set D : ℝ := ∑ n ∈ Finset.range j₀, n * ‖scaledPhi A n - Φ‖ with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp : IsUnit (NormedSpace.exp Y) := Matrix.isUnit_exp _
  refine ⟨Φ, (isUnit_Phi hA j₀).mul hexp, (commute_Phi A j₀).mul_right
    (hAY A (Commute.refl A)).exp_right, ‖Φ‖ * (C * Real.exp C) + D, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt j₀ n with h2 | h2
  · refine (h1 n h2).trans ?_
    gcongr
    linarith
  · have h3 : (n : ℝ) * ‖scaledPhi A n - Φ‖ ≤ D :=
      Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ) * ‖scaledPhi A n - Φ‖)
        (fun _ _ ↦ by positivity) (Finset.mem_range.2 h2)
    rw [le_div_iff₀ hn0, mul_comm]
    have h4 : 0 ≤ ‖Φ‖ * (C * Real.exp C) := by positivity
    linarith

/-- Equations (50) and (54) of the manuscript: the normalised products converge to an invertible
matrix with the rate `1/n`, and the products and their inverses are bounded. -/
theorem exists_scaledPhi_limit {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) :
    ∃ Φ : Matrix ι ι ℝ, IsUnit Φ ∧ Commute A Φ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, 1 ≤ n → ‖scaledPhi A n‖ ≤ C) ∧
      (∀ n : ℕ, 1 ≤ n → ‖(scaledPhi A n)⁻¹‖ ≤ C) ∧
      ∀ n : ℕ, 1 ≤ n → ‖scaledPhi A n - Φ‖ ≤ C / n := by
  obtain ⟨Φ, hΦ, hAΦ, C, hC0, hC⟩ := exists_norm_scaledPhi_sub_le hA
  have h1 : Tendsto (scaledPhi A) atTop (𝓝 Φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _)
      ((eventually_ge_atTop 1).mono hC) (tendsto_const_div_atTop_nhds_zero_nat C)
  -- a convergent sequence is bounded, and the inverses converge to the inverse of the limit
  have h2 : Tendsto (fun n ↦ (scaledPhi A n)⁻¹) atTop (𝓝 Φ⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    obtain ⟨u, rfl⟩ := hΦ
    exact (NormedRing.inverse_continuousAt u).tendsto.comp h1
  obtain ⟨D₁, hD₁⟩ := h1.norm.bddAbove_range
  obtain ⟨D₂, hD₂⟩ := h2.norm.bddAbove_range
  refine ⟨Φ, hΦ, hAΦ, C + |D₁| + |D₂|, by positivity, fun n _ ↦ ?_, fun n _ ↦ ?_, fun n hn ↦ ?_⟩
  · linarith [hD₁ ⟨n, rfl⟩, le_abs_self D₁, abs_nonneg D₂]
  · linarith [hD₂ ⟨n, rfl⟩, le_abs_self D₂, abs_nonneg D₁]
  · refine (hC n hn).trans ?_
    gcongr
    linarith [abs_nonneg D₁, abs_nonneg D₂]

/-- `k^A n^(-A) Φ(n) Φ(k)⁻¹ = Ψ(n) Ψ(k)⁻¹`. -/
theorem natPow_mul_Phi_mul_inv (A : Matrix ι ι ℝ) (n k : ℕ) :
    natPow k A * natPow n (-A) * Phi A n * (Phi A k)⁻¹ = scaledPhi A n * (scaledPhi A k)⁻¹ := by
  have h1 : (scaledPhi A k)⁻¹ = (Phi A k)⁻¹ * natPow k A := by
    rw [scaledPhi, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (natPow_neg_mul_natPow k A)]
  have h2 : Commute (natPow k A) (scaledPhi A n * (Phi A k)⁻¹) := by
    have h3 : Commute (natPow k A) (Phi A k)⁻¹ :=
      commute_nonsing_inv_right ((commute_Phi A k).smul_left _).exp_left
    exact ((commute_scaledPhi A n).smul_left _).exp_left.mul_right h3
  rw [h1, ← mul_assoc, ← h2.eq, scaledPhi]
  simp only [mul_assoc]

/-- `Φ(n) Φ(k)⁻¹ = (n/k)^A Ψ(n) Ψ(k)⁻¹`. -/
theorem Phi_mul_inv_eq (A : Matrix ι ι ℝ) (n k : ℕ) :
    Phi A n * (Phi A k)⁻¹ = NormedSpace.exp ((Real.log n - Real.log k) • A) *
      (scaledPhi A n * (scaledPhi A k)⁻¹) := by
  rw [← natPow_mul_Phi_mul_inv]
  have h1 : NormedSpace.exp ((Real.log n - Real.log k) • A) * (natPow k A * natPow n (-A)) = 1 := by
    rw [natPow, natPow, smul_neg, ← neg_smul, ← exp_add_smul, ← exp_add_smul]
    ring_nf
    simp
  simp only [← mul_assoc] at h1 ⊢
  rw [h1, one_mul]

/-- **Lemma 3.1** of the manuscript, the limit: `n^(-A) Φ(n)` converges to an invertible matrix,
which commutes with `A`, with an error of order `1/n`, and
`‖k^A n^(-A) Φ(n) Φ(k)⁻¹ - I‖ ≤ C (1/n + 1/k)`. -/
theorem exists_Phi_limit {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) :
    ∃ Φ : Matrix ι ι ℝ, IsUnit Φ ∧ Commute A Φ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, 1 ≤ n → ‖natPow n (-A) * Phi A n - Φ‖ ≤ C / n) ∧
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        ‖natPow k A * natPow n (-A) * Phi A n * (Phi A k)⁻¹ - 1‖ ≤ C * (1 / n + 1 / k) := by
  obtain ⟨Φ, hΦ, hΦA, C, hC0, -, hC₂, hC₃⟩ := exists_scaledPhi_limit hA
  refine ⟨Φ, hΦ, hΦA, C + C * C, by positivity, fun n hn ↦ ?_, fun n k hn hk ↦ ?_⟩
  · refine (hC₃ n hn).trans ?_
    gcongr
    nlinarith
  · have h1 : scaledPhi A k * (scaledPhi A k)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_scaledPhi hA k))
    have h2 : natPow k A * natPow n (-A) * Phi A n * (Phi A k)⁻¹ - 1 =
        ((scaledPhi A n - Φ) - (scaledPhi A k - Φ)) * (scaledPhi A k)⁻¹ := by
      rw [natPow_mul_Phi_mul_inv, sub_sub_sub_cancel_right, sub_mul, h1]
    rw [h2]
    calc ‖((scaledPhi A n - Φ) - (scaledPhi A k - Φ)) * (scaledPhi A k)⁻¹‖
        ≤ ‖(scaledPhi A n - Φ) - (scaledPhi A k - Φ)‖ * ‖(scaledPhi A k)⁻¹‖ := norm_mul_le _ _
      _ ≤ (C / n + C / k) * C := by
          refine mul_le_mul ?_ (hC₂ k hk) (norm_nonneg _) (by positivity)
          exact (norm_sub_le _ _).trans (add_le_add (hC₃ n hn) (hC₃ k hk))
      _ ≤ (C + C * C) * (1 / n + 1 / k) := by
          have h3 : 0 ≤ C * (1 / (n : ℝ) + 1 / k) := by positivity
          calc (C / n + C / k) * C = C * C * (1 / (n : ℝ) + 1 / k) := by ring
            _ ≤ (C + C * C) * (1 / (n : ℝ) + 1 / k) := by linarith

/-- The matrices `Ψ(n) Ψ(k)⁻¹` are bounded for `n, k ≥ 1`. -/
theorem exists_norm_scaledPhi_mul_inv_le {A : Matrix ι ι ℝ}
    (hA : ∀ z ∈ eigenvalues A, 0 < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ‖scaledPhi A n * (scaledPhi A k)⁻¹‖ ≤ C := by
  obtain ⟨-, -, -, C, hC0, hC₁, hC₂, -⟩ := exists_scaledPhi_limit hA
  exact ⟨C * C, by positivity, fun n k hn hk ↦ (norm_mul_le _ _).trans
    (mul_le_mul (hC₁ n hn) (hC₂ k hk) (norm_nonneg _) hC0)⟩

/-- **Lemma 3.1** of the manuscript, the bound for `k ≤ n`: if the eigenvalues of `A` have real
parts in `(0, a)`, then `‖Φ(n) Φ(k)⁻¹‖ ≤ C (n/k)^a`. -/
theorem exists_norm_Phi_mul_inv_le {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) {a : ℝ}
    (ha : ∀ z ∈ eigenvalues A, z.re < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((n : ℝ) / k) ^ a := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_smul_le ha
  obtain ⟨D, hD0, hD⟩ := exists_norm_scaledPhi_mul_inv_le hA
  refine ⟨C * D, by positivity, fun k n hk hkn ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := hk0.trans_le hkn'
  rw [Phi_mul_inv_eq, Real.rpow_def_of_pos (by positivity), Real.log_div hn0.ne' hk0.ne',
    mul_comm (Real.log n - Real.log k)]
  calc _ ≤ ‖NormedSpace.exp ((Real.log n - Real.log k) • A)‖ *
        ‖scaledPhi A n * (scaledPhi A k)⁻¹‖ := norm_mul_le _ _
    _ ≤ (C * Real.exp (a * (Real.log n - Real.log k))) * D :=
        mul_le_mul (hC _ (sub_nonneg.2 (Real.log_le_log hk0 hkn')))
          (hD n k (hk.trans hkn) hk) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Lemma 3.1** of the manuscript, the bound for `k ≥ n`: if the eigenvalues of `A` have positive
real parts that are greater than `b`, then `‖Φ(n) Φ(k)⁻¹‖ ≤ C (k/n)^(-b)`. -/
theorem exists_norm_Phi_mul_inv_le_of_ge {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re)
    {b : ℝ} (hb : ∀ z ∈ eigenvalues A, b < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 1 ≤ n → n ≤ k →
      ‖Phi A n * (Phi A k)⁻¹‖ ≤ C * ((k : ℝ) / n) ^ (-b) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_neg_smul_le hb
  obtain ⟨D, hD0, hD⟩ := exists_norm_scaledPhi_mul_inv_le hA
  refine ⟨C * D, by positivity, fun n k hn hnk ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hk0 : (0 : ℝ) < k := hn0.trans_le hnk'
  rw [Phi_mul_inv_eq, Real.rpow_def_of_pos (by positivity), Real.log_div hk0.ne' hn0.ne',
    mul_comm (Real.log k - Real.log n), ← neg_sub (Real.log k)]
  calc _ ≤ ‖NormedSpace.exp ((-(Real.log k - Real.log n)) • A)‖ *
        ‖scaledPhi A n * (scaledPhi A k)⁻¹‖ := norm_mul_le _ _
    _ ≤ (C * Real.exp (-b * (Real.log k - Real.log n))) * D :=
        mul_le_mul (hC _ (sub_nonneg.2 (Real.log_le_log hn0 hnk')))
          (hD n k hn (hn.trans hnk)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RWSD
