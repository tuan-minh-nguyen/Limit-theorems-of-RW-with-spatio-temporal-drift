module

public import RWSD.Linear.Spectrum

/-! # The products `Φ(n) = ∏_{j=1}^{n-1} (I + A/j)`

This file contains Lemma 3.1 of the manuscript. Let `A` be a real matrix whose eigenvalues have
positive real parts, and set `Ψ(n) = n^(-A) Φ(n)`. All matrices in question commute, and
`Ψ(n+1) = (1 + E_n) Ψ(n)` with `1 + E_n = (1 + 1/n)^(-A) (1 + A/n)` and `‖E_n‖ ≤ C / n²`.
Therefore `Ψ(n)` converges with the rate `1/n`. The inverses satisfy a recursion of the same form,
and hence the limit is invertible. The bounds for `Φ(n) Φ(k)⁻¹ = (n/k)^A Ψ(n) Ψ(k)⁻¹` follow from
the growth of the powers of `A`. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace RWSD

/-! ### Estimates in a Banach algebra -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]

/-- The remainder of the first-order expansion of the exponential:
`‖e^X - 1 - X‖ ≤ ‖X‖² e^{‖X‖}`. -/
theorem norm_exp_sub_one_sub_self_le [NormedAlgebra ℝ 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have h1 : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹ • X ^ j)) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h2 := (hasSum_nat_add_iff' 2).2 h1
  have h3 : HasSum (fun j : ℕ ↦ ‖X‖ ^ 2 * (‖X‖ ^ j / (j.factorial : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖X‖).mul_left _
  have h4 := h2.norm_le_of_bounded h3 fun j ↦ by
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have h5 : ‖X ^ (j + 2)‖ ≤ ‖X‖ ^ (j + 2) := norm_pow_le' X (by omega)
    have h6 : (j.factorial : ℝ) ≤ ((j + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    calc ((j + 2).factorial : ℝ)⁻¹ * ‖X ^ (j + 2)‖
        ≤ (j.factorial : ℝ)⁻¹ * ‖X‖ ^ (j + 2) := by gcongr
      _ = ‖X‖ ^ 2 * (‖X‖ ^ j / (j.factorial : ℝ)) := by ring
  simpa [Finset.sum_range_succ, sub_sub] using h4

/-- `‖(1 + 1/n)^(-A) (1 + A/n) - 1‖ ≤ C / n²` for `n ≥ 1`. -/
theorem exists_norm_exp_log_mul_sub_one_le [NormedAlgebra ℝ 𝔸] (A : 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖NormedSpace.exp ((-Real.log (1 + (n : ℝ)⁻¹)) • A) * (1 + (n : ℝ)⁻¹ • A) - 1‖ ≤
        C / (n : ℝ) ^ 2 := by
  refine ⟨‖A‖ + ‖A‖ ^ 2 + ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖A‖), by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := (n : ℝ)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  set l : ℝ := Real.log (1 + u) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hl1 : l ≤ u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
    linarith
  have hl2 : u - l ≤ u ^ 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u by linarith)
    have h2 : u - (1 - (1 + u)⁻¹) ≤ u ^ 2 := by
      have h3 : u - (1 - (1 + u)⁻¹) = u ^ 2 * (1 + u)⁻¹ := by
        field_simp
        ring
      rw [h3]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    linarith
  set X : 𝔸 := (-l) • A with hX
  have hX1 : ‖X‖ ≤ u * ‖A‖ := by
    rw [hX, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hl0]
    gcongr
  have hX2 : ‖X‖ ≤ ‖A‖ := hX1.trans (mul_le_of_le_one_left (norm_nonneg _) hu1)
  set r : 𝔸 := NormedSpace.exp X - 1 - X with hr
  have hr1 : ‖r‖ ≤ u ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
    calc ‖r‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := norm_exp_sub_one_sub_self_le X
      _ ≤ (u * ‖A‖) ^ 2 * Real.exp ‖A‖ := by gcongr
      _ = u ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by ring
  have h1 : NormedSpace.exp X * (1 + u • A) - 1 =
      (u - l) • A - (l * u) • (A * A) + (r + u • (r * A)) := by
    have h2 : NormedSpace.exp X = 1 + X + r := by rw [hr]; abel
    rw [h2, hX]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    module
  have h3 : ‖(u - l) • A‖ ≤ u ^ 2 * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    gcongr
  have h4 : ‖(l * u) • (A * A)‖ ≤ u ^ 2 * ‖A‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc l * u * ‖A * A‖ ≤ u * u * (‖A‖ * ‖A‖) := by
          gcongr
          exact norm_mul_le _ _
      _ = u ^ 2 * ‖A‖ ^ 2 := by ring
  have h5 : ‖r + u • (r * A)‖ ≤ u ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) * (1 + ‖A‖) := by
    calc ‖r + u • (r * A)‖ ≤ ‖r‖ + ‖u • (r * A)‖ := norm_add_le _ _
      _ ≤ ‖r‖ + 1 * (‖r‖ * ‖A‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu0]
          gcongr
          exact norm_mul_le _ _
      _ = ‖r‖ * (1 + ‖A‖) := by ring
      _ ≤ _ := by gcongr
  rw [h1]
  calc ‖(u - l) • A - (l * u) • (A * A) + (r + u • (r * A))‖
      ≤ u ^ 2 * ‖A‖ + u ^ 2 * ‖A‖ ^ 2 +
        u ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) * (1 + ‖A‖) :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h3 h4)) h5)
    _ = (‖A‖ + ‖A‖ ^ 2 + ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖A‖)) / (n : ℝ) ^ 2 := by
        rw [hu]
        field_simp

/-- If `x_{n+1} = (1 + E_n) x_n` for `n ≥ 1`, where `‖E_n‖ ≤ C / n²`, then the sequence `x_n` is
bounded and converges with the rate `1/n`. -/
theorem exists_limit_of_recursion {x E : ℕ → 𝔸} {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ n : ℕ, 1 ≤ n → ‖E n‖ ≤ C / (n : ℝ) ^ 2)
    (hx : ∀ n : ℕ, 1 ≤ n → x (n + 1) = (1 + E n) * x n) :
    ∃ y : 𝔸, ∃ D : ℝ, 0 ≤ D ∧ (∀ n : ℕ, 1 ≤ n → ‖x n‖ ≤ D) ∧
      ∀ n : ℕ, 1 ≤ n → ‖x n - y‖ ≤ D / n := by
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
  have h2 : ∀ n : ℕ, 1 ≤ n → ‖x n‖ ≤ ‖x 1‖ * Real.exp (2 * C * (1 - (n : ℝ)⁻¹)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h3 : ‖x (n + 1)‖ ≤ (1 + C / (n : ℝ) ^ 2) * ‖x n‖ := by
        rw [hx n hn, add_mul, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [add_mul, one_mul]
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hE n hn) (norm_nonneg _))
      have h4 : 1 + C / (n : ℝ) ^ 2 ≤ Real.exp (C / (n : ℝ) ^ 2) := by
        have := Real.add_one_le_exp (C / (n : ℝ) ^ 2)
        linarith
      calc ‖x (n + 1)‖ ≤ Real.exp (C / (n : ℝ) ^ 2) *
            (‖x 1‖ * Real.exp (2 * C * (1 - (n : ℝ)⁻¹))) := by
            refine h3.trans ?_
            gcongr
        _ = ‖x 1‖ * Real.exp (C / (n : ℝ) ^ 2 + 2 * C * (1 - (n : ℝ)⁻¹)) := by
            rw [Real.exp_add]
            ring
        _ ≤ ‖x 1‖ * Real.exp (2 * C * (1 - ((n + 1 : ℕ) : ℝ)⁻¹)) := by
            gcongr
            linarith [h1 n hn]
  set D : ℝ := ‖x 1‖ * Real.exp (2 * C) with hD
  have hD0 : 0 ≤ D := by positivity
  have h3 : ∀ n : ℕ, 1 ≤ n → ‖x n‖ ≤ D := by
    intro n hn
    refine (h2 n hn).trans ?_
    have h4 : 0 ≤ 2 * C * (n : ℝ)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith
  have h4 : ∀ n m : ℕ, 1 ≤ n → n ≤ m →
      ‖x m - x n‖ ≤ 2 * C * D * ((n : ℝ)⁻¹ - (m : ℝ)⁻¹) := by
    intro n m hn hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : 1 ≤ m := hn.trans hm
      have h5 : ‖x (m + 1) - x m‖ ≤ 2 * C * D * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹) := by
        have h6 : x (m + 1) - x m = E m * x m := by
          rw [hx m hm1, add_mul, one_mul, add_sub_cancel_left]
        rw [h6]
        calc ‖E m * x m‖ ≤ ‖E m‖ * ‖x m‖ := norm_mul_le _ _
          _ ≤ (2 * C * ((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹)) * D :=
              mul_le_mul ((hE m hm1).trans (h1 m hm1)) (h3 m hm1) (norm_nonneg _)
                ((by positivity : (0 : ℝ) ≤ C / (m : ℝ) ^ 2).trans (h1 m hm1))
          _ = _ := by ring
      have h7 : x (m + 1) - x n = (x (m + 1) - x m) + (x m - x n) := by abel
      rw [h7]
      refine (norm_add_le _ _).trans ((add_le_add h5 ih).trans (le_of_eq ?_))
      ring
  have h5 : ∀ n m : ℕ, 1 ≤ n → n ≤ m → ‖x m - x n‖ ≤ 2 * C * D / n := by
    intro n m hn hnm
    refine (h4 n m hn hnm).trans ?_
    rw [div_eq_mul_inv]
    have h6 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    gcongr
    linarith
  have h6 : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ ↦ if n = 0 then ‖x 0‖ + D else 2 * C * D / n)
      (fun n m hnm ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [if_pos rfl]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [dist_self]
          positivity
        · rw [dist_eq_norm]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (h3 m hm))
      · rw [if_neg hn.ne', dist_comm, dist_eq_norm]
        exact h5 n m hn hnm
    · refine (tendsto_const_div_atTop_nhds_zero_nat (2 * C * D)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [if_neg (by omega)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h6
  refine ⟨y, D + 2 * C * D, by positivity, fun n hn ↦ (h3 n hn).trans ?_, fun n hn ↦ ?_⟩
  · have : 0 ≤ 2 * C * D := by positivity
    linarith
  · have h7 : Tendsto (fun m ↦ ‖x m - x n‖) atTop (𝓝 ‖y - x n‖) :=
      (hy.sub_const (x n)).norm
    have h8 : ‖y - x n‖ ≤ 2 * C * D / n := by
      refine le_of_tendsto h7 ?_
      filter_upwards [eventually_ge_atTop n] with m hm using h5 n m hn hm
    rw [norm_sub_rev]
    refine h8.trans ?_
    gcongr
    linarith

/-- If `g_n` are units with `‖g_n - 1‖ ≤ C / n²`, then the inverses satisfy an estimate of the same
form. -/
theorem exists_norm_inverse_sub_one_le {g : ℕ → 𝔸} {C : ℝ}
    (hg : ∀ n : ℕ, 1 ≤ n → IsUnit (g n))
    (hC : ∀ n : ℕ, 1 ≤ n → ‖g n - 1‖ ≤ C / (n : ℝ) ^ 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ‖Ring.inverse (g n) - 1‖ ≤ D / (n : ℝ) ^ 2 := by
  have h1 : Tendsto (fun n ↦ g n - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ C / (n : ℝ) ^ 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using hC n hn
    · exact Tendsto.const_div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop) C
  have h2 : Tendsto g atTop (𝓝 ((1 : 𝔸ˣ) : 𝔸)) := by
    simpa using h1.add_const (1 : 𝔸)
  have h3 : Tendsto (fun n ↦ Ring.inverse (g n)) atTop (𝓝 (Ring.inverse ((1 : 𝔸ˣ) : 𝔸))) :=
    (NormedRing.inverse_continuousAt (1 : 𝔸ˣ)).tendsto.comp h2
  obtain ⟨M, hM⟩ := h3.norm.bddAbove_range
  have hM1 : ∀ n, ‖Ring.inverse (g n)‖ ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM1 0)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 le_rfl)
  refine ⟨M * C, by positivity, fun n hn ↦ ?_⟩
  have h4 : Ring.inverse (g n) - 1 = Ring.inverse (g n) * (1 - g n) := by
    rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ (hg n hn)]
  rw [h4]
  calc ‖Ring.inverse (g n) * (1 - g n)‖ ≤ ‖Ring.inverse (g n)‖ * ‖1 - g n‖ := norm_mul_le _ _
    _ ≤ M * (C / (n : ℝ) ^ 2) := by
        rw [norm_sub_rev]
        exact mul_le_mul (hM1 n) (hC n hn) (norm_nonneg _) hM0
    _ = M * C / (n : ℝ) ^ 2 := by ring

end Algebra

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

/-- `Ψ(n+1) = (1 + 1/n)^(-A) (1 + A/n) Ψ(n)` for `n ≥ 1`. -/
theorem scaledPhi_succ (A : Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) :
    scaledPhi A (n + 1) = NormedSpace.exp ((-Real.log (1 + (n : ℝ)⁻¹)) • A) *
      (1 + (n : ℝ)⁻¹ • A) * scaledPhi A n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : natPow (n + 1) (-A) =
      NormedSpace.exp ((-Real.log (1 + (n : ℝ)⁻¹)) • A) * natPow n (-A) := by
    rw [natPow, natPow, smul_neg, smul_neg, ← neg_smul, ← neg_smul, ← exp_add_smul]
    congr 2
    have h2 : ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)⁻¹) * n := by
      push_cast
      field_simp
    rw [h2, Real.log_mul (by positivity) hn0.ne']
    ring
  have h2 : Commute (natPow n (-A)) (1 + (n : ℝ)⁻¹ • A) :=
    (Commute.one_right _).add_right ((commute_natPow_neg A n).symm.smul_right _)
  rw [scaledPhi, scaledPhi, Phi, h1, mul_assoc, ← mul_assoc (natPow n (-A)), h2.eq]
  simp only [mul_assoc]

/-- The normalised products converge to an invertible matrix with the rate `1/n`, and the products
and their inverses are bounded. -/
theorem exists_scaledPhi_limit {A : Matrix ι ι ℝ} (hA : ∀ z ∈ eigenvalues A, 0 < z.re) :
    ∃ Φ : Matrix ι ι ℝ, IsUnit Φ ∧ Commute A Φ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, 1 ≤ n → ‖scaledPhi A n‖ ≤ C) ∧
      (∀ n : ℕ, 1 ≤ n → ‖(scaledPhi A n)⁻¹‖ ≤ C) ∧
      ∀ n : ℕ, 1 ≤ n → ‖scaledPhi A n - Φ‖ ≤ C / n := by
  set g : ℕ → Matrix ι ι ℝ := fun n ↦
    NormedSpace.exp ((-Real.log (1 + (n : ℝ)⁻¹)) • A) * (1 + (n : ℝ)⁻¹ • A) with hg
  have hgu : ∀ n, IsUnit (g n) := fun n ↦ (Matrix.isUnit_exp _).mul (isUnit_one_add_smul hA n)
  have hgc : ∀ n k, Commute (g n) (scaledPhi A k) := fun n k ↦
    ((commute_scaledPhi A k).smul_left _).exp_left.mul_left
      ((Commute.one_left _).add_left ((commute_scaledPhi A k).smul_left _))
  have hgs : ∀ n : ℕ, 1 ≤ n → scaledPhi A (n + 1) = g n * scaledPhi A n := fun n hn ↦
    scaledPhi_succ A hn
  obtain ⟨C, hC0, hC⟩ := exists_norm_exp_log_mul_sub_one_le A
  obtain ⟨D, hD0, hD⟩ := exists_norm_inverse_sub_one_le (fun n _ ↦ hgu n) hC
  obtain ⟨Φ, C₁, hC₁, hb₁, hl₁⟩ := exists_limit_of_recursion (x := scaledPhi A)
    (E := fun n ↦ g n - 1) hC0 hC fun n hn ↦ by rw [add_sub_cancel, hgs n hn]
  obtain ⟨Θ, C₂, hC₂, hb₂, hl₂⟩ := exists_limit_of_recursion (x := fun n ↦ (scaledPhi A n)⁻¹)
    (E := fun n ↦ Ring.inverse (g n) - 1) hD0 hD fun n hn ↦ by
      rw [add_sub_cancel, ← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.mul_inv_rev,
        ← (hgc n n).eq, hgs n hn]
  have h0 : Tendsto (fun n : ℕ ↦ C₁ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C₁
  have h1 : Tendsto (scaledPhi A) atTop (𝓝 Φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with n hn using hl₁ n hn
  have h2 : Tendsto (fun n ↦ (scaledPhi A n)⁻¹) atTop (𝓝 Θ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C₂)
    filter_upwards [eventually_ge_atTop 1] with n hn using hl₂ n hn
  have h3 : Φ * Θ = 1 := by
    refine tendsto_nhds_unique (h1.mul h2) ?_
    refine tendsto_const_nhds.congr fun n ↦ ?_
    exact (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (isUnit_scaledPhi hA n))).symm
  refine ⟨Φ, IsUnit.of_mul_eq_one Θ h3, ?_, C₁ + C₂, by positivity,
    fun n hn ↦ (hb₁ n hn).trans (by linarith), fun n hn ↦ (hb₂ n hn).trans (by linarith),
    fun n hn ↦ (hl₁ n hn).trans (by gcongr; linarith)⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.mul h1)
    ((h1.mul tendsto_const_nhds).congr fun n ↦ (commute_scaledPhi A n).eq.symm)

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
