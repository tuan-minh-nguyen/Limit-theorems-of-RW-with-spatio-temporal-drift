module

public import RWSD.Linear.CenterArray
public import RWSD.Linear.Critical

/-! # The normalising matrices in the critical case

Suppose that `A = Q J Q⁻¹`, where `J` is a complex matrix in Jordan form whose eigenvalues have the real part
`1/2`. The manuscript uses the matrices `D_n = Q diag((log n)^(m_r - 1/2), …, (log n)^(1/2)) Q⁻¹`.

* If `D_n` is a real matrix, we show that `L_n = D_n⁻¹` satisfies the estimate (4.42) and that the covariances
  of the critical array converge to `Ξ_c = Q 𝒱 Q*` (equation (4.48)).
* For a general matrix `Q` the matrix `D_n` is complex. We then consider the real and the imaginary parts of
  `D_n⁻¹`, that is, the matrix `L_n = (Re D_n⁻¹; Im D_n⁻¹)`. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `A = Q J Q⁻¹`, where `J` is the matrix in Jordan form with the blocks `lam r I + N` of size `m r`, and
`Re (lam r) = 1/2` for all `r`. The matrix `Q'` is the inverse of `Q`. -/
structure IsCriticalJordanForm {R : ℕ} (A : Matrix ι ι ℝ) (m : Fin R → ℕ) (lam : Fin R → ℂ)
    (Q : Matrix ι (Σ r, Fin (m r)) ℂ) (Q' : Matrix (Σ r, Fin (m r)) ι ℂ) : Prop where
  mul_inv : Q * Q' = 1
  inv_mul : Q' * Q = 1
  eq_mul : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q'
  re_eq : ∀ r, (lam r).re = 1 / 2

variable {R : ℕ} {A : Matrix ι ι ℝ} {m : Fin R → ℕ} {lam : Fin R → ℂ}
  {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ}

omit [DecidableEq κ] in
/-- Bounds for the entries give the estimate (4.42). -/
theorem hasCriticalBound_of_entry_le {L : ℕ → Matrix κ ι ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n → ∀ i j,
      |(L n * natPow k (-A)) i j| ≤ C / Real.sqrt (k * Real.log n)) : HasCriticalBound A L := by
  refine ⟨Fintype.card κ * (Fintype.card ι * C), by positivity, fun n k hn hk hkn ↦ ?_⟩
  calc ‖L n * natPow k (-A)‖ ≤ ∑ i, ∑ j, |(L n * natPow k (-A)) i j| := norm_le_sum_abs _
    _ ≤ ∑ _i : κ, ∑ _j : ι, C / Real.sqrt (k * Real.log n) := by
        gcongr with i _ j _
        exact h n k hn hk hkn i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem logScale_mul_inv (m : Fin R → ℕ) {n : ℕ} (hn : 3 ≤ n) :
    logScale m n * (logScale m n)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  rw [logScale, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro q _
  have h1 : 0 < Real.log n := one_pos.trans (one_lt_log hn)
  exact_mod_cast (Real.rpow_pos_of_pos h1 _).ne'

/-- If `Q'` is the inverse of `Q`, then `(Q S Q')⁻¹ = Q S⁻¹ Q'`. This holds for singular matrices `S` as well,
where the inverse is zero by convention. -/
theorem inv_mul_mul (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1)
    (S : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) : (Q * S * Q')⁻¹ = Q * S⁻¹ * Q' := by
  by_cases hS : IsUnit S.det
  · refine Matrix.inv_eq_right_inv ?_
    calc Q * S * Q' * (Q * S⁻¹ * Q') = Q * (S * (Q' * Q) * S⁻¹) * Q' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ', Matrix.mul_one, Matrix.mul_nonsing_inv S hS, Matrix.mul_one, hQ]
  · have h1 : ¬ IsUnit (Q * S * Q').det := fun h2 ↦ by
      refine hS ?_
      have h3 : S * (Q' * (Q * S * Q')⁻¹ * Q) = 1 := by
        calc S * (Q' * (Q * S * Q')⁻¹ * Q)
            = Q' * Q * (S * (Q' * (Q * S * Q')⁻¹ * Q)) := by rw [hQ', Matrix.one_mul]
          _ = Q' * (Q * S * Q' * (Q * S * Q')⁻¹) * Q := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ h2, Matrix.mul_one, hQ']
      exact Matrix.isUnit_det_of_right_inverse h3
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ hS,
      Matrix.mul_zero, Matrix.zero_mul]

/-! ### Real normalising matrices -/

/-- If `D_n` is real, then `D_n⁻¹ = Q diag(…)⁻¹ Q⁻¹`. -/
theorem map_inv_eq_of_map_eq (hJ : IsCriticalJordanForm A m lam Q Q') {D : Matrix ι ι ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hD : D.map (algebraMap ℝ ℂ) = Q * logScale m n * Q') :
    D⁻¹.map (algebraMap ℝ ℂ) = Q * (logScale m n)⁻¹ * Q' := by
  have h1 : D.map (algebraMap ℝ ℂ) * (Q * (logScale m n)⁻¹ * Q') = 1 := by
    rw [hD]
    calc Q * logScale m n * Q' * (Q * (logScale m n)⁻¹ * Q')
        = Q * (logScale m n * (Q' * Q) * (logScale m n)⁻¹) * Q' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hJ.inv_mul, Matrix.mul_one, logScale_mul_inv m hn, Matrix.mul_one, hJ.mul_inv]
  have h2 : IsUnit D.det := by
    have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h3
    have h4 : (D.map (algebraMap ℝ ℂ)).det = ((D.det : ℝ) : ℂ) :=
      (RingHom.map_det (algebraMap ℝ ℂ) D).symm
    rw [isUnit_iff_ne_zero]
    intro h5
    rw [h4, h5, Complex.ofReal_zero, zero_mul] at h3
    exact zero_ne_one h3
  have h3 : D⁻¹.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul D h2, Matrix.map_one _ (map_zero _) (map_one _)]
  calc D⁻¹.map (algebraMap ℝ ℂ)
      = D⁻¹.map (algebraMap ℝ ℂ) * (D.map (algebraMap ℝ ℂ) * (Q * (logScale m n)⁻¹ * Q')) := by
        rw [h1, Matrix.mul_one]
    _ = Q * (logScale m n)⁻¹ * Q' := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]

/-- Equation (4.42) of the manuscript for real matrices `D_n`. -/
theorem hasCriticalBound_inv (hJ : IsCriticalJordanForm A m lam Q Q') {D : ℕ → Matrix ι ι ℝ}
    (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * logScale m n * Q') :
    HasCriticalBound A fun n ↦ (D n)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_critical_le hJ.re_eq hJ.mul_inv hJ.inv_mul hJ.eq_mul
  refine hasCriticalBound_of_entry_le hC0 fun n k hn hk hkn i j ↦ ?_
  have h1 := hC n k hn hk hkn i j
  rw [← map_inv_eq_of_map_eq hJ hn (hD n), ← Matrix.map_mul, Matrix.map_apply] at h1
  simpa using h1

/-- For real matrices `D_n` the covariances of the critical array are real, and so is their limit
`Q 𝒱 Q*`. -/
theorem exists_tendsto_critical_covariance_real (hJ : IsCriticalJordanForm A m lam Q Q')
    {D : ℕ → Matrix ι ι ℝ} (hD : ∀ n, (D n).map (algebraMap ℝ ℂ) = Q * logScale m n * Q')
    (K : Matrix ι ι ℝ) :
    ∃ Ξ : Matrix ι ι ℝ, Ξ.map (algebraMap ℝ ℂ) =
        Q * criticalMatrix m lam lam (Q' * K.map (algebraMap ℝ ℂ) * Q'.conjTranspose) *
          Q.conjTranspose ∧
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ((D n)⁻¹ * natPow k (-A)) * K *
        ((D n)⁻¹ * natPow k (-A)).transpose) atTop (𝓝 Ξ) := by
  set V := Q * criticalMatrix m lam lam (Q' * K.map (algebraMap ℝ ℂ) * Q'.conjTranspose) *
    Q.conjTranspose with hV
  have h1 := tendsto_critical_covariance hJ.re_eq hJ.mul_inv hJ.inv_mul hJ.eq_mul
    (K.map (algebraMap ℝ ℂ))
  -- the complex matrices are the images of the real matrices
  have h2 : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n,
      (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)) * K.map (algebraMap ℝ ℂ) *
        (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)).conjTranspose =
      (∑ k ∈ Finset.Icc 1 n, ((D n)⁻¹ * natPow k (-A)) * K *
        ((D n)⁻¹ * natPow k (-A)).transpose).map (algebraMap ℝ ℂ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h3 : ∀ M : Matrix ι ι ℝ, (M.map (algebraMap ℝ ℂ)).conjTranspose =
        M.transpose.map (algebraMap ℝ ℂ) := fun M ↦ by
      ext i j
      simp
    rw [← map_inv_eq_of_map_eq hJ hn (hD n)]
    simp only [← Matrix.map_mul, h3]
    exact (map_sum (algebraMap ℝ ℂ).mapMatrix _ _).symm
  have h4 : ∀ i j, Tendsto (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, ((D n)⁻¹ * natPow k (-A)) * K *
      ((D n)⁻¹ * natPow k (-A)).transpose) i j : ℝ) : ℂ)) atTop (𝓝 (V i j)) := fun i j ↦ by
    have h5 := ((continuous_id.matrix_elem i j).tendsto V).comp (h1.congr' h2)
    exact h5
  have him : ∀ i j, (V i j).im = 0 := fun i j ↦ by
    have h5 := (Complex.continuous_im.tendsto _).comp (h4 i j)
    simp only [Function.comp_def, Complex.ofReal_im] at h5
    exact tendsto_nhds_unique h5 tendsto_const_nhds
  refine ⟨V.map Complex.re, ?_, ?_⟩
  · ext i j
    rw [Matrix.map_apply, Matrix.map_apply]
    exact Complex.ext (by simp) (by simp [him i j])
  · refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have h5 := (Complex.continuous_re.tendsto _).comp (h4 i j)
    simp only [Function.comp_def, Complex.ofReal_re] at h5
    exact h5

/-! ### Complex normalising matrices -/

/-- The complex matrix `D_n⁻¹ = Q diag(…)⁻¹ Q⁻¹`. -/
@[expose] noncomputable def invScale (m : Fin R → ℕ) (Q : Matrix ι (Σ r, Fin (m r)) ℂ)
    (Q' : Matrix (Σ r, Fin (m r)) ι ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  Q * (logScale m n)⁻¹ * Q'

/-- The real matrix whose rows are the real and the imaginary parts of the rows of `Z`. -/
@[expose] noncomputable def reImRows (Z : Matrix κ ι ℂ) : Matrix (κ ⊕ κ) ι ℝ :=
  Matrix.fromRows (Z.map Complex.re) (Z.map Complex.im)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem map_re_mul_map (Z : Matrix κ ι ℂ) (P : Matrix ι ι ℝ) :
    (Z * P.map (algebraMap ℝ ℂ)).map Complex.re = Z.map Complex.re * P := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem map_im_mul_map (Z : Matrix κ ι ℂ) (P : Matrix ι ι ℝ) :
    (Z * P.map (algebraMap ℝ ℂ)).map Complex.im = Z.map Complex.im * P := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem reImRows_mul (Z : Matrix κ ι ℂ) (P : Matrix ι ι ℝ) :
    reImRows Z * P = reImRows (Z * P.map (algebraMap ℝ ℂ)) := by
  rw [reImRows, reImRows, Matrix.fromRows_mul, map_re_mul_map, map_im_mul_map]

/-- The covariance matrix of the real vector `(Re Z, Im Z)`, where `Z` is a centred complex random vector with
`𝔼[Z Z*] = C` and `𝔼[Z Zᵀ] = P`. -/
@[expose] noncomputable def reImCov (C P : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks ((1 / 2 : ℝ) • (C + P).map Complex.re) ((1 / 2 : ℝ) • (P - C).map Complex.im)
    ((1 / 2 : ℝ) • (C + P).map Complex.im) ((1 / 2 : ℝ) • (C - P).map Complex.re)

omit [DecidableEq ι] in
/-- `(Re Z; Im Z) K (Re Z; Im Z)ᵀ` in terms of `Z K Z*` and `Z K Zᵀ`. -/
theorem reImRows_mul_mul_transpose (Z : Matrix ι ι ℂ) (K : Matrix ι ι ℝ) :
    reImRows Z * K * (reImRows Z).transpose =
      reImCov (Z * K.map (algebraMap ℝ ℂ) * Z.conjTranspose)
        (Z * K.map (algebraMap ℝ ℂ) * Z.transpose) := by
  have h1 : ∀ i j, (Z * K.map (algebraMap ℝ ℂ) * Z.conjTranspose) i j =
      ∑ b, ∑ a, Z i a * (K a b : ℂ) * conj (Z j b) := fun i j ↦ by
    simp [Matrix.mul_apply, Finset.sum_mul]
  have h2 : ∀ i j, (Z * K.map (algebraMap ℝ ℂ) * Z.transpose) i j =
      ∑ b, ∑ a, Z i a * (K a b : ℂ) * Z j b := fun i j ↦ by
    simp [Matrix.mul_apply, Finset.sum_mul]
  rw [reImRows, reImCov, Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  congr 1 <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, h1, h2, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.re_sum, Complex.im_sum, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_ <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im] <;>
    ring

/-- Equation (4.42) of the manuscript for the real and the imaginary parts of `D_n⁻¹`. -/
theorem hasCriticalBound_reImRows (hJ : IsCriticalJordanForm A m lam Q Q') :
    HasCriticalBound A fun n ↦ reImRows (invScale m Q Q' n) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_critical_le hJ.re_eq hJ.mul_inv hJ.inv_mul hJ.eq_mul
  refine hasCriticalBound_of_entry_le hC0 fun n k hn hk hkn i j ↦ ?_
  rw [reImRows, Matrix.fromRows_mul]
  rcases i with i | i
  · rw [Matrix.fromRows_apply_inl, ← map_re_mul_map, Matrix.map_apply]
    exact (Complex.abs_re_le_norm _).trans (hC n k hn hk hkn i j)
  · rw [Matrix.fromRows_apply_inr, ← map_im_mul_map, Matrix.map_apply]
    exact (Complex.abs_im_le_norm _).trans (hC n k hn hk hkn i j)

/-- The limit of the covariances for the real and the imaginary parts of `D_n⁻¹`. -/
theorem tendsto_critical_covariance_reIm (hJ : IsCriticalJordanForm A m lam Q Q')
    (K : Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (reImRows (invScale m Q Q' n) * natPow k (-A)) * K *
      (reImRows (invScale m Q Q' n) * natPow k (-A)).transpose) atTop
      (𝓝 (reImCov
        (Q * criticalMatrix m lam lam (Q' * K.map (algebraMap ℝ ℂ) * Q'.conjTranspose) *
          Q.conjTranspose)
        (Q * criticalMatrix m lam (fun r ↦ conj (lam r))
          (Q' * K.map (algebraMap ℝ ℂ) * Q'.transpose) * Q.transpose))) := by
  have h1 := tendsto_critical_covariance hJ.re_eq hJ.mul_inv hJ.inv_mul hJ.eq_mul
    (K.map (algebraMap ℝ ℂ))
  have h2 := tendsto_critical_covariance_transpose hJ.re_eq hJ.mul_inv hJ.inv_mul hJ.eq_mul
    (K.map (algebraMap ℝ ℂ))
  have hcont : Continuous fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ reImCov p.1 p.2 := by
    have hfst : ∀ i j, Continuous fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.1 i j := fun i j ↦
      continuous_fst.matrix_elem i j
    have hsnd : ∀ i j, Continuous fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ p.2 i j := fun i j ↦
      continuous_snd.matrix_elem i j
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (Complex.continuous_re.comp ((hfst i j).add (hsnd i j))).const_mul (1 / 2)
    · exact (Complex.continuous_im.comp ((hsnd i j).sub (hfst i j))).const_mul (1 / 2)
    · exact (Complex.continuous_im.comp ((hfst i j).add (hsnd i j))).const_mul (1 / 2)
    · exact (Complex.continuous_re.comp ((hfst i j).sub (hsnd i j))).const_mul (1 / 2)
  refine ((hcont.tendsto _).comp (h1.prodMk_nhds h2)).congr fun n ↦ ?_
  have hadd : ∀ (s : Finset ℕ) (F G : ℕ → Matrix ι ι ℂ),
      reImCov (∑ k ∈ s, F k) (∑ k ∈ s, G k) = ∑ k ∈ s, reImCov (F k) (G k) := fun s F G ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => ext (i | i) (j | j) <;> simp [reImCov]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext (i | i) (j | j) <;> simp [reImCov] <;> ring
  simp only [Function.comp_apply]
  rw [hadd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [reImRows_mul, reImRows_mul_mul_transpose]
  rfl

end RWSD
