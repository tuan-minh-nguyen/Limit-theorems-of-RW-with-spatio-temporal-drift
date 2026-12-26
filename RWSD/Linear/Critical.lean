module

public import RWSD.Linear.JordanExp
public import RWSD.Linear.LogSum
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The covariance matrix in the critical case

Let `A = Q J Q⁻¹` be a real matrix, where `J` is a complex matrix in Jordan form whose eigenvalues
`λ_r` have the real part `1/2`, and let `D` be the diagonal matrix with the entries
`(log n)^(m_r - 1/2), …, (log n)^(1/2)` in the block `r` of size `m_r`. The matrix
`D_n⁻¹ k^(-A)` of Section 3 of the manuscript is `Q D⁻¹ e^{-(log k) J} Q⁻¹`. The entries of
`D⁻¹ e^{-(log k) J}` are explicit. They are bounded by `(k log n)^(-1/2)` for `k ≤ n`, and the
limits of the sums of their products follow from the asymptotics of the logarithmic sums
`∑_{k=1}^n k^(-1-iω) (log k)^q`. Only the last indices of two blocks with `λ_r = λ_s` contribute to
the limit. -/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace RWSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} {m : Fin R → ℕ} {lam : Fin R → ℂ}

/-! ### The entries -/

private theorem sub_le_coIndex {k : ℕ} (i j : Fin k) : (j : ℕ) - i ≤ coIndex i := by
  have := j.isLt
  rw [coIndex]
  omega

private theorem sub_eq_coIndex_iff {k : ℕ} {i j : Fin k} (h : i ≤ j) :
    (j : ℕ) - i = coIndex i ↔ j = blockLast i := by
  have h1 := j.isLt
  have h2 : (i : ℕ) ≤ j := h
  rw [coIndex, blockLast, Fin.ext_iff]
  dsimp only
  omega

/-- The matrix `D⁻¹ e^{-(log k) J}`, where `J` is the matrix in Jordan form and `D` is the diagonal
matrix with the entries `(log n)^(m_r - 1/2), …, (log n)^(1/2)` in the block `r`. -/
@[expose] noncomputable def criticalKernel (m : Fin R → ℕ) (lam : Fin R → ℂ) (n k : ℕ) :
    Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ :=
  (logScale m n)⁻¹ * NormedSpace.exp ((-(Real.log k : ℂ)) • jordanMatrix m lam)

/-- The inverse of the diagonal matrix `D` for `log n > 0`. -/
theorem inv_logScale {n : ℕ} (hn : 0 < Real.log n) :
    (logScale m n)⁻¹ = Matrix.diagonal fun q ↦
      (((Real.log n ^ ((coIndex q.2 : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [logScale, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext q
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn _).ne', Complex.ofReal_one]

/-- The entries of `D⁻¹ e^{-(log k) J}` outside the diagonal blocks vanish. -/
theorem criticalKernel_apply_ne {n k : ℕ} (hn : 0 < Real.log n) {r s : Fin R} (h : r ≠ s)
    (i : Fin (m r)) (j : Fin (m s)) : criticalKernel m lam n k ⟨r, i⟩ ⟨s, j⟩ = 0 := by
  rw [criticalKernel, inv_logScale hn, Matrix.diagonal_mul, exp_smul_jordanMatrix,
    Matrix.blockDiagonal'_apply_ne _ _ _ h, mul_zero]

/-- The entries of `D⁻¹ e^{-(log k) J}` in the diagonal block `r`: for `j ≥ i` they are
`(-1)^(j-i) k^(-λ_r) (log k)^(j-i) / ((j-i)! (log n)^(p + 1/2))`, where `p` is the number of rows of
the block below the row `i`. -/
theorem criticalKernel_apply {n k : ℕ} (hn : 0 < Real.log n) (r : Fin R) (i j : Fin (m r)) :
    criticalKernel m lam n k ⟨r, i⟩ ⟨r, j⟩ =
      (((Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ) *
        if i ≤ j then
          (-1) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ) * logPow (lam r) ((j : ℕ) - i) k
        else 0 := by
  rw [criticalKernel, inv_logScale hn, Matrix.diagonal_mul, exp_smul_jordanMatrix,
    Matrix.blockDiagonal'_apply_eq, exp_smul_jordanBlock_apply]
  congr 1
  split_ifs with h
  · rw [logPow, neg_pow]
    ring
  · rfl

/-! ### The bound for the entries -/

private theorem one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- The entries of `D⁻¹ e^{-(log k) J}` are bounded by `(k log n)^(-1/2)` for `1 ≤ k ≤ n` and
`n ≥ 3`. -/
theorem norm_criticalKernel_le (hlam : ∀ r, (lam r).re = 1 / 2) {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (a b : Σ r, Fin (m r)) :
    ‖criticalKernel m lam n k a b‖ ≤ 1 / Real.sqrt (k * Real.log n) := by
  have hL : 1 < Real.log n := one_lt_log hn
  have hL0 : 0 < Real.log n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hlkn : Real.log k ≤ Real.log n := Real.log_le_log hk0 (by exact_mod_cast hkn)
  obtain ⟨r, i⟩ := a
  obtain ⟨s, j⟩ := b
  by_cases hrs : r = s
  swap
  · rw [criticalKernel_apply_ne hL0 hrs, norm_zero]
    positivity
  subst hrs
  rw [criticalKernel_apply hL0]
  split_ifs with hij
  swap
  · rw [mul_zero, norm_zero]
    positivity
  set q : ℕ := (j : ℕ) - i with hq
  have hqp : q ≤ coIndex i := sub_le_coIndex i j
  have hf : (1 : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  have h1 : ‖(-1) ^ q / (q.factorial : ℂ) * logPow (lam r) q k‖ ≤
      Real.exp (-Real.log k * (1 / 2)) * Real.log n ^ q := by
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      norm_logPow _ _ hk1, hlam]
    calc 1 / (q.factorial : ℝ) * (Real.exp (-Real.log k * (1 / 2)) * Real.log k ^ q)
        ≤ 1 * (Real.exp (-Real.log k * (1 / 2)) * Real.log n ^ q) := by
          gcongr
          exact (div_le_one (by linarith)).2 hf
      _ = _ := one_mul _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : Real.exp (-Real.log k * (1 / 2)) = (Real.sqrt k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hk0.le, Real.rpow_def_of_pos hk0]
    congr 1
    ring
  have h3 : (Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ * Real.log n ^ q ≤
      (Real.sqrt (Real.log n))⁻¹ := by
    rw [Real.rpow_add hL0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_inv, mul_right_comm]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [inv_mul_le_one₀ (by positivity)]
    exact pow_le_pow_right₀ hL.le hqp
  calc (Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ *
        ‖(-1) ^ q / (q.factorial : ℂ) * logPow (lam r) q k‖
      ≤ (Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ *
        ((Real.sqrt k)⁻¹ * Real.log n ^ q) := by
        rw [← h2]
        gcongr
    _ = (Real.sqrt k)⁻¹ * ((Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ * Real.log n ^ q) := by
        ring
    _ ≤ (Real.sqrt k)⁻¹ * (Real.sqrt (Real.log n))⁻¹ := by gcongr
    _ = 1 / Real.sqrt (k * Real.log n) := by
        rw [Real.sqrt_mul hk0.le, one_div, mul_inv]

/-! ### The limit of the covariance sums -/

/-- `t^(-z) (log t)^q · t^(-w) (log t)^p = t^(-(z+w)) (log t)^(q+p)`. -/
theorem logPow_mul_logPow (z w : ℂ) (q p : ℕ) (t : ℝ) :
    logPow z q t * logPow w p t = logPow (z + w) (q + p) t := by
  rw [logPow, logPow, logPow, mul_add, Complex.exp_add, pow_add]
  ring

/-- For two numbers with real part `1/2`, we have `z + w = 1` if and only if `z = conj w`. -/
private theorem add_eq_one_iff_eq_conj {z w : ℂ} (hz : z.re = 1 / 2) (hw : w.re = 1 / 2) :
    z + w = 1 ↔ z = conj w := by
  rw [Complex.ext_iff, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, hz, hw, Complex.one_re, Complex.one_im]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨rfl, by linarith⟩
  · rintro ⟨-, h⟩
    exact ⟨by norm_num, by linarith⟩

/-- The product of two entries of the matrices `D⁻¹ e^{-(log k) J}` for two families of
eigenvalues. -/
theorem criticalKernel_mul_criticalKernel {mu : Fin R → ℂ} {n : ℕ} (hn : 0 < Real.log n) (k : ℕ)
    {r s : Fin R} {i i' : Fin (m r)} {j j' : Fin (m s)} (hi : i ≤ i') (hj : j ≤ j') :
    criticalKernel m lam n k ⟨r, i⟩ ⟨r, i'⟩ * criticalKernel m mu n k ⟨s, j⟩ ⟨s, j'⟩ =
      (-1) ^ ((i' : ℕ) - i) / (((i' : ℕ) - i).factorial : ℂ) *
        ((-1) ^ ((j' : ℕ) - j) / (((j' : ℕ) - j).factorial : ℂ)) *
        (((Real.log n : ℂ) ^ (coIndex i + coIndex j + 1))⁻¹ *
          logPow (lam r + mu s) (((i' : ℕ) - i) + ((j' : ℕ) - j)) k) := by
  have h1 : (((Real.log n ^ ((coIndex i : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ) *
      (((Real.log n ^ ((coIndex j : ℝ) + 1 / 2))⁻¹ : ℝ) : ℂ) =
      ((Real.log n : ℂ) ^ (coIndex i + coIndex j + 1))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.rpow_add hn]
    have h2 : (coIndex i : ℝ) + 1 / 2 + ((coIndex j : ℝ) + 1 / 2) =
        ((coIndex i + coIndex j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h2, Real.rpow_natCast]
    push_cast
    rfl
  rw [criticalKernel_apply hn, criticalKernel_apply hn, if_pos hi, if_pos hj, ← h1,
    ← logPow_mul_logPow]
  ring

open scoped Classical in
/-- The limits of the sums `∑_{k=1}^n X_k(a, c) Y_k(b, d)`, where `X_k` and `Y_k` are the matrices
`D⁻¹ e^{-(log k) J}` for two families `lam` and `mu` of eigenvalues with real part `1/2`. The limit
vanishes unless `c` and `d` are the last indices in the blocks of `a` and `b` and
`lam a.1 = conj (mu b.1)`. -/
theorem tendsto_sum_criticalKernel_mul {mu : Fin R → ℂ} (hlam : ∀ r, (lam r).re = 1 / 2)
    (hmu : ∀ r, (mu r).re = 1 / 2) (a c b d : Σ r, Fin (m r)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      criticalKernel m lam n k a c * criticalKernel m mu n k b d) atTop
      (𝓝 (if lam a.1 = conj (mu b.1) ∧ c = ⟨a.1, blockLast a.2⟩ ∧ d = ⟨b.1, blockLast b.2⟩ then
        (-1) ^ (coIndex a.2 + coIndex b.2) /
          ((coIndex a.2).factorial * (coIndex b.2).factorial *
            (coIndex a.2 + coIndex b.2 + 1) : ℂ)
        else 0)) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    linarith [one_lt_log hn]
  have hzero : ∀ {P : Prop} [Decidable P], ¬ P → (∀ n k : ℕ, 0 < Real.log n →
      criticalKernel m lam n k a c * criticalKernel m mu n k b d = 0) →
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        criticalKernel m lam n k a c * criticalKernel m mu n k b d) atTop
        (𝓝 (if P then (-1) ^ (coIndex a.2 + coIndex b.2) /
          ((coIndex a.2).factorial * (coIndex b.2).factorial *
            (coIndex a.2 + coIndex b.2 + 1) : ℂ) else 0)) := by
    intro P _ hP h
    rw [if_neg hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlog] with n hn
    exact (Finset.sum_eq_zero fun k _ ↦ h n k hn).symm
  obtain ⟨r, i⟩ := a
  obtain ⟨r', i'⟩ := c
  obtain ⟨s, j⟩ := b
  obtain ⟨s', j'⟩ := d
  by_cases hr : r = r'
  swap
  · refine hzero (fun h ↦ hr (congrArg Sigma.fst h.2.1).symm) fun n k hn ↦ ?_
    rw [criticalKernel_apply_ne hn hr, zero_mul]
  by_cases hs : s = s'
  swap
  · refine hzero (fun h ↦ hs (congrArg Sigma.fst h.2.2).symm) fun n k hn ↦ ?_
    rw [criticalKernel_apply_ne hn hs, mul_zero]
  subst hr hs
  have hlast : ∀ {k : ℕ} (i : Fin k), i ≤ blockLast i := by
    intro k i
    have := i.isLt
    rw [Fin.le_def, blockLast]
    dsimp only
    omega
  by_cases hi : i ≤ i'
  swap
  · refine hzero (fun h ↦ hi ?_) fun n k hn ↦ ?_
    · have h1 := h.2.1
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
      rw [h1]
      exact hlast i
    · rw [criticalKernel_apply hn, if_neg hi, mul_zero, zero_mul]
  by_cases hj : j ≤ j'
  swap
  · refine hzero (fun h ↦ hj ?_) fun n k hn ↦ ?_
    · have h1 := h.2.2
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
      rw [h1]
      exact hlast j
    · rw [criticalKernel_apply (lam := mu) hn, if_neg hj, mul_zero, mul_zero]
  have hz : (lam r + mu s).re = 1 := by
    rw [Complex.add_re, hlam, hmu]
    norm_num
  have h1 := (tendsto_logSum hz (add_le_add (sub_le_coIndex i i') (sub_le_coIndex j j'))).const_mul
    ((-1) ^ ((i' : ℕ) - i) / (((i' : ℕ) - i).factorial : ℂ) *
        ((-1) ^ ((j' : ℕ) - j) / (((j' : ℕ) - j).factorial : ℂ)))
  have h2 : (lam r + mu s = 1 ∧ ((i' : ℕ) - i) + ((j' : ℕ) - j) = coIndex i + coIndex j) ↔
      (lam r = conj (mu s) ∧ (⟨r, i'⟩ : Σ r, Fin (m r)) = ⟨r, blockLast i⟩ ∧
        (⟨s, j'⟩ : Σ r, Fin (m r)) = ⟨s, blockLast j⟩) := by
    rw [add_eq_one_iff_eq_conj (hlam r) (hmu s)]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [← sub_eq_coIndex_iff hi, ← sub_eq_coIndex_iff hj]
    have h3 := sub_le_coIndex i i'
    have h4 := sub_le_coIndex j j'
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by rw [h.1, h.2]⟩
  have h5 : (-1) ^ ((i' : ℕ) - i) / (((i' : ℕ) - i).factorial : ℂ) *
        ((-1) ^ ((j' : ℕ) - j) / (((j' : ℕ) - j).factorial : ℂ)) *
      (if lam r + mu s = 1 ∧ ((i' : ℕ) - i) + ((j' : ℕ) - j) = coIndex i + coIndex j then
        (((coIndex i + coIndex j : ℕ) : ℂ) + 1)⁻¹ else 0) =
      if (lam r = conj (mu s) ∧ (⟨r, i'⟩ : Σ r, Fin (m r)) = ⟨r, blockLast i⟩ ∧
        (⟨s, j'⟩ : Σ r, Fin (m r)) = ⟨s, blockLast j⟩) then
        (-1) ^ (coIndex i + coIndex j) /
          ((coIndex i).factorial * (coIndex j).factorial * (coIndex i + coIndex j + 1) : ℂ)
        else 0 := by
    by_cases h : lam r + mu s = 1 ∧ ((i' : ℕ) - i) + ((j' : ℕ) - j) = coIndex i + coIndex j
    · rw [if_pos h, if_pos (h2.1 h)]
      have h3 := sub_le_coIndex i i'
      have h4 := sub_le_coIndex j j'
      have h6 : (i' : ℕ) - i = coIndex i := by omega
      have h7 : (j' : ℕ) - j = coIndex j := by omega
      rw [h6, h7, pow_add]
      push_cast
      rw [div_mul_div_comm, ← div_eq_mul_inv, div_div]
    · rw [if_neg h, if_neg (fun h' ↦ h (h2.2 h')), mul_zero]
  rw [h5] at h1
  refine h1.congr' ?_
  filter_upwards [hlog] with n hn
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (criticalKernel_mul_criticalKernel hn k hi hj).symm

/-- A family of matrices converges if all its entries converge. -/
private theorem tendsto_matrix_of_entries {α κ : Type*} [Fintype κ] [DecidableEq κ] {l : Filter α}
    {F : α → Matrix κ κ ℂ} {M : Matrix κ κ ℂ}
    (h : ∀ a b, Tendsto (fun x ↦ F x a b) l (𝓝 (M a b))) : Tendsto F l (𝓝 M) :=
  tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ h a b

/-- Let `X_k` and `Y_k` be the matrices `D⁻¹ e^{-(log k) J}` for two families `lam` and `mu` of
eigenvalues with real part `1/2`. Then `∑_{k=1}^n X_k K Y_kᵀ` converges to the matrix
`criticalMatrix m lam (conj mu) K`. -/
theorem tendsto_sum_criticalKernel {mu : Fin R → ℂ} (hlam : ∀ r, (lam r).re = 1 / 2)
    (hmu : ∀ r, (mu r).re = 1 / 2) (K : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      criticalKernel m lam n k * K * (criticalKernel m mu n k).transpose) atTop
      (𝓝 (criticalMatrix m lam (fun r ↦ conj (mu r)) K)) := by
  classical
  refine tendsto_matrix_of_entries fun a b ↦ ?_
  have h1 := tendsto_finsetSum (Finset.univ : Finset (Σ r, Fin (m r))) fun d _ ↦
    tendsto_finsetSum (Finset.univ : Finset (Σ r, Fin (m r))) fun c _ ↦
      (tendsto_sum_criticalKernel_mul hlam hmu a c b d).const_mul (K c d)
  have h2 : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n,
      criticalKernel m lam n k * K * (criticalKernel m mu n k).transpose) a b =
      ∑ d, ∑ c, K c d * ∑ k ∈ Finset.Icc 1 n,
        criticalKernel m lam n k a c * criticalKernel m mu n k b d := by
    intro n
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h3 : criticalMatrix m lam (fun r ↦ conj (mu r)) K a b =
      ∑ d, ∑ c, K c d *
        (if lam a.1 = conj (mu b.1) ∧ c = ⟨a.1, blockLast a.2⟩ ∧ d = ⟨b.1, blockLast b.2⟩ then
          (-1) ^ (coIndex a.2 + coIndex b.2) /
            ((coIndex a.2).factorial * (coIndex b.2).factorial *
              (coIndex a.2 + coIndex b.2 + 1) : ℂ)
          else 0) := by
    rw [Finset.sum_eq_single (⟨b.1, blockLast b.2⟩ : Σ r, Fin (m r)),
      Finset.sum_eq_single (⟨a.1, blockLast a.2⟩ : Σ r, Fin (m r))]
    · simp only [criticalMatrix, and_true]
      split_ifs
      · rw [mul_comm]
      · rw [mul_zero]
    · intro c _ hc
      rw [if_neg (fun h ↦ hc h.2.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro d _ hd
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [if_neg (fun h ↦ hd h.2.2), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h3]
  exact h1.congr fun n ↦ (h2 n).symm

/-- The conjugate transpose of `D⁻¹ e^{-(log k) J}` is the transpose of the matrix with the
conjugate eigenvalues. -/
theorem conjTranspose_criticalKernel {n : ℕ} (hn : 0 < Real.log n) (k : ℕ) :
    (criticalKernel m lam n k).conjTranspose =
      (criticalKernel m (fun r ↦ conj (lam r)) n k).transpose := by
  have h1 : ∀ (z : ℂ) (q : ℕ) (t : ℝ), conj (logPow z q t) = logPow (conj z) q t := by
    intro z q t
    rw [logPow, logPow, map_mul, map_pow, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_ofReal]
  ext ⟨s, j⟩ ⟨r, i⟩
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  by_cases h : r = s
  · subst h
    rw [criticalKernel_apply hn, criticalKernel_apply hn, ← starRingEnd_apply, map_mul,
      Complex.conj_ofReal]
    congr 1
    split_ifs
    · rw [map_mul, h1, map_div₀, map_pow, map_neg, map_one, Complex.conj_natCast]
    · exact map_zero _
  · rw [criticalKernel_apply_ne hn h, criticalKernel_apply_ne hn h, star_zero]

/-! ### The change of basis -/

/-- With `D_n = Q D Q⁻¹`, we have `D_n⁻¹ k^(-A) = Q D⁻¹ e^{-(log k) J} Q⁻¹`. -/
theorem mul_inv_logScale_mul_natPow_eq {A : Matrix ι ι ℝ}
    {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ} (hQ : Q * Q' = 1)
    (hQ' : Q' * Q = 1) (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q') (n k : ℕ) :
    Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ) =
      Q * criticalKernel m lam n k * Q' := by
  rw [map_natPow_neg_eq hQ hQ' hJ, criticalKernel]
  calc _ = Q * (logScale m n)⁻¹ * (Q' * Q) *
        NormedSpace.exp ((-(Real.log k : ℂ)) • jordanMatrix m lam) * Q' := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hQ', Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- Suppose that all eigenvalues of `A` have the real part `1/2`, and that `A = Q J Q⁻¹`, where `J`
is in Jordan form. Then the entries of `D_n⁻¹ k^(-A)` are bounded by `C (k log n)^(-1/2)` for all
`1 ≤ k ≤ n` and `n ≥ 3`. -/
theorem exists_norm_critical_le {A : Matrix ι ι ℝ} (hlam : ∀ r, (lam r).re = 1 / 2)
    {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ} (hQ : Q * Q' = 1)
    (hQ' : Q' * Q = 1) (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n → ∀ i j,
      ‖(Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)) i j‖ ≤
        C / Real.sqrt (k * Real.log n) := by
  have h0 : ∀ i j, 0 ≤ ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖ := fun i j ↦ by positivity
  refine ⟨∑ i, ∑ j, ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖, by positivity, fun n k hn hk hkn i j ↦ ?_⟩
  have h1 : ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖ ≤ ∑ i, ∑ j, ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖ :=
    (Finset.single_le_sum (f := fun j ↦ ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖) (fun j _ ↦ h0 i j)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ h0 i j) (Finset.mem_univ i))
  rw [mul_inv_logScale_mul_natPow_eq hQ hQ' hJ, Matrix.mul_apply]
  calc ‖∑ b, (Q * criticalKernel m lam n k) i b * Q' b j‖
      ≤ ∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖ * (1 / Real.sqrt (k * Real.log n)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [norm_mul, norm_mul, mul_right_comm]
        gcongr
        exact norm_criticalKernel_le hlam hn hk hkn a b
    _ = (∑ b, ∑ a, ‖Q i a‖ * ‖Q' b j‖) / Real.sqrt (k * Real.log n) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ ↦ mul_one_div _ _
    _ ≤ _ := by gcongr

/-- The covariance matrix in the critical case, Theorem 1.3 of the manuscript: suppose that all
eigenvalues of `A` have the real part `1/2`, and that `A = Q J Q⁻¹`, where `J` is in Jordan form.
Then `∑_{k=1}^n D_n⁻¹ k^(-A) K (D_n⁻¹ k^(-A))*` converges to `Q 𝒱 Q*`, where `𝒱` is formed with the
matrix `Q⁻¹ K (Q⁻¹)*`. -/
theorem tendsto_critical_covariance {A : Matrix ι ι ℝ} (hlam : ∀ r, (lam r).re = 1 / 2)
    {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ} (hQ : Q * Q' = 1)
    (hQ' : Q' * Q = 1) (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q')
    (K : Matrix ι ι ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)) * K *
        (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)).conjTranspose) atTop
      (𝓝 (Q * criticalMatrix m lam lam (Q' * K * Q'.conjTranspose) * Q.conjTranspose)) := by
  have hmu : ∀ r, (conj (lam r)).re = 1 / 2 := fun r ↦ by rw [Complex.conj_re, hlam]
  have h1 := tendsto_sum_criticalKernel hlam hmu (Q' * K * Q'.conjTranspose)
  simp only [Complex.conj_conj] at h1
  have h2 : Continuous fun M : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ ↦
      Q * M * Q.conjTranspose :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ((h2.tendsto _).comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : 0 < Real.log n := by linarith [one_lt_log hn]
  rw [Function.comp_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_inv_logScale_mul_natPow_eq hQ hQ' hJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_criticalKernel hn0]
  simp only [Matrix.mul_assoc]

/-- The version of the limit of the critical covariance sums with the transpose in place of the
conjugate transpose: `∑_{k=1}^n D_n⁻¹ k^(-A) K (D_n⁻¹ k^(-A))ᵀ` converges to `Q 𝒱' Qᵀ`, where the
blocks `(r, s)` of `𝒱'` with `λ_r ≠ conj λ_s` vanish. -/
theorem tendsto_critical_covariance_transpose {A : Matrix ι ι ℝ} (hlam : ∀ r, (lam r).re = 1 / 2)
    {Q : Matrix ι (Σ r, Fin (m r)) ℂ} {Q' : Matrix (Σ r, Fin (m r)) ι ℂ} (hQ : Q * Q' = 1)
    (hQ' : Q' * Q = 1) (hJ : A.map (algebraMap ℝ ℂ) = Q * jordanMatrix m lam * Q')
    (K : Matrix ι ι ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)) * K *
        (Q * (logScale m n)⁻¹ * Q' * (natPow k (-A)).map (algebraMap ℝ ℂ)).transpose) atTop
      (𝓝 (Q * criticalMatrix m lam (fun r ↦ conj (lam r)) (Q' * K * Q'.transpose) *
        Q.transpose)) := by
  have h1 := tendsto_sum_criticalKernel hlam hlam (Q' * K * Q'.transpose)
  have h2 : Continuous fun M : Matrix (Σ r, Fin (m r)) (Σ r, Fin (m r)) ℂ ↦
      Q * M * Q.transpose :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine ((h2.tendsto _).comp h1).congr fun n ↦ ?_
  rw [Function.comp_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_inv_logScale_mul_natPow_eq hQ hQ' hJ, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

end RWSD
