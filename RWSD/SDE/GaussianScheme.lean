module

public import RWSD.Nonlinear.Critical.Scheme
public import RWSD.SDE.EulerMoments
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi

/-! # The Euler scheme with Gaussian noise as a diffusion scheme

Let `ξ, W_1, W_2, …` be independent random vectors in `ℝ^d` such that `ξ` has the law `ν` and every
`W_k` has the law `N(0, Sig)`. For every `n` we consider the process `(G_{n,j})_{j ≥ n}` with
`G_{n,n} = ξ` and

`G_{n,j+1} = G_{n,j} + F(G_{n,j}) / (j+1) + W_{j+1} / √(j+1)`, where `F(x) = -x/2 + H(x)`.

The main result of this file, `exists_diffusionScheme_gaussian`, states that these processes form a
diffusion scheme if `ν` has a finite second moment. The recursion and the conditional moments of the
noise hold without error terms, because `W_{j+1}` is independent of `ξ, W_1, …, W_j`. It remains to
bound the second moments uniformly in `n ≤ j`. For `h = 1/(j+1)` we have

`𝔼‖G_{n,j+1}‖² = 𝔼‖G_{n,j} + h F(G_{n,j})‖² + h tr(Sig)`.

If `h ≤ 1/16`, then the Lyapunov estimate for the drift `F` shows that the right-hand side is at
most `(1 - h/4) 𝔼‖G_{n,j}‖² + h (C + tr(Sig))` with a constant `C`, and therefore every bound that
is at least `4 (C + tr(Sig))` is preserved. For `j < 15` the right-hand side is at most
`18 𝔼‖G_{n,j}‖² + 2 + tr(Sig)`, and there are only finitely many such steps.

The random vectors are the coordinates of the space of sequences `ω = (ω_0, ω_1, ω_2, …)` with a
product measure: `ξ(ω) = ω_0` and `W_k(ω) = ω_k`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RWSD

variable {d : ℕ}

namespace GaussianScheme

/-! ### The probability space -/

/-- The laws of the coordinates `ω_0 = ξ` and `ω_k = W_k`, `k ≥ 1`: the first one is `ν`, and all
others are `N(0, Sig)`. -/
noncomputable def coordLaw (ν : Measure (Vec d)) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Measure (Vec d)
  | 0 => ν
  | _ + 1 => multivariateGaussian 0 Sig

instance isProbabilityMeasure_coordLaw (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (Sig : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : IsProbabilityMeasure (coordLaw ν Sig k) := by
  cases k <;> (unfold coordLaw; infer_instance)

/-- The product measure on the space of sequences under which the coordinates are independent, `ω_0`
has the law `ν`, and `ω_k` has the law `N(0, Sig)` for `k ≥ 1`. -/
noncomputable def law (ν : Measure (Vec d)) (Sig : Matrix (Fin d) (Fin d) ℝ) :
    Measure (ℕ → Vec d) :=
  Measure.infinitePi (coordLaw ν Sig)

/-- The filtration `𝓕_j = σ(ω_0, …, ω_j)` on the space of sequences. -/
def filtration (d : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Vec d)) :=
  Filtration.natural (fun k ω ↦ ω k) fun k ↦ (measurable_pi_apply k).stronglyMeasurable

theorem measurable_coord {k j : ℕ} (h : k ≤ j) :
    Measurable[filtration d j] fun ω : ℕ → Vec d ↦ ω k :=
  (Filtration.stronglyAdapted_natural (u := fun k (ω : ℕ → Vec d) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).stronglyMeasurable) k).measurable.mono
      ((filtration d).mono h) le_rfl

section Law

variable (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (Sig : Matrix (Fin d) (Fin d) ℝ)

instance isProbabilityMeasure_law : IsProbabilityMeasure (law ν Sig) := by
  unfold law
  infer_instance

theorem map_coord_zero : (law ν Sig).map (fun ω ↦ ω 0) = ν :=
  Measure.infinitePi_map_eval (coordLaw ν Sig) 0

theorem measurePreserving_coord_succ (j : ℕ) :
    MeasurePreserving (fun ω : ℕ → Vec d ↦ ω (j + 1)) (law ν Sig) (multivariateGaussian 0 Sig) :=
  measurePreserving_eval_infinitePi (coordLaw ν Sig) (j + 1)

/-- The random vector `W_{j+1}` is independent of `𝓕_j`. -/
theorem indep_coord_succ (j : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Vec d ↦ ω (j + 1)) inferInstance)
      (filtration d j) (law ν Sig) :=
  iIndepFun.indep_comap_natural_of_lt (f := fun k (ω : ℕ → Vec d) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
    (iIndepFun_infinitePi (P := coordLaw ν Sig) (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    j.lt_succ_self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_comp_coord_succ {f : Vec d → E} (hf : StronglyMeasurable f) (j : ℕ) :
    ∫ ω, f (ω (j + 1)) ∂(law ν Sig) = ∫ w, f w ∂(multivariateGaussian 0 Sig) := by
  rw [← (measurePreserving_coord_succ ν Sig j).map_eq,
    integral_map (measurable_pi_apply (j + 1)).aemeasurable hf.aestronglyMeasurable]

/-- `𝔼[f(W_{j+1}) | 𝓕_j] = 𝔼[f(W)]`, where `W` has the law `N(0, Sig)`. -/
theorem condExp_comp_coord_succ [CompleteSpace E] {f : Vec d → E} (hf : StronglyMeasurable f)
    (j : ℕ) : (law ν Sig)[fun ω ↦ f (ω (j + 1)) | filtration d j]
      =ᵐ[law ν Sig] fun _ ↦ ∫ w, f w ∂(multivariateGaussian 0 Sig) := by
  rw [← integral_comp_coord_succ ν Sig hf j]
  exact condExp_indep_eq (measurable_pi_apply (j + 1)).comap_le ((filtration d).le j)
    (hf.comp_measurable (comap_measurable fun ω : ℕ → Vec d ↦ ω (j + 1)))
    (indep_coord_succ ν Sig j)

end Law

/-! ### The process -/

/-- The Euler scheme with Gaussian noise that starts at the time `n` from `ξ = ω_0`: we have
`G_{n,j} = ω_0` for `j ≤ n` and `G_{n,j+1} = G_{n,j} + F(G_{n,j}) / (j+1) + ω_{j+1} / √(j+1)` for
`j ≥ n`. -/
noncomputable def process (α : ℝ) (n : ℕ) : ℕ → (ℕ → Vec d) → Vec d
  | 0, ω => ω 0
  | j + 1, ω =>
    if j < n then ω 0 else
      process α n j ω + ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω) +
        (√((j : ℝ) + 1))⁻¹ • ω (j + 1)

theorem process_of_le (α : ℝ) {n j : ℕ} (h : j ≤ n) (ω : ℕ → Vec d) :
    process α n j ω = ω 0 := by
  cases j with
  | zero => rw [process]
  | succ j => rw [process, if_pos (Nat.lt_of_succ_le h)]

theorem process_succ (α : ℝ) {n j : ℕ} (h : n ≤ j) (ω : ℕ → Vec d) :
    process α n (j + 1) ω =
      process α n j ω + ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω) +
        (√((j : ℝ) + 1))⁻¹ • ω (j + 1) := by
  rw [process, if_neg h.not_gt]

/-- The process is adapted to the filtration `𝓕`. -/
theorem measurable_process_filtration (α : ℝ) (n j : ℕ) :
    Measurable[filtration d j] (process (d := d) α n j) := by
  induction j with
  | zero =>
    rw [funext fun ω ↦ process_of_le (d := d) α (Nat.zero_le n) ω]
    exact measurable_coord le_rfl
  | succ j ih =>
    rcases lt_or_ge j n with h | h
    · rw [funext fun ω ↦ process_of_le (d := d) α (Nat.succ_le_of_lt h) ω]
      exact measurable_coord (Nat.zero_le _)
    · have h1 : Measurable[filtration d (j + 1)] fun ω ↦ (process (d := d) α n j ω, ω (j + 1)) :=
        (ih.mono ((filtration d).mono j.le_succ) le_rfl).prodMk (measurable_coord le_rfl)
      have h2 : Measurable fun p : Vec d × Vec d ↦
          p.1 + ((j : ℝ) + 1)⁻¹ • limitDrift α p.1 + (√((j : ℝ) + 1))⁻¹ • p.2 := by fun_prop
      have h3 := h2.comp h1
      simp only [Function.comp_def] at h3
      rw [funext fun ω ↦ process_succ (d := d) α h ω]
      exact h3

theorem measurable_process (α : ℝ) (n j : ℕ) : Measurable (process (d := d) α n j) :=
  (measurable_process_filtration α n j).mono ((filtration d).le j) le_rfl

/-! ### Gaussian moments -/

/-- If `W` has the law `N(0, Sig)`, then `𝔼[W_a W_b] = Sig a b`. -/
theorem integral_mul_eq {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef) (a b : Fin d) :
    ∫ w : Vec d, w a * w b ∂(multivariateGaussian 0 Sig) = Sig a b := by
  have hL : MemLp (fun w : Vec d ↦ w) 2 (multivariateGaussian 0 Sig) := IsGaussian.memLp_two_id
  have hc : ∀ i, MemLp (fun w : Vec d ↦ w i) 2 (multivariateGaussian 0 Sig) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hL
  have h0 : ∫ w : Vec d, w a ∂(multivariateGaussian 0 Sig) = 0 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hL.integrable one_le_two)
    simpa using h1
  rw [← covariance_eval_multivariateGaussian (μ := 0) hSig a b, covariance_eq_sub (hc a) (hc b),
    h0, zero_mul, sub_zero]
  rfl

/-- The fourth moment of a Gaussian vector is finite. -/
theorem integrable_norm_rpow_four (Sig : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun w : Vec d ↦ ‖w‖ ^ (4 : ℝ)) (multivariateGaussian 0 Sig) := by
  have h := (IsGaussian.memLp_id (multivariateGaussian (0 : Vec d) Sig) 4
    (by norm_num)).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using h

/-- If `W` has the law `N(0, Sig)` and is independent of the random vector `A`, then
`𝔼‖A + c W‖² = 𝔼[‖A‖² + c² tr(Sig)]`. -/
theorem lintegral_norm_add_smul_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosSemidef)
    {A W : Ω → Vec d} (hA : Measurable A) (hW : Measurable W)
    (hWP : P.map W = multivariateGaussian 0 Sig) (hAW : IndepFun A W P) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (‖A ω + c • W ω‖ ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2 + c ^ 2 * Sig.trace) ∂P := by
  have h1 : Measurable fun p : Vec d × Vec d ↦ ENNReal.ofReal (‖p.1 + c • p.2‖ ^ 2) := by
    fun_prop
  calc ∫⁻ ω, ENNReal.ofReal (‖A ω + c • W ω‖ ^ 2) ∂P
      = ∫⁻ p, ENNReal.ofReal (‖p.1 + c • p.2‖ ^ 2) ∂(P.map fun ω ↦ (A ω, W ω)) :=
        (lintegral_map h1 (hA.prodMk hW)).symm
    _ = ∫⁻ a, ∫⁻ w, ENNReal.ofReal (‖a + c • w‖ ^ 2) ∂(multivariateGaussian 0 Sig) ∂(P.map A) := by
        rw [hAW.map_prod_eq_prod_map_map hA.aemeasurable hW.aemeasurable, hWP,
          lintegral_prod _ h1.aemeasurable]
    _ = ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ 2 + c ^ 2 * Sig.trace) ∂P := by
        simp_rw [lintegral_norm_add_smul_sq_multivariateGaussian hSig]
        exact lintegral_map (by fun_prop) hA

/-! ### Second moments of the process -/

/-- `‖x + h F(x)‖² ≤ 18 ‖x‖² + 2` for `0 ≤ h ≤ 1`. -/
theorem norm_add_smul_limitDrift_sq_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (x : Vec d) : ‖x + h • limitDrift α x‖ ^ 2 ≤ 18 * ‖x‖ ^ 2 + 2 := by
  have h2 : ‖x + h • limitDrift α x‖ ≤ 1 + 3 * ‖x‖ := by
    calc ‖x + h • limitDrift α x‖ ≤ ‖x‖ + ‖h • limitDrift α x‖ := norm_add_le _ _
      _ = ‖x‖ + h * ‖limitDrift α x‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
      _ ≤ ‖x‖ + 1 * (1 + 2 * ‖x‖) := by gcongr; exact norm_limitDrift_le hα hα1 x
      _ = 1 + 3 * ‖x‖ := by ring
  calc ‖x + h • limitDrift α x‖ ^ 2 ≤ (1 + 3 * ‖x‖) ^ 2 := by gcongr
    _ ≤ 18 * ‖x‖ ^ 2 + 2 := by linarith [sq_nonneg (1 - 3 * ‖x‖)]

variable {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- The second moment of `G_{n,n}` is `∫ ‖x‖² dν`. -/
theorem lintegral_norm_sq_process_self {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    (hν : Integrable (fun x ↦ ‖x‖ ^ 2) ν) (α : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖process α n n ω‖ ^ 2) ∂(law ν Sig) =
      ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun x ↦ by positivity)]
  simp only [process_of_le α (le_refl n)]
  nth_rw 2 [← map_coord_zero ν Sig]
  exact (lintegral_map (f := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop)
    (measurable_pi_apply 0)).symm

/-- `𝔼‖G_{n,j+1}‖² = 𝔼[‖G_{n,j} + h F(G_{n,j})‖² + h tr(Sig)]` with `h = 1/(j+1)`. -/
theorem lintegral_norm_sq_process_succ (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (hSig : Sig.PosSemidef) (α : ℝ) {n j : ℕ} (hnj : n ≤ j) :
    ∫⁻ ω, ENNReal.ofReal (‖process α n (j + 1) ω‖ ^ 2) ∂(law ν Sig) =
      ∫⁻ ω, ENNReal.ofReal (‖process α n j ω +
        ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω)‖ ^ 2 +
          ((j : ℝ) + 1)⁻¹ * Sig.trace) ∂(law ν Sig) := by
  have hF : Measurable fun x : Vec d ↦ x + ((j : ℝ) + 1)⁻¹ • limitDrift α x := by fun_prop
  have hind : IndepFun (fun ω ↦ process α n j ω + ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω))
      (fun ω : ℕ → Vec d ↦ ω (j + 1)) (law ν Sig) :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_coord_succ ν Sig j).symm
      (hF.comp (measurable_process_filtration α n j)).comap_le)
  have hc : ((√((j : ℝ) + 1))⁻¹) ^ 2 = ((j : ℝ) + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h1 := lintegral_norm_add_smul_sq hSig (hF.comp (measurable_process α n j))
    (measurable_pi_apply (j + 1)) (measurePreserving_coord_succ ν Sig j).map_eq hind
    (√((j : ℝ) + 1))⁻¹
  rw [hc] at h1
  refine Eq.trans (lintegral_congr fun ω ↦ ?_) h1
  rw [process_succ α hnj, Function.comp_apply]

/-- If one step of the scheme satisfies `‖x + h F(x)‖² + h tr(Sig) ≤ a ‖x‖² + b` with `h = 1/(j+1)`,
then `𝔼‖G_{n,j}‖² ≤ M` implies `𝔼‖G_{n,j+1}‖² ≤ a M + b`. -/
theorem lintegral_norm_sq_process_succ_le (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (hSig : Sig.PosSemidef) (α : ℝ) {n j : ℕ} (hnj : n ≤ j) {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hstep : ∀ x : Vec d, ‖x + ((j : ℝ) + 1)⁻¹ • limitDrift α x‖ ^ 2 +
      ((j : ℝ) + 1)⁻¹ * Sig.trace ≤ a * ‖x‖ ^ 2 + b)
    (hj : ∫⁻ ω, ENNReal.ofReal (‖process α n j ω‖ ^ 2) ∂(law ν Sig) ≤ ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal (‖process α n (j + 1) ω‖ ^ 2) ∂(law ν Sig) ≤
      ENNReal.ofReal (a * M + b) := by
  have hG := measurable_process (d := d) α n j
  rw [lintegral_norm_sq_process_succ ν hSig α hnj]
  calc ∫⁻ ω, ENNReal.ofReal (‖process α n j ω +
          ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω)‖ ^ 2 +
            ((j : ℝ) + 1)⁻¹ * Sig.trace) ∂(law ν Sig)
      ≤ ∫⁻ ω, (ENNReal.ofReal a * ENNReal.ofReal (‖process α n j ω‖ ^ 2) +
          ENNReal.ofReal b) ∂(law ν Sig) := by
        refine lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hstep _)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_mul ha]
    _ = ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (‖process α n j ω‖ ^ 2) ∂(law ν Sig) +
          ENNReal.ofReal b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal M + ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (a * M + b) := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha hM) hb]

/-- The second moments `𝔼‖G_{n,j}‖²` are bounded uniformly in `n ≤ j`. -/
theorem exists_lintegral_norm_sq_process_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hSig : Sig.PosSemidef) (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (hν : Integrable (fun x ↦ ‖x‖ ^ 2) ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n j, n ≤ j →
      ∫⁻ ω, ENNReal.ofReal (‖process α n j ω‖ ^ 2) ∂(law ν Sig) ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_add_smul_limitDrift_sq_le (d := d) hα hα1
  have hT : 0 ≤ Sig.trace := hSig.trace_nonneg
  have hm : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂ν := integral_nonneg fun x ↦ by positivity
  set K₀ : ℝ := (∫ x, ‖x‖ ^ 2 ∂ν) + 2 + 4 * C + 4 * Sig.trace with hK₀
  have hK : 0 ≤ K₀ := by positivity
  have hpow : ∀ i : ℕ, K₀ ≤ 19 ^ i * K₀ := fun i ↦
    le_mul_of_one_le_left hK (one_le_pow₀ (by norm_num))
  have key : ∀ n j, n ≤ j → ∫⁻ ω, ENNReal.ofReal (‖process α n j ω‖ ^ 2) ∂(law ν Sig) ≤
      ENNReal.ofReal (19 ^ min j 15 * K₀) := by
    intro n j hnj
    induction j, hnj using Nat.le_induction with
    | base =>
      rw [lintegral_norm_sq_process_self hν]
      exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (hpow _))
    | succ j hnj ih =>
      have hj0 : (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹ := by positivity
      have hj1 : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [j.cast_nonneg (α := ℝ)])
      rcases lt_or_ge j 15 with h | h
      · rw [min_eq_left h.le] at ih
        rw [min_eq_left (Nat.succ_le_of_lt h)]
        refine (lintegral_norm_sq_process_succ_le ν hSig α hnj (a := 18) (b := 2 + Sig.trace)
          (by norm_num) (by positivity) (by positivity) (fun x ↦ ?_) ih).trans
          (ENNReal.ofReal_le_ofReal ?_)
        · linarith [norm_add_smul_limitDrift_sq_le hα hα1.le hj0 hj1 x,
            mul_le_mul_of_nonneg_right hj1 hT]
        · rw [pow_succ]
          linarith [hpow j]
      · rw [min_eq_right h] at ih
        rw [min_eq_right (h.trans j.le_succ)]
        have h16 : ((j : ℝ) + 1)⁻¹ ≤ 1 / 16 := by
          rw [one_div]
          refine inv_anti₀ (by norm_num) ?_
          have : (15 : ℝ) ≤ j := by exact_mod_cast h
          linarith
        refine (lintegral_norm_sq_process_succ_le ν hSig α hnj (a := 1 - ((j : ℝ) + 1)⁻¹ / 4)
          (b := ((j : ℝ) + 1)⁻¹ * (C + Sig.trace)) (by linarith) (by positivity) (by positivity)
          (fun x ↦ ?_) ih).trans (ENNReal.ofReal_le_ofReal ?_)
        · linarith [hC _ hj0 h16 x]
        · have h2 : 4 * (C + Sig.trace) ≤ 19 ^ 15 * K₀ := le_trans (by linarith) (hpow 15)
          linarith [mul_le_mul_of_nonneg_left h2 hj0]
  refine ⟨19 ^ 15 * K₀, by positivity, fun n j hnj ↦ (key n j hnj).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  · norm_num
  · exact min_le_right _ _

end GaussianScheme

open GaussianScheme

/-- **The Euler scheme with Gaussian noise is a diffusion scheme.** For every probability measure
`ν` on `ℝ^d` with a finite second moment there is a diffusion scheme such that for every `n` the
process in the row `n` starts at the time `n` from the law `ν`. -/
theorem exists_diffusionScheme_gaussian {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] (hν : Integrable (fun x ↦ ‖x‖ ^ 2) ν) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : ℕ → Filtration ℕ mΩ)
      (G U : ℕ → ℕ → Ω → Vec d), IsProbabilityMeasure P ∧ DiffusionScheme P 𝓕 α Sig G U ∧
        ∀ n, P.map (G n n) = ν := by
  have hS : Sig.PosSemidef := hSig.posSemidef
  refine ⟨ℕ → Vec d, inferInstance, law ν Sig, fun _ ↦ filtration d, process α,
    fun _ k ω ↦ ω k, inferInstance, ?_, fun n ↦ ?_⟩
  · refine
      { measurable := fun n j _ ↦ measurable_process_filtration α n j
        measurable_noise := fun n j _ ↦ measurable_coord le_rfl
        measurable_drift := fun n _ j hj ↦ ?_
        recursion := ⟨0, le_rfl, fun n _ j hj ω ↦ ?_⟩
        condExp_noise := fun n _ j _ ↦ ?_
        condExp_noise_mul := ⟨0, le_rfl, fun n _ j _ a b ↦ ?_⟩
        noise_moment := ⟨4, by norm_num,
          ∫ w : Vec d, ‖w‖ ^ (4 : ℝ) ∂(multivariateGaussian 0 Sig),
          integral_nonneg fun w ↦ by positivity, fun n _ j _ ↦ ⟨?_, ?_⟩⟩
        moment := ?_ }
    · have h1 : (fun ω : ℕ → Vec d ↦ process α n (j + 1) ω - process α n j ω -
          (√((j : ℝ) + 1))⁻¹ • ω (j + 1)) =
            fun ω ↦ ((j : ℝ) + 1)⁻¹ • limitDrift α (process α n j ω) := by
        funext ω
        rw [process_succ α hj ω]
        abel
      rw [h1]
      exact Measurable.const_smul (M := ℝ) ((measurable_limitDrift α).comp
        (measurable_process_filtration α n j)) _
    · rw [process_succ α hj ω, zero_div, zero_mul]
      refine (norm_eq_zero.2 ?_).le
      abel
    · refine (condExp_comp_coord_succ ν Sig (f := fun w ↦ w) stronglyMeasurable_id j).trans ?_
      rw [integral_id_multivariateGaussian]
      rfl
    · filter_upwards [condExp_comp_coord_succ ν Sig (f := fun w ↦ w a * w b) (by fun_prop) j]
        with ω hω
      rw [hω, integral_mul_eq hS]
      simp
    · exact (measurePreserving_coord_succ ν Sig j).integrable_comp_of_integrable
        (integrable_norm_rpow_four Sig)
    · exact (integral_comp_coord_succ ν Sig (f := fun w ↦ ‖w‖ ^ (4 : ℝ)) (by fun_prop) j).le
    · obtain ⟨K, hK0, hK⟩ := exists_lintegral_norm_sq_process_le hα hα1 hS ν hν
      refine ⟨K, hK0, fun n _ j hj ↦ ?_⟩
      have hm : AEStronglyMeasurable (fun ω ↦ ‖process α n j ω‖ ^ 2) (law ν Sig) :=
        ((measurable_process α n j).norm.pow_const 2).aestronglyMeasurable
      have h0 : 0 ≤ᵐ[law ν Sig] fun ω ↦ ‖process α n j ω‖ ^ 2 :=
        ae_of_all _ fun ω ↦ by positivity
      refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm h0).1
        ((hK n j hj).trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
      exact ENNReal.toReal_le_of_le_ofReal hK0 (hK n j hj)
  · rw [funext fun ω ↦ process_of_le (d := d) α (le_refl n) ω]
    exact map_coord_zero ν Sig

end RWSD
