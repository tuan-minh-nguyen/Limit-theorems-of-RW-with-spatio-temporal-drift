module

public import RWSD.Model
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The martingale noise

Let `D n` be a version of the conditional drift `𝔼[X_{n+1} | ℱ_n]` that is `ℱ_n`-measurable. In both
parts of the manuscript the martingale differences are `U_{n+1} = X_{n+1} - D n`. We collect here
the properties of `U` that do not depend on the form of the drift. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace RWSD

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ} {μ : Measure Ω}
  {X : ℕ → Ω → Vec d}

/-! ### The walk and its filtration -/

@[simp]
theorem walk_zero (X : ℕ → Ω → Vec d) (ω : Ω) : walk X 0 ω = 0 := by
  simp [walk]

theorem walk_succ (X : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    walk X (n + 1) ω = walk X n ω + X (n + 1) ω := by
  simp [walk, Finset.sum_Icc_succ_top]

theorem measurable_history (hX : ∀ n, Measurable (X n)) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Measurable[history X hX n] (X k) := by
  have h : MeasurableSpace.comap (X k) inferInstance ≤ history X hX n :=
    le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.Icc 1 n) ↦ MeasurableSpace.comap (X k) inferInstance)
      k (Finset.mem_Icc.2 ⟨hk, hkn⟩) le_rfl
  exact measurable_iff_comap_le.2 h

theorem measurable_walk_history (hX : ∀ n, Measurable (X n)) {k n : ℕ} (hkn : k ≤ n) :
    Measurable[history X hX n] (walk X k) := by
  unfold walk
  refine Finset.measurable_fun_sum _ fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact measurable_history hX hi.1 (hi.2.trans hkn)

theorem measurable_walk (hX : ∀ n, Measurable (X n)) (n : ℕ) : Measurable (walk X n) :=
  (measurable_walk_history hX le_rfl).mono ((history X hX).le n) le_rfl

/-- The `σ`-algebra `ℱ_0` is trivial. -/
theorem history_zero (hX : ∀ n, Measurable (X n)) : history X hX 0 = ⊥ := by
  change (⨆ k ∈ Finset.Icc 1 0, MeasurableSpace.comap (X k) inferInstance) = ⊥
  simp

/-! ### Moments -/

/-- Assumption 1 in terms of the seminorms of Mathlib. -/
theorem MomentAssumption.exists_eLpNorm_le (h : MomentAssumption μ X) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ ∞ ∧ ∃ K : ℝ≥0, ∀ n ≥ 1, eLpNorm (X n) p μ ≤ K := by
  obtain ⟨p, hp, hsup⟩ := h.exists_moment
  have hp0 : 0 < p := by linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨ENNReal.ofReal p, ?_, ENNReal.ofReal_ne_top,
    ((⨆ n ≥ 1, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂μ) ^ (1 / p)).toNNReal, fun n hn ↦ ?_⟩
  · rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  · rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hsup.ne),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top, hpt]
    gcongr
    exact le_iSup₂_of_le (f := fun n (_ : n ≥ 1) ↦ ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂μ) n hn le_rfl

/-! ### The martingale differences -/

/-- The noise `U_{n+1} = X_{n+1} - D_n`, with `U_0 = 0`. -/
@[expose] def noise (X D : ℕ → Ω → Vec d) : ℕ → Ω → Vec d
  | 0 => 0
  | n + 1 => fun ω ↦ X (n + 1) ω - D n ω

@[simp]
theorem noise_succ (X D : ℕ → Ω → Vec d) (n : ℕ) (ω : Ω) :
    noise X D (n + 1) ω = X (n + 1) ω - D n ω := rfl

/-- `D` is the conditional drift of the walk: `D n` is `ℱ_n`-measurable and
`𝔼[X_{n+1} | ℱ_n] = D n` for every `n ≥ 0`. -/
structure IsDrift (μ : Measure Ω) (X : ℕ → Ω → Vec d) (hX : ∀ n, Measurable (X n))
    (D : ℕ → Ω → Vec d) : Prop where
  measurable : ∀ n, Measurable[history X hX n] (D n)
  condExp_eq : ∀ n, μ[X (n + 1) | history X hX n] =ᵐ[μ] D n

/-- It is enough to know the conditional drift for `n ≥ 1`, if `D 0 = 0` and `𝔼[X_1] = 0`. -/
theorem IsDrift.of_one_le [IsProbabilityMeasure μ] {hX : ∀ n, Measurable (X n)}
    {D : ℕ → Ω → Vec d} (h1 : ∫ ω, X 1 ω ∂μ = 0) (hD : ∀ n, Measurable[history X hX n] (D n))
    (hD0 : D 0 = 0) (h : ∀ n ≥ 1, μ[X (n + 1) | history X hX n] =ᵐ[μ] D n) :
    IsDrift μ X hX D where
  measurable := hD
  condExp_eq n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [history_zero, condExp_bot, hD0]
      simp only [zero_add, h1]
      rfl
    · exact h n hn

section Noise

variable {hX : ∀ n, Measurable (X n)} {D : ℕ → Ω → Vec d}

theorem IsDrift.measurable_noise (h : IsDrift μ X hX D) (n : ℕ) :
    Measurable[history X hX n] (noise X D n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    exact (measurable_history hX (Nat.succ_pos n) le_rfl).sub
      ((h.measurable n).mono ((history X hX).mono n.le_succ) le_rfl)

theorem IsDrift.eLpNorm_drift_le (h : IsDrift μ X hX D) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (D n) p μ ≤ eLpNorm (X (n + 1)) p μ := by
  rw [← eLpNorm_congr_ae (h.condExp_eq n)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

/-- The noise is bounded in `L^p` for the exponent `p > 2` of Assumption 1. -/
theorem IsDrift.exists_eLpNorm_noise_le (h : IsDrift μ X hX D) (hm : MomentAssumption μ X) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ ∞ ∧ ∃ K : ℝ≥0, ∀ n, eLpNorm (noise X D n) p μ ≤ K := by
  obtain ⟨p, hp, hp', K, hK⟩ := hm.exists_eLpNorm_le
  have hp1 : 1 ≤ p := (one_le_two.trans hp.le)
  refine ⟨p, hp, hp', 2 * K, fun n ↦ ?_⟩
  cases n with
  | zero => simp [noise]
  | succ n =>
    calc eLpNorm (noise X D (n + 1)) p μ
        ≤ eLpNorm (X (n + 1)) p μ + eLpNorm (D n) p μ :=
          eLpNorm_sub_le (hX _).aestronglyMeasurable
            ((h.measurable n).mono ((history X hX).le n) le_rfl).aestronglyMeasurable hp1
      _ ≤ K + K := add_le_add (hK _ n.succ_pos)
          ((h.eLpNorm_drift_le hp1 n).trans (hK _ n.succ_pos))
      _ = ((2 * K : ℝ≥0) : ℝ≥0∞) := by push_cast; ring

/-- In terms of integrals: `sup_n 𝔼[‖U_n‖^p] < ∞` for some real `p > 2`. -/
theorem IsDrift.exists_integral_noise_rpow_le [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) :
    ∃ p : ℝ, 2 < p ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ n, Integrable (fun ω ↦ ‖noise X D n ω‖ ^ p) μ ∧
      ∫ ω, ‖noise X D n ω‖ ^ p ∂μ ≤ K := by
  obtain ⟨p, hp, hp', K, hK⟩ := h.exists_eLpNorm_noise_le hm
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hpr : 2 < p.toReal := by
    rw [← ENNReal.toReal_ofNat 2]
    exact (ENNReal.toReal_lt_toReal (by simp) hp').2 hp
  refine ⟨p.toReal, hpr, (K : ℝ) ^ p.toReal, by positivity, fun n ↦ ?_⟩
  have hmem : MemLp (noise X D n) p μ :=
    ⟨((h.measurable_noise n).mono ((history X hX).le n) le_rfl).aestronglyMeasurable,
      (hK n).trans_lt ENNReal.coe_lt_top⟩
  refine ⟨hmem.integrable_norm_rpow hp0 hp', ?_⟩
  have h1 := hmem.eLpNorm_eq_integral_rpow_norm hp0 hp'
  have h2 := hK n
  rw [h1, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff K.coe_nonneg] at h2
  have h0 : 0 ≤ ∫ ω, ‖noise X D n ω‖ ^ p.toReal ∂μ := integral_nonneg fun _ ↦ by positivity
  calc ∫ ω, ‖noise X D n ω‖ ^ p.toReal ∂μ
      = ((∫ ω, ‖noise X D n ω‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹) ^ p.toReal := by
        rw [← Real.rpow_mul h0, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    _ ≤ (K : ℝ) ^ p.toReal := by gcongr

/-- The increments are square integrable. -/
theorem MomentAssumption.memLp_two [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) {n : ℕ} (hn : 1 ≤ n) : MemLp (X n) 2 μ := by
  obtain ⟨p, hp, -, K, hK⟩ := hm.exists_eLpNorm_le
  exact MemLp.mono_exponent ⟨(hX n).aestronglyMeasurable, (hK n hn).trans_lt ENNReal.coe_lt_top⟩
    hp.le

/-- The walk is square integrable. -/
theorem MomentAssumption.memLp_two_walk [IsProbabilityMeasure μ] (hm : MomentAssumption μ X)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) : MemLp (walk X n) 2 μ := by
  have h : walk X n = fun ω ↦ ∑ k ∈ Finset.Icc 1 n, X k ω := rfl
  rw [h]
  exact memLp_finsetSum _ fun k hk ↦ hm.memLp_two hX (Finset.mem_Icc.1 hk).1

theorem IsDrift.memLp_two_drift [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) (n : ℕ) : MemLp (D n) 2 μ :=
  ⟨((h.measurable n).mono ((history X hX).le n) le_rfl).aestronglyMeasurable,
    (h.eLpNorm_drift_le one_le_two n).trans_lt (hm.memLp_two hX n.succ_pos).eLpNorm_lt_top⟩

theorem IsDrift.memLp_two_noise [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) (n : ℕ) : MemLp (noise X D n) 2 μ := by
  cases n with
  | zero => exact MemLp.zero
  | succ n => exact (hm.memLp_two hX n.succ_pos).sub (h.memLp_two_drift hm n)

/-- `sup_n 𝔼[‖U_n‖²] < ∞`. -/
theorem IsDrift.exists_integral_noise_sq_le [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∫ ω, ‖noise X D n ω‖ ^ 2 ∂μ ≤ K := by
  obtain ⟨p, hp, K, hK0, hK⟩ := h.exists_integral_noise_rpow_le hm
  refine ⟨1 + K, by positivity, fun n ↦ ?_⟩
  calc ∫ ω, ‖noise X D n ω‖ ^ 2 ∂μ ≤ ∫ ω, (1 + ‖noise X D n ω‖ ^ p) ∂μ := by
        refine integral_mono ((h.memLp_two_noise hm n).integrable_norm_pow two_ne_zero)
          ((integrable_const 1).add (hK n).1) fun ω ↦ ?_
        rcases le_total ‖noise X D n ω‖ 1 with h1 | h1
        · have : ‖noise X D n ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
          have h2 : 0 ≤ ‖noise X D n ω‖ ^ p := by positivity
          simp only
          linarith
        · have : ‖noise X D n ω‖ ^ (2 : ℝ) ≤ ‖noise X D n ω‖ ^ p :=
            Real.rpow_le_rpow_of_exponent_le h1 hp.le
          rw [Real.rpow_two] at this
          simp only
          linarith
    _ = 1 + ∫ ω, ‖noise X D n ω‖ ^ p ∂μ := by
        rw [integral_add (integrable_const 1) (hK n).1]
        simp
    _ ≤ 1 + K := by linarith [(hK n).2]

/-- The noise is centred conditionally on the past. -/
theorem IsDrift.condExp_noise [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) (n : ℕ) :
    μ[noise X D (n + 1) | history X hX n] =ᵐ[μ] 0 := by
  have h1 : Integrable (X (n + 1)) μ := (hm.memLp_two hX n.succ_pos).integrable one_le_two
  have h2 : Integrable (D n) μ := (h.memLp_two_drift hm n).integrable one_le_two
  have h3 : μ[D n | history X hX n] = D n :=
    condExp_of_stronglyMeasurable ((history X hX).le n) (h.measurable n).stronglyMeasurable h2
  filter_upwards [condExp_sub h1 h2 (history X hX n), h.condExp_eq n] with ω h4 h5
  change (μ[X (n + 1) - D n | history X hX n]) ω = 0
  rw [h4, Pi.sub_apply, h3, h5, sub_self]

/-- The conditional second moments of the noise are
`𝔼[U_{n+1} U_{n+1}ᵀ | ℱ_n] = 𝔼[X_{n+1} X_{n+1}ᵀ | ℱ_n] - D_n D_nᵀ`. -/
theorem IsDrift.condExp_noise_mul [IsProbabilityMeasure μ] (h : IsDrift μ X hX D)
    (hm : MomentAssumption μ X) (n : ℕ) (i j : Fin d) :
    μ[fun ω ↦ noise X D (n + 1) ω i * noise X D (n + 1) ω j | history X hX n] =ᵐ[μ]
      fun ω ↦ (μ[fun ω ↦ X (n + 1) ω i * X (n + 1) ω j | history X hX n]) ω
        - D n ω i * D n ω j := by
  have hX2 : ∀ i, MemLp (fun ω ↦ X (n + 1) ω i) 2 μ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hm.memLp_two hX n.succ_pos)
  have hD2 : ∀ i, MemLp (fun ω ↦ D n ω i) 2 μ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (h.memLp_two_drift hm n)
  have hDm : ∀ i, StronglyMeasurable[history X hX n] (fun ω ↦ D n ω i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (h.measurable n)).stronglyMeasurable
  have hc : ∀ i, μ[fun ω ↦ X (n + 1) ω i | history X hX n] =ᵐ[μ] fun ω ↦ D n ω i := fun i ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := history X hX n)
      ((hm.memLp_two hX n.succ_pos).integrable one_le_two)
    filter_upwards [h1, h.condExp_eq n] with ω h2 h3
    change (μ[⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ X (n + 1) | history X hX n]) ω = _
    rw [← h2, Function.comp_apply, h3]
    rfl
  have e : (fun ω ↦ noise X D (n + 1) ω i * noise X D (n + 1) ω j) =
      ((fun ω ↦ X (n + 1) ω i * X (n + 1) ω j) - (fun ω ↦ D n ω i) * (fun ω ↦ X (n + 1) ω j))
        - ((fun ω ↦ X (n + 1) ω i) * (fun ω ↦ D n ω j) - fun ω ↦ D n ω i * D n ω j) := by
    funext ω
    simp only [noise_succ, PiLp.sub_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  have i1 : Integrable (fun ω ↦ X (n + 1) ω i * X (n + 1) ω j) μ := (hX2 i).integrable_mul (hX2 j)
  have i2 : Integrable ((fun ω ↦ D n ω i) * fun ω ↦ X (n + 1) ω j) μ :=
    (hD2 i).integrable_mul (hX2 j)
  have i3 : Integrable ((fun ω ↦ X (n + 1) ω i) * fun ω ↦ D n ω j) μ :=
    (hX2 i).integrable_mul (hD2 j)
  have i4 : Integrable (fun ω ↦ D n ω i * D n ω j) μ := (hD2 i).integrable_mul (hD2 j)
  have c4 : μ[fun ω ↦ D n ω i * D n ω j | history X hX n] = fun ω ↦ D n ω i * D n ω j :=
    condExp_of_stronglyMeasurable ((history X hX).le n) ((hDm i).mul (hDm j)) i4
  rw [e]
  filter_upwards [condExp_sub (i1.sub i2) (i3.sub i4) (history X hX n),
    condExp_sub i1 i2 (history X hX n), condExp_sub i3 i4 (history X hX n),
    condExp_mul_of_stronglyMeasurable_left (hDm i) i2 ((hX2 j).integrable one_le_two),
    condExp_mul_of_stronglyMeasurable_right (hDm j) i3 ((hX2 i).integrable one_le_two),
    hc i, hc j] with ω a1 a2 a3 a4 a5 a6 a7
  rw [a1, Pi.sub_apply, a2, a3, Pi.sub_apply, Pi.sub_apply, a4, a5, c4, Pi.mul_apply, Pi.mul_apply,
    a6, a7]
  ring

end Noise

/-- The second moment of the part above the level `R` is at most `R^(2-p)` times the `p`-th
moment. -/
theorem integral_indicator_sq_le {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} {p K : ℝ} (hp : 2 < p)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ) (hK : ∫ ω, ‖f ω‖ ^ p ∂μ ≤ K) {R : ℝ} (hR : 0 < R) :
    ∫ ω, {ω | R < ‖f ω‖}.indicator (fun ω ↦ ‖f ω‖ ^ 2) ω ∂μ ≤ R ^ (2 - p) * K := by
  have hle : ∀ ω, {ω | R < ‖f ω‖}.indicator (fun ω ↦ ‖f ω‖ ^ 2) ω ≤ R ^ (2 - p) * ‖f ω‖ ^ p := by
    intro ω
    by_cases hω : R < ‖f ω‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω | R < ‖f ω‖} from hω)]
      have h0 : 0 < ‖f ω‖ := hR.trans hω
      calc ‖f ω‖ ^ 2 = ‖f ω‖ ^ (2 - p) * ‖f ω‖ ^ p := by
            rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_two]
        _ ≤ R ^ (2 - p) * ‖f ω‖ ^ p := by
            gcongr ?_ * _
            exact Real.rpow_le_rpow_of_nonpos hR hω.le (by linarith)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | R < ‖f ω‖} from hω)]
      positivity
  calc ∫ ω, {ω | R < ‖f ω‖}.indicator (fun ω ↦ ‖f ω‖ ^ 2) ω ∂μ
      ≤ ∫ ω, R ^ (2 - p) * ‖f ω‖ ^ p ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ ?_) (hint.const_mul _)
          (Eventually.of_forall hle)
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    _ = R ^ (2 - p) * ∫ ω, ‖f ω‖ ^ p ∂μ := integral_const_mul _ _
    _ ≤ R ^ (2 - p) * K := by gcongr

end RWSD
