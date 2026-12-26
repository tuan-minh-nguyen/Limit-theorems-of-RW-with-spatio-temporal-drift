module

public import RWSD.Nonlinear.Critical.DiffusionApproximation
public import RWSD.Nonlinear.CriticalWalk
public import RWSD.Probability.Subsequence
public import RWSD.SDE.Ergodicity
public import RWSD.SDE.GaussianScheme
public import RWSD.SDE.InitialLaw
public import RWSD.SDE.StationaryDensity
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Theorem 1.1(b): on the critical line

Let `β = (α+1)/2` with `0 < α < 1`. The rescaled walk `G_n = S_n / √n` converges in distribution to the
unique stationary distribution `π` of `dX_t = (-X_t/2 + H(X_t)) dt + Sig^(1/2) dB_t`.

The proof follows Section 3.2 of the manuscript. If `G_{n_k}` converges in distribution to `ν`, then for
every `T > 0` we go back in the logarithmic time by `T`: there is a probability measure `ν_T` with
`ν = ν_T P_T`, where `(P_t)` is the transition semigroup of the limiting equation. Since the second moments
of the measures `ν_T` are bounded, the exponential ergodicity of `(P_t)` gives `ν = π`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace RWSD

variable {d : ℕ}

/-! ### Going back in the logarithmic time -/

theorem exists_clock_sub_le (T : ℝ≥0) (n : ℕ) : ∃ m, clock n - clock m ≤ T :=
  ⟨n, by simp⟩

/-- The index `ℓ = min {m : t_n - t_m ≤ T}`. -/
noncomputable def startIndex (T : ℝ≥0) (n : ℕ) : ℕ :=
  open scoped Classical in Nat.find (exists_clock_sub_le T n)

theorem startIndex_le (T : ℝ≥0) (n : ℕ) : startIndex T n ≤ n := by
  classical
  exact Nat.find_min' _ (by simp)

theorem clock_sub_startIndex_le (T : ℝ≥0) (n : ℕ) : clock n - clock (startIndex T n) ≤ T := by
  classical
  exact Nat.find_spec (exists_clock_sub_le T n)

theorem lt_clock_sub_of_lt_startIndex {T : ℝ≥0} {n m : ℕ} (h : m < startIndex T n) :
    (T : ℝ) < clock n - clock m := by
  classical
  exact not_le.1 (Nat.find_min (exists_clock_sub_le T n) h)

theorem tendsto_startIndex (T : ℝ≥0) : Tendsto (startIndex T) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [tendsto_clock.eventually_gt_atTop (T + clock M)] with n hn
  by_contra hcon
  have h1 := clock_mono (not_le.1 hcon).le
  linarith [clock_sub_startIndex_le T n]

/-- `t_n - t_ℓ → T` for `ℓ = min {m : t_n - t_m ≤ T}`. -/
theorem tendsto_clock_sub_startIndex (T : ℝ≥0) :
    Tendsto (fun n ↦ clock n - clock (startIndex T n)) atTop (𝓝 T) := by
  have h1 : Tendsto (fun n ↦ (T : ℝ) - 1 / (startIndex T n : ℝ)) atTop (𝓝 T) := by
    have h2 : Tendsto (fun n ↦ 1 / (startIndex T n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_startIndex T)
    simpa using h2.const_sub (T : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ clock_sub_startIndex_le T n)
  filter_upwards [(tendsto_startIndex T).eventually_ge_atTop 1] with n hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  have h2 : (T : ℝ) < clock n - clock m := lt_clock_sub_of_lt_startIndex (by omega)
  have h3 : clock (startIndex T n) = clock m + 1 / (startIndex T n : ℝ) := by
    rw [hm, clock_succ, one_div]
    push_cast
    rfl
  linarith

/-! ### The limiting equation -/

/-- For every initial law the limiting equation has a weak solution. -/
theorem hasWeakSolution_limitDrift [NeZero d] {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] : HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν := by
  refine HasWeakSolution.of_integrable_sq (fun ν hν hν2 ↦ ?_) ν
  obtain ⟨Ω, mΩ, P, 𝓕, G, U, hP, hG, hν'⟩ := exists_diffusionScheme_gaussian hα hα1 hSig ν hν2
  have hGm : ∀ n, Measurable (G n n) := fun n ↦
    (hG.measurable n n le_rfl).mono ((𝓕 n).le n) le_rfl
  have h1 : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (G (id k) (id k) ω) ∂P) atTop
      (𝓝 (∫ x, f x ∂ν)) := fun f ↦ by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [← hν' k, integral_map (hGm k).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  obtain ⟨-, -, Ω', mΩ', P', ℱ', Y, B, hP', hY, h0, -⟩ :=
    hG.exists_weakSolution hα hα1 hSig tendsto_id h1
  exact ⟨Ω', mΩ', P', ℱ', Y, B, hP', hY, h0⟩

/-! ### Subsequential limits -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Vec d} {hX : ∀ n, Measurable (X n)} {α β : ℝ} {Sig : Matrix (Fin d) (Fin d) ℝ}

/-- The second moments of the laws of `G_n = S_n / √n` are bounded. -/
theorem exists_lintegral_map_rescaled_le (hα : 0 < α) (hα1 : α < 1) (hβ : β = (α + 1) / 2)
    (hm : MomentAssumption μ X) (h : IsDrift μ X hX (nonlinearDrift α β X)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ.map (rescaled (1 / 2) X n)) ≤
      ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_norm_sq_rescaled_le hα hα1 hβ hm h
  refine ⟨K, hK0, fun n ↦ ?_⟩
  rw [lintegral_map (measurable_norm.pow_const 2).ennreal_ofReal (measurable_rescaled hX _ n),
    ← ofReal_integral_eq_lintegral_ofReal
      ((hm.memLp_two_rescaled hX _ n).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (hK n)

/-- Equation (3.22) of the manuscript. If `G_{n_k}` converges in distribution to `ν`, then for every
`T ≥ 0` there is a probability measure `ν_T` with `ν = ν_T P_T`, and the second moment of `ν_T` is at
most `sup_n 𝔼[‖G_n‖²]`. -/
theorem NonlinearAssumption.exists_eq_integral_semigroup [NeZero d] (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) {Q : ℝ≥0 → Kernel (Vec d) (Vec d)}
    (hQ : IsLimitSemigroup α Sig Q) {K : ℝ}
    (hK : ∀ n, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ.map (rescaled (1 / 2) X n)) ≤ ENNReal.ofReal K)
    {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) {ν : Measure (Vec d)}
    (hν : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (rescaled (1 / 2) X (θ k) ω) ∂μ) atTop
      (𝓝 (∫ x, f x ∂ν))) (T : ℝ≥0) :
    ∃ νT : Measure (Vec d), IsProbabilityMeasure νT ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂νT ≤ ENNReal.ofReal K ∧
      ∀ f : Vec d →ᵇ ℝ, ∫ x, f x ∂ν = ∫ x, ∫ y, f y ∂(Q T x) ∂νT := by
  have hGm := measurable_rescaled (X := X) hX (1 / 2)
  -- a subsequence along which the laws at the earlier times converge
  obtain ⟨θ', νT, hθ', hνT, hlim, hνTK⟩ := exists_subseq_tendsto_of_lintegral_sq_le
    (ρ := fun k ↦ μ.map (rescaled (1 / 2) X (startIndex T (θ k))))
    (fun k ↦ Measure.isProbabilityMeasure_map (hGm _).aemeasurable) fun k ↦ hK _
  have hφ : Tendsto (fun k ↦ startIndex T (θ (θ' k))) atTop atTop :=
    (tendsto_startIndex T).comp (hθ.comp hθ'.tendsto_atTop)
  have hlim' : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦
      ∫ ω, f (rescaled (1 / 2) X (startIndex T (θ (θ' k))) ω) ∂μ) atTop (𝓝 (∫ x, f x ∂νT)) :=
    fun f ↦ (hlim f).congr fun k ↦
      integral_map (hGm _).aemeasurable f.continuous.measurable.aestronglyMeasurable
  obtain ⟨ψ, hψ, Ω', mΩ', P', ℱ', Y, B, hP', hY, h0, hconv⟩ :=
    (h.diffusionScheme hα hα1 hβ hm).exists_weakSolution hα hα1 h.posDef hφ hlim'
  refine ⟨νT, hνT, hνTK, fun f ↦ ?_⟩
  have hsub : Tendsto (fun k ↦ θ (θ' (ψ k))) atTop atTop :=
    hθ.comp (hθ'.tendsto_atTop.comp hψ.tendsto_atTop)
  -- the limit at the time `T`
  have h1 := hconv T (fun k ↦ θ (θ' (ψ k))) (fun k ↦ startIndex_le T _)
    ((tendsto_clock_sub_startIndex T).comp hsub) f
  have h2 : Tendsto (fun k ↦ ∫ ω, f (rescaled (1 / 2) X (θ (θ' (ψ k))) ω) ∂μ) atTop
      (𝓝 (∫ x, f x ∂ν)) := (hν f).comp (hθ'.tendsto_atTop.comp hψ.tendsto_atTop)
  rw [tendsto_nhds_unique h2 h1]
  -- the Markov property
  have h3 := hQ.integral_mul_eq hα hα1 h.posDef hY 0 T (f := f) f.continuous.measurable
    (K := ‖f‖) (fun y ↦ f.norm_coe_le_norm y) (g := fun _ ↦ 1) measurable_const (C := 1)
    (fun _ ↦ by simp)
  simp only [one_mul, zero_add] at h3
  have := hQ.isMarkovKernel T
  have hmeas : StronglyMeasurable fun x ↦ ∫ y, f y ∂(Q T x) :=
    StronglyMeasurable.integral_kernel (κ := Q T) f.continuous.stronglyMeasurable
  rw [h3, ← h0, integral_map ((hY.measurable 0).mono (ℱ'.le 0) le_rfl).aemeasurable
    hmeas.aestronglyMeasurable]

/-- **Theorem 1.1(b).** Let `0 < α < 1` and `β = (α+1)/2`. The equation
`dX_t = (-X_t/2 + H(X_t)) dt + Sig^(1/2) dB_t` has a unique stationary distribution `π`, and `S_n / √n`
converges in distribution to `π`. -/
theorem exists_tendstoInDistribution_on_critical [NeZero d] (hα : 0 < α) (hα1 : α < 1)
    (hβ : β = (α + 1) / 2) (hm : MomentAssumption μ X)
    (h : NonlinearAssumption μ (history X hX) X α β Sig) :
    ∃ (π : Measure (Vec d)) (_ : IsProbabilityMeasure π),
      IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π ∧
      (∀ π' : Measure (Vec d), IsProbabilityMeasure π' →
        IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π' → π' = π) ∧
      Integrable (fun x ↦ ‖x‖ ^ 2) π ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) atTop id (fun _ ↦ μ)
        π := by
  have hex : ∀ ν : Measure (Vec d), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν := fun ν _ ↦
    hasWeakSolution_limitDrift hα hα1 h.posDef ν
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 h.posDef hex
  obtain ⟨π, hπ, hinv, huniq, hπ2, C, lam, hC, hlam, herg⟩ :=
    hQ.exists_invariant hα hα1 h.posDef hex
  have hGm := measurable_rescaled (X := X) hX (1 / 2)
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_map_rescaled_le hα hα1 hβ hm (h.isDrift hm)
  -- every subsequential limit is `π`
  have hlim : ∀ θ : ℕ → ℕ, Tendsto θ atTop atTop → ∀ ν : Measure (Vec d),
      (∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (rescaled (1 / 2) X (θ k) ω) ∂μ) atTop
        (𝓝 (∫ x, f x ∂ν))) → ∀ f : Vec d →ᵇ ℝ, ∫ x, f x ∂ν = ∫ x, f x ∂π := by
    intro θ hθ ν hν f
    have hbound : ∀ T : ℝ≥0, |∫ x, f x ∂ν - ∫ x, f x ∂π| ≤
        C * Real.exp (-(lam * T)) * (1 + K) * ‖f‖ := fun T ↦ by
      obtain ⟨νT, hνT, hνTK, heq⟩ := h.exists_eq_integral_semigroup hα hα1 hβ hm hQ hK hθ hν T
      have := hQ.isMarkovKernel T
      have hsqm : AEStronglyMeasurable (fun x : Vec d ↦ ‖x‖ ^ 2) νT :=
        (measurable_norm.pow_const 2).aestronglyMeasurable
      have hsq : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2) νT :=
        ⟨hsqm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
          (hνTK.trans_lt ENNReal.ofReal_lt_top)⟩
      have hsqK : ∫ x, ‖x‖ ^ 2 ∂νT ≤ K := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) hsqm]
        exact ENNReal.toReal_le_of_le_ofReal hK0 hνTK
      have hfm : AEStronglyMeasurable (fun x ↦ ∫ y, f y ∂(Q T x)) νT :=
        (StronglyMeasurable.integral_kernel (κ := Q T)
          f.continuous.stronglyMeasurable).aestronglyMeasurable
      have hfi : Integrable (fun x ↦ ∫ y, f y ∂(Q T x)) νT :=
        Integrable.of_bound hfm ‖f‖ (ae_of_all _ fun x ↦ f.norm_integral_le_norm _)
      calc |∫ x, f x ∂ν - ∫ x, f x ∂π|
          = |∫ x, (∫ y, f y ∂(Q T x) - ∫ y, f y ∂π) ∂νT| := by
            rw [heq f, integral_sub hfi (integrable_const _), integral_const, probReal_univ,
              one_smul]
        _ ≤ ∫ x, |∫ y, f y ∂(Q T x) - ∫ y, f y ∂π| ∂νT := abs_integral_le_integral_abs
        _ ≤ ∫ x, C * Real.exp (-(lam * T)) * (1 + ‖x‖ ^ 2) * ‖f‖ ∂νT := by
            refine integral_mono (hfi.sub (integrable_const _)).abs
              (((((integrable_const 1).add hsq).const_mul _)).mul_const _) fun x ↦ ?_
            exact herg T x f f.continuous.measurable ‖f‖ fun y ↦ f.norm_coe_le_norm y
        _ = C * Real.exp (-(lam * T)) * (1 + ∫ x, ‖x‖ ^ 2 ∂νT) * ‖f‖ := by
            rw [integral_mul_const, integral_const_mul, integral_add (integrable_const 1) hsq,
              integral_const, probReal_univ, one_smul]
        _ ≤ C * Real.exp (-(lam * T)) * (1 + K) * ‖f‖ := by gcongr
    have hzero : Tendsto (fun n : ℕ ↦ C * Real.exp (-(lam * (n : ℝ≥0))) * (1 + K) * ‖f‖) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(lam * (n : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
      have h2 := ((h1.const_mul C).mul_const (1 + K)).mul_const ‖f‖
      simpa using h2
    have h1 : |∫ x, f x ∂ν - ∫ x, f x ∂π| ≤ 0 :=
      ge_of_tendsto hzero (Eventually.of_forall fun n ↦ hbound n)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  -- the convergence of the whole sequence
  have hconv : ∀ f : Vec d →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (rescaled (1 / 2) X n ω) ∂μ) atTop (𝓝 (∫ x, f x ∂π)) := by
    intro f
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨θ, ν, hθ, hν, hνlim, -⟩ := exists_subseq_tendsto_of_lintegral_sq_le
      (ρ := fun k ↦ μ.map (rescaled (1 / 2) X (ns k)))
      (fun k ↦ Measure.isProbabilityMeasure_map (hGm _).aemeasurable) fun k ↦ hK _
    have h1 : ∀ f : Vec d →ᵇ ℝ, Tendsto (fun k ↦ ∫ ω, f (rescaled (1 / 2) X (ns (θ k)) ω) ∂μ)
        atTop (𝓝 (∫ x, f x ∂ν)) := fun f ↦ (hνlim f).congr fun k ↦
      integral_map (hGm _).aemeasurable f.continuous.measurable.aestronglyMeasurable
    refine ⟨θ, ?_⟩
    rw [← hlim (fun k ↦ ns (θ k)) (hns.comp hθ.tendsto_atTop) ν h1 f]
    exact h1 f
  refine ⟨π, hπ, (hQ.isStationaryDistribution_iff hα hα1 h.posDef hex π).2 hinv,
    fun π' hπ' hs ↦ huniq π' hπ'
      ((hQ.isStationaryDistribution_iff hα hα1 h.posDef hex π').1 hs 1), hπ2, ?_⟩
  have hfun : (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • walk X n ω) = rescaled (1 / 2) X := by
    funext n ω
    rw [rescaled, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  rw [hfun]
  refine ⟨fun n ↦ (hGm n).aemeasurable, aemeasurable_id, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  have h1 : ∫ x, f x ∂(π.map id) = ∫ x, f x ∂π := by rw [Measure.map_id]
  change Tendsto (fun n ↦ ∫ x, f x ∂(μ.map (rescaled (1 / 2) X n))) atTop
    (𝓝 (∫ x, f x ∂(π.map id)))
  rw [h1]
  exact (hconv f).congr fun n ↦
    (integral_map (hGm n).aemeasurable f.continuous.measurable.aestronglyMeasurable).symm

/-- **Theorem 1.1(b), dimension one.** For `d = 1` the stationary distribution has the density
`p(x) = C exp(-Sig⁻¹ (x²/2 - 2/(α+1) |x|^(α+1)))` with a normalising constant `C`. -/
theorem IsStationaryDistribution.map_eq_withDensity_of_isProbabilityMeasure {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {Sig : Matrix (Fin 1) (Fin 1) ℝ} (hSig : Sig.PosDef) {π : Measure (Vec 1)}
    [IsProbabilityMeasure π] (hπ : IsStationaryDistribution (limitDrift α) (sqrtMatrix Sig) π) :
    π.map (fun x ↦ x 0) = volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((∫ y : ℝ, Real.exp (-((Sig 0 0)⁻¹ * (y ^ 2 / 2 - 2 / (α + 1) * |y| ^ (α + 1)))))⁻¹ *
        Real.exp (-((Sig 0 0)⁻¹ * (x ^ 2 / 2 - 2 / (α + 1) * |x| ^ (α + 1))))) := by
  have hex : ∀ ν : Measure (Vec 1), IsProbabilityMeasure ν →
      HasWeakSolution (limitDrift α) (sqrtMatrix Sig) ν := fun ν _ ↦
    hasWeakSolution_limitDrift hα hα1 hSig ν
  obtain ⟨Q, hQ⟩ := exists_isLimitSemigroup hα hα1 hSig hex
  obtain ⟨π₀, hπ₀, -, huniq, hπ₀2, -⟩ := hQ.exists_invariant hα hα1 hSig hex
  have h1 : π = π₀ := huniq π inferInstance
    ((hQ.isStationaryDistribution_iff hα hα1 hSig hex π).1 hπ 1)
  exact (hπ.map_eq_withDensity hα hα1 hSig (h1 ▸ hπ₀2)).2

end RWSD
