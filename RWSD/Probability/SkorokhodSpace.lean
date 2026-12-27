module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # The Skorokhod space

The space `D([0, T], F)` consists of the functions on `[0, T]` that are right-continuous and have
left limits. Its topology is given by Skorokhod's distance

`d(x, y) = inf_λ max (sup_t |λ(t) - t|, sup_t d(x(λ(t)), y(t)))`,

where the infimum is over the increasing bijections `λ` of `[0, T]` onto itself; see Billingsley,
*Convergence of probability measures*, 1999, Section 12. The space is equipped with its Borel
`σ`-algebra. -/

public section

open Filter Set
open scoped ENNReal Topology

namespace RWSD

/-- The Skorokhod space `D([0, T], F)`: the functions on `[0, T]` that are right-continuous and have
left limits. -/
structure SkorokhodSpace (T : ℝ) (F : Type*) [TopologicalSpace F] where
  /-- The function. -/
  toFun : Icc (0 : ℝ) T → F
  continuousWithinAt_Ici : ∀ t, ContinuousWithinAt toFun (Ici t) t
  exists_tendsto_Iio : ∀ t, ∃ y, Tendsto toFun (𝓝[<] t) (𝓝 y)

namespace SkorokhodSpace

variable {T : ℝ} {F : Type*}

instance [TopologicalSpace F] : FunLike (SkorokhodSpace T F) (Icc (0 : ℝ) T) F where
  coe := toFun
  coe_injective x y h := by
    cases x
    cases y
    congr

@[ext]
theorem ext [TopologicalSpace F] {x y : SkorokhodSpace T F} (h : ∀ t, x t = y t) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk [TopologicalSpace F] (f : Icc (0 : ℝ) T → F) (h1 h2) :
    ⇑(⟨f, h1, h2⟩ : SkorokhodSpace T F) = f := rfl

/-! ### Skorokhod's distance -/

/-- Skorokhod's distance. -/
noncomputable instance [PseudoEMetricSpace F] : PseudoEMetricSpace (SkorokhodSpace T F) where
  edist x y := ⨅ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
    max (⨆ t, edist (lam t) t) (⨆ t, edist (x (lam t)) (y t))
  edist_self x := by
    refine le_antisymm (iInf_le_of_le (OrderIso.refl _) ?_) zero_le
    simp
  edist_comm := by
    have key : ∀ x y : SkorokhodSpace T F,
        (⨅ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
          max (⨆ t, edist (lam t) t) (⨆ t, edist (x (lam t)) (y t))) ≤
        ⨅ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
          max (⨆ t, edist (lam t) t) (⨆ t, edist (y (lam t)) (x t)) := by
      refine fun x y ↦ le_iInf fun lam ↦ iInf_le_of_le lam.symm (max_le_max ?_ ?_)
      · refine iSup_le fun t ↦ le_iSup_of_le (lam.symm t) ?_
        rw [lam.apply_symm_apply, edist_comm]
      · refine iSup_le fun t ↦ le_iSup_of_le (lam.symm t) ?_
        rw [lam.apply_symm_apply, edist_comm]
    exact fun x y ↦ le_antisymm (key x y) (key y x)
  edist_triangle x y z := by
    refine ENNReal.le_iInf_add_iInf fun lam mu ↦ iInf_le_of_le (mu.trans lam) (max_le ?_ ?_)
    · refine iSup_le fun t ↦ (edist_triangle _ (mu t) _).trans (add_le_add ?_ ?_)
      · exact le_max_of_le_left (le_iSup (fun t ↦ edist (lam t) t) (mu t))
      · exact le_max_of_le_left (le_iSup (fun t ↦ edist (mu t) t) t)
    · refine iSup_le fun t ↦ (edist_triangle _ (y (mu t)) _).trans (add_le_add ?_ ?_)
      · exact le_max_of_le_right (le_iSup (fun t ↦ edist (x (lam t)) (y t)) (mu t))
      · exact le_max_of_le_right (le_iSup (fun t ↦ edist (y (mu t)) (z t)) t)

theorem edist_def [PseudoEMetricSpace F] (x y : SkorokhodSpace T F) :
    edist x y = ⨅ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
      max (⨆ t, edist (lam t) t) (⨆ t, edist (x (lam t)) (y t)) := rfl

/-- The distance is at most the uniform distance. -/
theorem edist_le_of_forall [PseudoEMetricSpace F] {x y : SkorokhodSpace T F} {ε : ℝ≥0∞}
    (h : ∀ t, edist (x t) (y t) ≤ ε) : edist x y ≤ ε := by
  rw [edist_def]
  refine iInf_le_of_le (OrderIso.refl _) (max_le ?_ (iSup_le h))
  simp

/-- If there is a time change `λ` with `|λ(t) - t| ≤ ε` and `d(x(λ(t)), y(t)) ≤ ε` for all `t`,
then the distance of `x` and `y` is at most `ε`. -/
theorem edist_le_ofReal [PseudoMetricSpace F] {x y : SkorokhodSpace T F} {ε : ℝ}
    {lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T} (h1 : ∀ t, |(lam t : ℝ) - t| ≤ ε)
    (h2 : ∀ t, dist (x (lam t)) (y t) ≤ ε) : edist x y ≤ ENNReal.ofReal ε := by
  rw [edist_def]
  refine iInf_le_of_le lam (max_le (iSup_le fun t ↦ ?_) (iSup_le fun t ↦ ?_))
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h1 t)
  · rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h2 t)

/-- If the distance of `x` and `y` is less than `ε`, then there is such a time change. -/
theorem exists_orderIso_of_edist_lt [PseudoMetricSpace F] {x y : SkorokhodSpace T F} {ε : ℝ}
    (hε : 0 < ε) (h : edist x y < ENNReal.ofReal ε) :
    ∃ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
      ∀ t, dist (x (lam t)) (y t) ≤ ε := by
  rw [edist_def, iInf_lt_iff] at h
  obtain ⟨lam, hlam⟩ := h
  refine ⟨lam, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 := (le_iSup (fun t ↦ edist (lam t) t) t).trans ((le_max_left _ _).trans hlam.le)
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hε.le, Subtype.dist_eq, Real.dist_eq] at h1
  · have h1 := (le_iSup (fun t ↦ edist (x (lam t)) (y t)) t).trans
      ((le_max_right _ _).trans hlam.le)
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hε.le] at h1

/-- The open sets of the Skorokhod space in terms of the time changes `λ`. -/
theorem isOpen_iff [PseudoMetricSpace F] {U : Set (SkorokhodSpace T F)} :
    IsOpen U ↔ ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ y : SkorokhodSpace T F,
      (∃ lam : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, (∀ t, |(lam t : ℝ) - t| ≤ ε) ∧
        ∀ t, dist (x (lam t)) (y t) ≤ ε) → y ∈ U := by
  rw [EMetric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ε, hε, h⟩
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    refine ⟨δ, by exact_mod_cast hδ, fun y ⟨lam, h1, h2⟩ ↦ h ?_⟩
    rw [Metric.mem_eball']
    refine (edist_le_ofReal h1 h2).trans_lt ?_
    rwa [ENNReal.ofReal_coe_nnreal]
  · rintro ⟨ε, hε, h⟩
    refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.2 hε, fun y hy ↦ h y ?_⟩
    rw [Metric.mem_eball'] at hy
    exact exists_orderIso_of_edist_lt hε hy

/-- Uniform convergence implies convergence in the Skorokhod space. -/
theorem tendsto_of_forall [PseudoMetricSpace F] {ι : Type*} {l : Filter ι}
    {y : ι → SkorokhodSpace T F} {x : SkorokhodSpace T F}
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ t, dist (y i t) (x t) ≤ ε) : Tendsto y l (𝓝 x) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  filter_upwards [h δ (by exact_mod_cast hδ)] with i hi
  refine (edist_le_of_forall fun t ↦ ?_).trans_lt hδε
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hi t)

noncomputable instance [PseudoEMetricSpace F] : MeasurableSpace (SkorokhodSpace T F) := borel _

instance [PseudoEMetricSpace F] : BorelSpace (SkorokhodSpace T F) := ⟨rfl⟩

end SkorokhodSpace

end RWSD
