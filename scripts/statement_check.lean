import Lean
import RWSD
import StatementCheck

/-! Checks of the restatements in `StatementCheck/`, run by `scripts/check_statements.sh`.

For each restatement of a theorem, lemma or proposition of the paper:

* every constant that occurs in the statement is declared in Mathlib or in the core library of Lean;
  in particular no definition of this repository occurs in it;
* the corresponding theorem of the library occurs in its proof, or in the proof of an auxiliary lemma
  of `StatementCheck/` that is used in it;
* the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

That the statement says the same as the paper is not checked here, see `docs/STATEMENT.md`. The
examples in `StatementCheck/Examples.lean` show that the assumptions can be satisfied. -/

open Lean Elab Command

/-- The restatements and the theorems of the library from which they are obtained. -/
def restatements : List (Name × Name) :=
  [(`StatementCheck.theorem_1_1_a, `RWSD.tendstoInDistribution_above_critical),
   (`StatementCheck.theorem_1_1_b, `RWSD.exists_tendstoInDistribution_on_critical),
   (`StatementCheck.theorem_1_1_b_density,
      `RWSD.IsStationaryDistribution.map_eq_withDensity_of_isProbabilityMeasure),
   (`StatementCheck.theorem_1_1_c, `RWSD.ae_tendsto_below_critical),
   (`StatementCheck.theorem_1_2_a, `RWSD.exists_tendstoInDistribution_subcritical),
   (`StatementCheck.theorem_1_2_b, `RWSD.exists_tendsto_supercritical),
   (`StatementCheck.vec_lyapunov_solution, `RWSD.vec_eq_inv_mulVec_of_lyapunov),
   (`StatementCheck.theorem_1_2_c, `RWSD.exists_tendstoInDistribution_critical_complex),
   (`StatementCheck.theorem_1_2_c_real, `RWSD.exists_tendstoInDistribution_critical),
   (`StatementCheck.theorem_1_3, `RWSD.exists_tendstoInDistribution_spectral_complex),
   (`StatementCheck.theorem_1_3_real, `RWSD.exists_tendstoInDistribution_spectral),
   (`StatementCheck.lemma_2_1, `RWSD.NonlinearAssumption.ae_norm_walk_le_above),
   (`StatementCheck.lemma_2_2, `RWSD.IsLimitSemigroup.exists_invariant),
   (`StatementCheck.lemma_2_3, `RWSD.exists_integral_norm_sq_rescaled_le),
   (`StatementCheck.lemma_2_4, `RWSD.DiffusionScheme.isTight_stepPath),
   (`StatementCheck.lemma_2_4_conditions, `RWSD.DiffusionScheme.exists_measureReal_step_le),
   (`StatementCheck.lemma_2_5, `RWSD.DiffusionScheme.tendsto_small_jumps),
   (`StatementCheck.lemma_2_6, `RWSD.DiffusionScheme.tendsto_generator),
   (`StatementCheck.lemma_2_7, `RWSD.DiffusionScheme.tendstoInDistribution_stepPath),
   (`StatementCheck.lemma_2_8, `RWSD.NonlinearAssumption.ae_norm_walk_le_below),
   (`StatementCheck.lemma_2_9, `RWSD.pathRecursion_norm_sq),
   (`StatementCheck.lemma_2_10, `RWSD.PathRecursion.tendsto_sub),
   (`StatementCheck.lemma_2_11, `RWSD.PathRecursion.eventually_notMem_Icc_of_pos),
   (`StatementCheck.lemma_2_12, `RWSD.PathRecursion.eq_zero_or_eq_of_mapClusterPt),
   (`StatementCheck.proposition_2_13, `RWSD.NonlinearAssumption.ae_tendsto_norm_sq_rescaled),
   (`StatementCheck.lemma_3_1, `RWSD.exists_Phi_limit),
   (`StatementCheck.lemma_3_2, `RWSD.IsNoise.exists_tendstoInDistribution_tsum),
   (`StatementCheck.proposition_A_2, `RWSD.measure_inter_tendsto_zero_eq_zero),
   (`StatementCheck.proposition_B_1, `RWSD.tendstoInDistribution_sum_martingaleDiff),
   (`StatementCheck.corollary_B_2, `RWSD.IsMartingaleDiff.tendstoInDistribution_mulVec_sum),
   (`StatementCheck.proposition_C_1, `RWSD.robbins_siegmund_condLExp),
   (`StatementCheck.theorem_D_3, `RWSD.exists_invariant_of_drift_of_minorisation)]

/-- The first component of the name of the module in which the constant is declared. -/
def libraryOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot
  | none => .anonymous

/-- The constants in the proof of `r`, and those in the proofs of the auxiliary lemmas. -/
partial def usedConstants (env : Environment) (r : Name) (seen : NameSet := {}) : NameSet :=
  match env.find? r with
  | some (.thmInfo info) => info.value.getUsedConstants.foldl (init := seen) fun seen c ↦
      if seen.contains c then seen
      else if libraryOf env c == `StatementCheck then usedConstants env c (seen.insert c)
      else seen.insert c
  | _ => seen

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  for (r, t) in restatements do
    match env.find? r with
    | some (.thmInfo info) =>
      for c in info.type.getUsedConstants do
        unless [`Init, `Std, `Mathlib].contains (libraryOf env c) do
          failures := failures.push m!"{r}: the statement contains {c}, which is declared \
            neither in Lean nor in Mathlib"
      if !(usedConstants env r).contains t then
        failures := failures.push m!"{r}: the proof does not use {t}"
      for a in ← liftCoreM (collectAxioms r) do
        if !standard.contains a then failures := failures.push m!"{r}: uses the axiom {a}"
    | _ => failures := failures.push m!"{r}: no such theorem"
  if failures.isEmpty then
    logInfo m!"RESTATEMENTS OK ({restatements.length}: Mathlib-only statements, proved from the \
      library, standard axioms)"
  else
    throwError MessageData.joinSep failures.toList "\n"
