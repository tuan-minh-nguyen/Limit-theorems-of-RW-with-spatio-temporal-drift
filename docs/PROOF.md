# The proofs of the manuscript in Lean

The Lean proofs of Theorems 1.1, 1.2 and 1.3 follow the arguments of [paper/main.tex](../paper/main.tex). The tables below list, for the steps of these arguments, the Lean declarations that contain them. The numbers (1)–(122) are the equation numbers in [paper/main.pdf](../paper/main.pdf). The names are relative to the namespace `RWSD`. The places where the Lean proof takes another way are collected in [Differences from the manuscript](#differences-from-the-manuscript).

`scripts/check_declarations.py` checks that each declaration exists in the linked file. That it corresponds to the step in the first column is a reading of the two texts, not a machine check.

## Conventions

| Manuscript | Lean |
| --- | --- |
| $S_n$, $\mathcal F_n$ | [`walk`](../RWSD/Model.lean), [`history`](../RWSD/Model.lean) |
| Assumptions 1, 2 and 3 | [`MomentAssumption`](../RWSD/Model.lean), [`NonlinearAssumption`](../RWSD/Model.lean), [`LinearAssumption`](../RWSD/Model.lean) |
| The conditional drift $\mu(S_n,n)$ | [`IsDrift`](../RWSD/Noise.lean), [`nonlinearDrift`](../RWSD/Nonlinear/Basic.lean), [`linearDrift`](../RWSD/Linear/Noise.lean) |
| $U_1=X_1$ and $U_{n+1}=X_{n+1}-\mathbb E[X_{n+1}\mid\mathcal F_n]$ | [`noise`](../RWSD/Noise.lean) |
| Conditional means and moments of $U_{n+1}$ | [`IsDrift.condExp_noise`](../RWSD/Noise.lean), [`IsDrift.condExp_noise_mul`](../RWSD/Noise.lean), [`IsDrift.exists_integral_noise_rpow_le`](../RWSD/Noise.lean) |
| Martingale differences, and the hypotheses of Lemma 3.2 on $(U_k)$ | [`IsMartingaleDiff`](../RWSD/Probability/MartingaleL2.lean), [`IsNoise`](../RWSD/Probability/WeightedArray.lean) |
| $n^B$ and the product of a matrix and a vector | [`natPow`](../RWSD/Model.lean), [`mulVec`](../RWSD/Model.lean) |

## Appendix B · Martingale central limit theorems

| Manuscript | Lean |
| --- | --- |
| The central limit theorem for real martingale difference arrays, Corollary 3.1 of Hall and Heyde | [`ScalarCLT.MartDiffArray.mart_clt`](../RWSD/Probability/ScalarCLT.lean) |
| [Proposition B.1](../paper/main.tex#L2937), by the Cramér–Wold theorem | [`tendstoInDistribution_sum_martingaleDiff`](../RWSD/Probability/MultivariateCLT.lean) |
| [Corollary B.2](../paper/main.tex#L2964), with $X_{n,k}=\Lambda_n^{-1/2}\Delta_k$ | [`IsMartingaleDiff.tendstoInDistribution_mulVec_sum`](../RWSD/Probability/NormalizedCLT.lean) |

## Appendix C · The Robbins–Siegmund theorem

| Manuscript | Lean |
| --- | --- |
| [Proposition C.1](../paper/main.tex#L2984) | [`robbins_siegmund_condLExp`](../RWSD/Probability/RobbinsSiegmund.lean), and [`robbins_siegmund`](../RWSD/Probability/RobbinsSiegmund.lean) for integrable variables |

## Lemmas 2.1 and 2.8

[Lemma 2.1](../paper/main.tex#L382) · [Lemma 2.8](../paper/main.tex#L1669)

| Manuscript | Lean |
| --- | --- |
| $\mathbb E[\lVert S_{n+1}\rVert^2\mid\mathcal F_n]$, (4) and (42) | [`NonlinearAssumption.condExp_norm_walk_sq`](../RWSD/Nonlinear/Basic.lean) |
| (5) and (43), Young's inequality | [`young_drift`](../RWSD/Nonlinear/Growth.lean) |
| (6), Taylor expansion of $n^\theta/(n+1)^\theta$ | [`div_rpow_le`](../RWSD/Nonlinear/Growth.lean) |
| Application of Proposition C.1 to $Z_n=\lVert S_n\rVert^2/n^\theta$ | [`NonlinearAssumption.ae_norm_walk_sq_le`](../RWSD/Nonlinear/Growth.lean) |
| **Lemma 2.1**, $\theta=1+2\varepsilon$ | [`NonlinearAssumption.ae_norm_walk_le_above`](../RWSD/Nonlinear/Growth.lean) |
| **Lemma 2.8**, $\theta=2\gamma+2\varepsilon$ | [`NonlinearAssumption.ae_norm_walk_le_below`](../RWSD/Nonlinear/Growth.lean) |

## Theorem 1.1(a)

[Statement](../paper/main.tex#L206) · [Proof](../paper/main.tex#L444)

| Manuscript | Lean |
| --- | --- |
| Doob decomposition | [`walk_eq_sum_noise_add`](../RWSD/Nonlinear/AboveCritical.lean) |
| (7) | [`NonlinearAssumption.ae_tendsto_sqrt_mul_norm_drift`](../RWSD/Nonlinear/AboveCritical.lean) |
| (8), the sum of the drift terms is $o(\sqrt n)$ | [`tendsto_sum_drift_div_sqrt`](../RWSD/Nonlinear/AboveCritical.lean) |
| $\mathbb E[U_{k+1}U_{k+1}^\top\mid\mathcal F_k]=\Sigma+\delta_k$ | [`NonlinearAssumption.condExp_noise_mul`](../RWSD/Nonlinear/Basic.lean) |
| (10) and $\mathbb E\lVert\delta_k\rVert\le Ck^{2\alpha-2\beta}$ | [`MomentAssumption.exists_eLpNorm_walk_le`](../RWSD/Nonlinear/AboveCritical.lean), [`MomentAssumption.exists_integral_nonlinearDrift_sq_le`](../RWSD/Nonlinear/AboveCritical.lean) |
| (9), $\Lambda_n=n\Sigma+o(n)$ | [`IsNoise.tendsto_covMatrix`](../RWSD/Probability/NormalizedMartingale.lean) |
| $\delta_k\to0$ almost surely, by Lemma 2.1 | [`NonlinearAssumption.ae_tendsto_condExp_noise_mul`](../RWSD/Nonlinear/AboveCritical.lean) |
| The conditional Lindeberg condition | [`IsNoise.tendstoInMeasure_lindeberg`](../RWSD/Probability/WeightedArray.lean) |
| $\Lambda_n^{-1/2}M_n\to\mathcal N(0,I_d)$, by Corollary B.2 | [`IsNoise.tendstoInDistribution_inv_sqrtMatrix_mulVec`](../RWSD/Probability/NormalizedMartingale.lean) |
| $n^{-1/2}\Lambda_n^{1/2}\to\Sigma^{1/2}$ and $n^{-1/2}M_n\to\mathcal N(0,\Sigma)$ | [`IsNoise.tendsto_sqrtMatrix_covMatrix`](../RWSD/Probability/NormalizedMartingale.lean), [`IsNoise.tendstoInDistribution_inv_sqrt_smul_sum`](../RWSD/Probability/NormalizedMartingale.lean) |
| **Theorem 1.1(a)** | [`tendstoInDistribution_above_critical`](../RWSD/Nonlinear/AboveCritical.lean) |

## Lemma 2.2

[Statement](../paper/main.tex#L649) · [Proof](../paper/main.tex#L663)

| Manuscript | Lean |
| --- | --- |
| The equation (1), weak solutions and stationary distributions | [`IsBrownianMotion`](../RWSD/SDE/Basic.lean), [`IsWeakSolution`](../RWSD/SDE/Basic.lean), [`IsStationaryDistribution`](../RWSD/SDE/Basic.lean), [`limitDrift`](../RWSD/SDE/Basic.lean) |
| The Lyapunov function $\lVert x\rVert^2$, with (13) | [`exists_norm_add_smul_limitDrift_sq_le`](../RWSD/SDE/EulerMoments.lean), [`IsLimitSemigroup.exists_lintegral_norm_sq_le`](../RWSD/SDE/SemigroupLimit.lean) |
| Existence for every initial law | [`hasWeakSolution_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean) |
| Uniqueness in law | [`IsWeakSolution.tendsto_integral_eulerKernel`](../RWSD/SDE/EulerConvergence.lean), [`IsWeakSolution.map_eq_of_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean) |
| The semigroup $(P_t)$ and the Markov property | [`exists_isLimitSemigroup`](../RWSD/SDE/Semigroup.lean), [`IsLimitSemigroup.add_eq_comp`](../RWSD/SDE/Semigroup.lean), [`IsLimitSemigroup.map_eq_of_map_zero_eq_dirac`](../RWSD/SDE/Semigroup.lean), [`IsLimitSemigroup.condExp_eq`](../RWSD/SDE/Semigroup.lean) |
| The minorisation condition on $\lbrace\lVert x\rVert^2\le R\rbrace$ | [`exists_eulerKernel_small`](../RWSD/SDE/EulerSmallSet.lean), [`IsLimitSemigroup.exists_small`](../RWSD/SDE/SemigroupLimit.lean) |
| [Theorem D.3](../paper/main.tex#L3149) | [`exists_invariant_of_drift_of_small`](../RWSD/SDE/Harris.lean), [`exists_invariant_of_drift_of_minorisation`](../RWSD/SDE/Harris.lean) |
| (12) | [`IsLimitSemigroup.exists_invariant`](../RWSD/SDE/Ergodicity.lean) |
| **Lemma 2.2** | [`hasWeakSolution_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean), [`IsWeakSolution.map_eq_of_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean), [`exists_semigroup_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean) |

## Lemma 2.3

[Statement](../paper/main.tex#L702) · [Proof](../paper/main.tex#L705)

| Manuscript | Lean |
| --- | --- |
| $G_n$, $R_n$, the recursion (11) and the bound for $R_n$, with $\gamma=1/2$ | [`rescaled`](../RWSD/Nonlinear/Rescaled.lean), [`remainder`](../RWSD/Nonlinear/Rescaled.lean), [`rescaled_succ`](../RWSD/Nonlinear/Rescaled.lean), [`norm_remainder_le`](../RWSD/Nonlinear/Rescaled.lean) |
| $\langle x,-\frac12x+H(x)\rangle\le-\frac14\lVert x\rVert^2+c_3$ | [`exists_radialDrift_half_le`](../RWSD/Nonlinear/CriticalWalk.lean) |
| Expansion of $\mathbb E\lVert G_{n+1}\rVert^2$ | [`integral_norm_sq_rescaled_succ_le`](../RWSD/Nonlinear/CriticalWalk.lean) |
| Induction on $n$ | [`exists_forall_le_of_recursion`](../RWSD/Nonlinear/CriticalWalk.lean) |
| **Lemma 2.3** | [`exists_integral_norm_sq_rescaled_le`](../RWSD/Nonlinear/CriticalWalk.lean) |

## Lemma 2.4

[Statement](../paper/main.tex#L779) · [Proof](../paper/main.tex#L785)

The estimates of Lemmas 2.4–2.7 are proved for a class of recursions [`DiffusionScheme`](../RWSD/Nonlinear/Critical/Scheme.lean) that contains the rescaled walk ([`NonlinearAssumption.diffusionScheme`](../RWSD/Nonlinear/CriticalWalk.lean)) and an Euler scheme with Gaussian noise ([`exists_diffusionScheme_gaussian`](../RWSD/SDE/GaussianScheme.lean)). The latter is used for the existence part of Lemma 2.2.

| Manuscript | Lean |
| --- | --- |
| $t_n$ and $m(n,t)$ | [`clock`](../RWSD/Nonlinear/Critical/Scheme.lean), [`lastIndex`](../RWSD/Nonlinear/Critical/Clock.lean) |
| (14) | [`NonlinearAssumption.condExp_norm_noise_sq`](../RWSD/Nonlinear/Basic.lean) |
| The iterated recursion | [`DiffusionScheme.eq_add_sum_driftStep_add_sum_noiseStep`](../RWSD/Nonlinear/Critical/Aldous.lean) |
| Doob's inequality for the martingale $M^{(n)}$ | [`measureReal_max_norm_sum_Ico_le`](../RWSD/Nonlinear/Critical/StoppingTimes.lean) |
| (15), and the sum of the drift terms | [`DiffusionScheme.exists_integral_sum_norm_driftStep_le`](../RWSD/Nonlinear/Critical/Aldous.lean) |
| Condition (i) | [`DiffusionScheme.exists_measureReal_max_le`](../RWSD/Nonlinear/Critical/Aldous.lean), [`DiffusionScheme.exists_measureReal_step_gt_le`](../RWSD/Nonlinear/StepProcess.lean) |
| (17), the length of the window | [`DiffusionScheme.sum_inv_mul_measureReal_le`](../RWSD/Nonlinear/Critical/StoppingTimes.lean) |
| (18), the drift terms in the window | [`DiffusionScheme.exists_integral_window_driftStep_le`](../RWSD/Nonlinear/Critical/StoppingTimes.lean) |
| (19), the martingale term | [`DiffusionScheme.exists_integral_window_noiseStep_sq_le`](../RWSD/Nonlinear/Critical/StoppingTimes.lean) |
| (16), the increment over a window | [`DiffusionScheme.exists_measureReal_window_le`](../RWSD/Nonlinear/Critical/StoppingTimes.lean) |
| Condition (ii) | [`DiffusionScheme.exists_measureReal_stopping_le`](../RWSD/Nonlinear/Critical/Aldous.lean), [`DiffusionScheme.isStoppingTime_lastIndex`](../RWSD/Nonlinear/StepProcess.lean), [`DiffusionScheme.exists_measureReal_step_le`](../RWSD/Nonlinear/StepProcess.lean) |
| Aldous' criterion | [`DiffusionScheme.exists_measureReal_modulus_le`](../RWSD/Nonlinear/Critical/Modulus.lean), [`isTightMeasureSet_range_of_oscSet`](../RWSD/Nonlinear/Critical/PathSpace.lean) |
| Tightness of the interpolated paths in $C([0,\infty),\mathbb R^d)$ | [`DiffusionScheme.isTight_path`](../RWSD/Nonlinear/Critical/Tightness.lean) |
| The space $D([0,T],\mathbb R^d)$, and $\bar G^{(n)}$ as an element of it | [`SkorokhodSpace`](../RWSD/Probability/SkorokhodSpace.lean), [`stepPath`](../RWSD/Nonlinear/StepPath.lean), [`DiffusionScheme.measurable_stepPath`](../RWSD/Nonlinear/StepPath.lean) |
| **Lemma 2.4** | [`DiffusionScheme.isTight_stepPath`](../RWSD/Nonlinear/StepPath.lean) |

## Lemma 2.5

[Statement](../paper/main.tex#L1022) · [Proof](../paper/main.tex#L1031)

| Manuscript | Lean |
| --- | --- |
| The jumps of $\bar G^{(n)}$ are the increments $G_{j+1}-G_j$ | [`sub_leftLim_lastIndex`](../RWSD/Nonlinear/StepProcess.lean) |
| (21) and (22), summable tail probabilities | [`DiffusionScheme.exists_measureReal_increment_gt_le`](../RWSD/Nonlinear/Critical/SmallJumps.lean) |
| **Lemma 2.5** | [`DiffusionScheme.tendsto_small_jumps`](../RWSD/Nonlinear/Critical/SmallJumps.lean) |

## Lemma 2.6

[Statement](../paper/main.tex#L1135) · [Proof](../paper/main.tex#L1149)

| Manuscript | Lean |
| --- | --- |
| The operator (23) | [`generator`](../RWSD/Nonlinear/Critical/TestFunctions.lean) |
| (24) and (25), Taylor's formula | [`IsTestFunction.exists_norm_taylor_sub_le`](../RWSD/Nonlinear/Critical/TestFunctions.lean) |
| (26) and (27) | [`DiffusionScheme.exists_integral_driftStep_sq_le`](../RWSD/Nonlinear/Critical/Moments.lean), [`DiffusionScheme.exists_integral_increment_sq_le`](../RWSD/Nonlinear/Critical/Moments.lean) |
| (28), truncated second moments | [`DiffusionScheme.exists_integral_indicator_increment_le`](../RWSD/Nonlinear/Critical/Moments.lean) |
| The conditional expectation of one increment, (29)–(33) | [`DiffusionScheme.condExp_fderiv_noiseStep`](../RWSD/Nonlinear/Critical/OneStep.lean), [`DiffusionScheme.exists_norm_condExp_fderiv_fderiv_noiseStep_le`](../RWSD/Nonlinear/Critical/OneStep.lean), [`DiffusionScheme.exists_integral_norm_condExp_sub_generator_le`](../RWSD/Nonlinear/Critical/OneStep.lean) |
| (34), comparison of the sum with the integral | [`norm_integral_sub_sum_lastIndex_le`](../RWSD/Nonlinear/Critical/Generator.lean), [`DiffusionScheme.exists_generator_error_le`](../RWSD/Nonlinear/Critical/Generator.lean) |
| **Lemma 2.6** | [`DiffusionScheme.tendsto_generator`](../RWSD/Nonlinear/Critical/Generator.lean) |

## Lemma 2.7

[Statement](../paper/main.tex#L1420) · [Proof](../paper/main.tex#L1433)

| Manuscript | Lean |
| --- | --- |
| A convergent subsequence | [`DiffusionScheme.exists_subseq_tendsto_pathLaw`](../RWSD/Nonlinear/Critical/DiffusionApproximation.lean) |
| (36) and (37) | [`DiffusionScheme.exists_norm_integral_martingaleIncrement_le`](../RWSD/Nonlinear/Critical/MartingaleProblem.lean) |
| The limit solves the martingale problem | [`IsMartingaleSolution`](../RWSD/Nonlinear/Critical/MartingaleProblem.lean), [`DiffusionScheme.isMartingaleSolution_of_tendsto`](../RWSD/Nonlinear/Critical/MartingaleProblem.lean) |
| A solution of the martingale problem is a weak solution | [`IsMartingaleSolution.setIntegral_exp_driftIncrement`](../RWSD/Nonlinear/Critical/MartingaleCharacter.lean), [`IsMartingaleSolution.isBrownianMotion_limitNoise`](../RWSD/Nonlinear/Critical/WeakSolution.lean), [`IsMartingaleSolution.isWeakSolution`](../RWSD/Nonlinear/Critical/WeakSolution.lean) |
| Every limit has the same law, by Lemma 2.2 | [`IsWeakSolution.map_eq_of_limitDrift`](../RWSD/Nonlinear/LimitEquation.lean) |
| Convergence of the interpolated paths in $C([0,\infty),\mathbb R^d)$ | [`DiffusionScheme.exists_tendsto_pathLaw`](../RWSD/Nonlinear/PathConvergence.lean), [`DiffusionScheme.tendstoInDistribution_path`](../RWSD/Nonlinear/StepPath.lean) |
| **Lemma 2.7** | [`DiffusionScheme.tendstoInDistribution_stepPath`](../RWSD/Nonlinear/StepPath.lean) |

## Theorem 1.1(b)

[Statement](../paper/main.tex#L206) · [Proof](../paper/main.tex#L1534)

| Manuscript | Lean |
| --- | --- |
| $\ell_k$ and $T_k\to T$ | [`startIndex`](../RWSD/Nonlinear/OnCritical.lean), [`tendsto_clock_sub_startIndex`](../RWSD/Nonlinear/OnCritical.lean) |
| $G_{n_k}$ converges in distribution to $X_T^{\nu_T}$ | [`DiffusionScheme.tendsto_integral_of_tendsto_pathLaw`](../RWSD/Nonlinear/Critical/DiffusionApproximation.lean) |
| (38), $\nu=\nu_TP_T$, and the second moment of $\nu_T$ | [`NonlinearAssumption.exists_eq_integral_semigroup`](../RWSD/Nonlinear/OnCritical.lean), [`exists_subseq_tendsto_of_lintegral_sq_le`](../RWSD/Probability/Subsequence.lean) |
| **Theorem 1.1(b)**, by $T\to\infty$ | [`exists_tendstoInDistribution_on_critical`](../RWSD/Nonlinear/OnCritical.lean) |
| $\frac\Sigma2p'(x)=(-\frac x2+H(x))p(x)$ | [`hasDerivAt_stationaryWeight`](../RWSD/SDE/StationaryDensity.lean), [`integrable_stationaryWeight`](../RWSD/SDE/StationaryDensity.lean) |
| **Theorem 1.1(b)**, the density for $d=1$ | [`IsStationaryDistribution.integral_scalarDrift_mul_add_eq_zero`](../RWSD/SDE/StationaryDensity.lean), [`IsStationaryDistribution.map_eq_withDensity_of_isProbabilityMeasure`](../RWSD/Nonlinear/LimitEquation.lean) |

## Lemmas 2.9 and 2.10

[Lemma 2.9](../paper/main.tex#L1722) · [Lemma 2.10](../paper/main.tex#L1873)

| Manuscript | Lean |
| --- | --- |
| (39), (40) and (41) | [`rescaled_succ`](../RWSD/Nonlinear/Rescaled.lean), [`norm_remainder_le`](../RWSD/Nonlinear/Rescaled.lean) |
| The function $h$, and $h\gt0$ on $(0,r^2)$ | [`radialDrift`](../RWSD/Nonlinear/LimitPoints.lean), [`two_mul_inner_rescaledField`](../RWSD/Nonlinear/LimitPoints.lean), [`radialDrift_pos`](../RWSD/Nonlinear/LimitPoints.lean), [`radialDrift_neg`](../RWSD/Nonlinear/LimitPoints.lean) |
| (45) | [`norm_sq_rescaled_succ`](../RWSD/Nonlinear/LimitPoints.lean) |
| The process $Q_n=M_n+A_n$ | [`pathNoise`](../RWSD/Nonlinear/LimitPoints.lean) |
| Convergence of the martingale $M_n$ on $\lbrace\sigma_{m,\varepsilon}=\infty\rbrace$ | [`IsDrift.ae_exists_tendsto_sum_inner`](../RWSD/Nonlinear/LimitPoints.lean) |
| Convergence of $A_n$ | [`IsDrift.ae_summable_noise_sq`](../RWSD/Nonlinear/LimitPoints.lean), [`abs_driftError_le`](../RWSD/Nonlinear/LimitPoints.lean) |
| **Lemma 2.9**, convergence of $Q_n$ | [`ae_exists_tendsto_pathNoise`](../RWSD/Nonlinear/LimitPoints.lean) |
| **Lemmas 2.9 and 2.10**, (44) and $V_{n+1}-V_n\to0$ | [`PathRecursion`](../RWSD/Nonlinear/Excursion.lean), [`pathRecursion_norm_sq`](../RWSD/Nonlinear/LimitPoints.lean) |

## Lemmas 2.11 and 2.12, Proposition 2.13

[Lemma 2.11](../paper/main.tex#L1918) · [Lemma 2.12](../paper/main.tex#L2059) · [Proposition 2.13](../paper/main.tex#L2159)

These are statements on a single path. In Lean they are proved for every sequence with the properties of Lemmas 2.9 and 2.10 ([`PathRecursion`](../RWSD/Nonlinear/Excursion.lean)).

| Manuscript | Lean |
| --- | --- |
| The random integer $N$, (46) and (47) | [`PathRecursion.exists_forall_ge`](../RWSD/Nonlinear/Excursion.lean) |
| (48), and **Lemma 2.11** | [`PathRecursion.eventually_notMem_Icc_of_pos`](../RWSD/Nonlinear/Excursion.lean), [`PathRecursion.eventually_notMem_Icc_of_neg`](../RWSD/Nonlinear/Excursion.lean) |
| (49) | [`exists_forall_radialDrift_le`](../RWSD/Nonlinear/LimitPoints.lean) |
| **Lemma 2.12** | [`PathRecursion.exists_eventually_lt`](../RWSD/Nonlinear/Excursion.lean), [`PathRecursion.eq_zero_or_eq_of_mapClusterPt`](../RWSD/Nonlinear/Excursion.lean) |
| **Proposition 2.13** | [`PathRecursion.tendsto_zero_or`](../RWSD/Nonlinear/Excursion.lean), [`NonlinearAssumption.ae_tendsto_norm_sq_rescaled`](../RWSD/Nonlinear/LimitPoints.lean) |

## Proposition A.2

[Statement](../paper/main.tex#L2761) · [Proof](../paper/main.tex#L2793)

| Manuscript | Lean |
| --- | --- |
| (99), the truncated noise | [`NonConvergence.centredTruncation`](../RWSD/NonConvergence/Truncation.lean), [`NonConvergence.truncatedNoise`](../RWSD/NonConvergence/Truncation.lean) |
| (100) and the Borel–Cantelli lemma | [`NonConvergence.ae_summable_condTail`](../RWSD/NonConvergence/Truncation.lean), [`NonConvergence.ae_eventually_norm_le_sqrt`](../RWSD/NonConvergence/Truncation.lean) |
| (101) | [`NonConvergence.mul_norm_condExp_truncate_le`](../RWSD/NonConvergence/Truncation.lean), [`NonConvergence.eventually_sum_Ico_le`](../RWSD/NonConvergence/Main.lean) |
| (102) and (106) | [`NonConvergence.condExp_norm_truncatedNoise_sq`](../RWSD/NonConvergence/Truncation.lean) |
| Conditions (i)–(v) for the recursion | [`NonConvergence.goodEvent`](../RWSD/NonConvergence/Phases.lean), [`NonConvergence.eventually_mem_goodEvent`](../RWSD/NonConvergence/Main.lean) |
| In place of [Proposition A.1](../paper/main.tex#L2709) | [`NonConvergence.NoisyRecursion.measureReal_le_of_forall_norm_lt`](../RWSD/NonConvergence/Phases.lean), [`NonConvergence.NoisyRecursion.measureReal_le_of_le_norm`](../RWSD/NonConvergence/Phases.lean), [`NonConvergence.NoisyRecursion.measureReal_inter_le`](../RWSD/NonConvergence/KeyEstimate.lean), [`NonConvergence.NoisyRecursion.measure_inter_tendsto_eq_zero`](../RWSD/NonConvergence/KeyEstimate.lean) |
| **Proposition A.2** | [`measure_inter_tendsto_zero_eq_zero`](../RWSD/NonConvergence/Main.lean) |

## Theorem 1.1(c)

[Statement](../paper/main.tex#L206) · [Proof](../paper/main.tex#L2224)

| Manuscript | Lean |
| --- | --- |
| Verification of (95) for $c_n=n^{-\gamma}$ | [`mul_rpow_sq_le_sum`](../RWSD/Nonlinear/BelowCritical.lean) |
| $\langle x,F(x)\rangle\ge0$ near the origin | [`inner_rescaledField_nonneg`](../RWSD/Nonlinear/BelowCritical.lean) |
| $\mathbb E[\lVert U_{n+1}\rVert^2\mid\mathcal F_n]\to\mathrm{tr}(\Sigma)$ on $\Gamma_0$ | [`NonlinearAssumption.condExp_norm_noise_sq`](../RWSD/Nonlinear/Basic.lean), [`norm_nonlinearDrift_sq_le`](../RWSD/Nonlinear/BelowCritical.lean) |
| $\mathbb P(\Gamma_0)=0$, by Proposition A.2 | [`NonlinearAssumption.measure_tendsto_zero_eq_zero`](../RWSD/Nonlinear/BelowCritical.lean) |
| **Theorem 1.1(c)** | [`ae_tendsto_below_critical`](../RWSD/Nonlinear/BelowCritical.lean), [`ae_tendsto_infDist_sphere_below_critical`](../RWSD/Nonlinear/BelowCritical.lean) |

## Lemma 3.1

[Statement](../paper/main.tex#L2272) · [Proof](../paper/main.tex#L2292)

| Manuscript | Lean |
| --- | --- |
| $\log(I_d+A/j)$, its exponential, and the estimate of $\log(I_d+A/j)-A/j$ | [`logOneAdd`](../RWSD/Linear/Logarithm.lean), [`exp_logOneAdd`](../RWSD/Linear/Logarithm.lean), [`norm_logOneAdd_sub_le`](../RWSD/Linear/Logarithm.lean) |
| (53) | [`productExponent`](../RWSD/Linear/Product.lean), [`scaledPhi_eq_mul_exp`](../RWSD/Linear/Product.lean) |
| The two terms in the exponent converge with errors $O(n^{-1})$ | [`inv_sub_log_mem_Icc`](../RWSD/Linear/Product.lean), [`exists_productExponent_limit`](../RWSD/Linear/Product.lean) |
| (50) and (54) | [`exists_norm_scaledPhi_sub_le`](../RWSD/Linear/Product.lean), [`exists_scaledPhi_limit`](../RWSD/Linear/Product.lean) |
| (55), and $\lVert t^A\rVert\le Ct^a$, $\lVert t^{-A}\rVert\le Ct^{-b}$ | [`exp_smul_jordanBlock_apply`](../RWSD/Linear/JordanExp.lean), [`exists_norm_exp_smul_le`](../RWSD/Linear/Spectrum.lean), [`exists_norm_exp_neg_smul_le`](../RWSD/Linear/Spectrum.lean) |
| (51) | [`exists_norm_Phi_mul_inv_le`](../RWSD/Linear/Product.lean), [`exists_norm_Phi_mul_inv_le_of_ge`](../RWSD/Linear/Product.lean) |
| **Lemma 3.1**, with (50) and (52) | [`exists_Phi_limit`](../RWSD/Linear/Product.lean) |

## Lemma 3.2

[Statement](../paper/main.tex#L2360) · [Proof](../paper/main.tex#L2373)

| Manuscript | Lean |
| --- | --- |
| (57) and (58) | [`walk_succ_eq`](../RWSD/Linear/Noise.lean), [`mulVec_walk_eq_sum`](../RWSD/Linear/Noise.lean) |
| (59) | [`IsDrift.exists_integral_walk_sq_le`](../RWSD/Linear/Noise.lean) |
| (56) and (60) | [`LinearAssumption.isNoise`](../RWSD/Linear/Noise.lean) |
| (62) | [`exists_norm_sq_le_trace`](../RWSD/Probability/WeightedSeries.lean) |
| Convergence of the series in $L^2$ | [`IsNoise.exists_tendsto_sum_mulVec`](../RWSD/Probability/WeightedSeries.lean) |
| (63), the weighted sums of a null sequence | [`tendsto_sum_mul_of_null`](../RWSD/Probability/WeightedArray.lean) |
| (64) | [`IsNoise.tendstoInMeasure_lindeberg`](../RWSD/Probability/WeightedArray.lean) |
| Finite sums, by Proposition B.1 | [`IsNoise.tendstoInDistribution_sum`](../RWSD/Probability/WeightedArray.lean) |
| (65), the choice of $k_n$ | [`IsNoise.tendstoInDistribution_tsum`](../RWSD/Probability/WeightedArray.lean) |
| **Lemma 3.2** | [`IsNoise.exists_tendstoInDistribution_tsum`](../RWSD/Probability/WeightedSeries.lean) |

## Theorem 1.2(a)

[Statement](../paper/main.tex#L242) · [Proof](../paper/main.tex#L2427)

| Manuscript | Lean |
| --- | --- |
| $\Phi(n)\Phi(k)^{-1}=(k/n)^{-A}+O(n^{-1})$ | [`exists_norm_Phi_mul_inv_sub_le`](../RWSD/Linear/CovarianceIntegral.lean) |
| (66) | [`tendsto_compact_covariance`](../RWSD/Linear/CovarianceIntegral.lean) |
| (67) | [`stableArray`](../RWSD/Linear/Arrays.lean), [`isWeightArray_stableArray`](../RWSD/Linear/Arrays.lean) |
| (68) | [`norm_sum_covTerm_le`](../RWSD/Linear/SubcriticalCovariance.lean), [`norm_integral_expConj_le`](../RWSD/Linear/SubcriticalCovariance.lean) |
| (69) | [`tendsto_subcritical_covariance`](../RWSD/Linear/SubcriticalCovariance.lean) |
| (70) | [`hasDerivAt_smul_expConj_neg_log`](../RWSD/Linear/Lyapunov.lean), [`lyapunov_integral_Ioc`](../RWSD/Linear/SubcriticalCovariance.lean) |
| (71) | [`eq_zero_of_lyapunov_eq_zero`](../RWSD/Linear/Lyapunov.lean), [`eq_zero_of_lyapunov_eq_zero_of_re_lt`](../RWSD/Linear/SubcriticalCovariance.lean) |
| $\mathrm{vec}(\Xi)=(I_d\otimes B+B\otimes I_d)^{-1}\mathrm{vec}(\Sigma)$, the formula after Theorem 1.2 | [`vec_lyapunov`](../RWSD/Linear/Lyapunov.lean), [`vec_eq_inv_mulVec_of_lyapunov`](../RWSD/Linear/Lyapunov.lean) |
| **Theorem 1.2(a)** | [`exists_tendstoInDistribution_subcritical`](../RWSD/Linear/Subcritical.lean) |

## Theorem 1.2(b)

[Statement](../paper/main.tex#L242) · [Proof](../paper/main.tex#L2477)

| Manuscript | Lean |
| --- | --- |
| (72) and the $L^2$ martingale convergence theorem | [`IsMartingaleDiff.exists_limit`](../RWSD/Probability/MartingaleL2.lean), [`exists_tendsto_linearMartingale`](../RWSD/Linear/Series.lean) |
| (73) | [`tendsto_natPow_neg_mulVec_walk`](../RWSD/Linear/Series.lean) |
| $v^\top\mathbb E[U_kU_k^\top]v\ge c\lVert v\rVert^2$ for large $k$ | [`IsNoise.exists_eventually_le_integral_inner_sq`](../RWSD/Linear/NonDegenerate.lean) |
| $v^\top\mathrm{Cov}(W)v$ as a series of orthogonal terms, and non-degeneracy | [`hasSum_integral_inner_sq_of_tendsto`](../RWSD/Linear/NonDegenerate.lean), [`integral_inner_sq_pos_of_tendsto`](../RWSD/Linear/NonDegenerate.lean) |
| (74) | [`unstableArray`](../RWSD/Linear/Arrays.lean), [`isWeightArray_unstableArray`](../RWSD/Linear/Arrays.lean) |
| (75) | [`norm_tsum_covTerm_le`](../RWSD/Linear/SupercriticalCovariance.lean), [`norm_integral_expConj_Ioi_le`](../RWSD/Linear/SupercriticalCovariance.lean) |
| (76) | [`tendsto_supercritical_covariance`](../RWSD/Linear/SupercriticalCovariance.lean) |
| The Lyapunov equation | [`lyapunov_integral_Ioi`](../RWSD/Linear/SupercriticalCovariance.lean), [`eq_zero_of_lyapunov_eq_zero_of_lt_re`](../RWSD/Linear/SupercriticalCovariance.lean) |
| (77) | [`isSumInL2_unstableArray`](../RWSD/Linear/Series.lean), [`tendsto_Phi_sub_natPow_mulVec`](../RWSD/Linear/Series.lean) |
| **Theorem 1.2(b)** | [`exists_tendsto_supercritical`](../RWSD/Linear/Supercritical.lean) |

## Theorems 1.2(c) and 1.3

[Statement of Theorem 1.3](../paper/main.tex#L291) · [Proof](../paper/main.tex#L2541)

| Manuscript | Lean |
| --- | --- |
| (3), $E_s$, $E_c$, $E_u$ and the projections | [`spectralSubspace`](../RWSD/Linear/SpectralSubspace.lean), [`spectralSubspace_univ`](../RWSD/Linear/Decomposition.lean), [`IsSpectralProjections`](../RWSD/Linear/SpectralSubspace.lean), [`exists_isSpectralProjections`](../RWSD/Linear/Decomposition.lean), [`IsSpectralProjections.commute`](../RWSD/Linear/Decomposition.lean) |
| Coordinates in orthonormal bases | [`basisMatrix`](../RWSD/Linear/SpectralSubspace.lean), [`restrictMatrix`](../RWSD/Linear/SpectralSubspace.lean) |
| The Jordan decomposition of $A_c$ and the matrices $D_n$ | [`IsCriticalJordanForm`](../RWSD/Linear/Normalization.lean), [`logScale`](../RWSD/Linear/Defs.lean) |
| (78) | [`exists_tendsto_linearMartingale`](../RWSD/Linear/Series.lean), [`natPow_neg_mulVec_projection`](../RWSD/Linear/MainTheorem.lean) |
| (79) | [`stableArray`](../RWSD/Linear/Arrays.lean), [`centerArray`](../RWSD/Linear/CenterArray.lean), [`unstableArray`](../RWSD/Linear/Arrays.lean) |
| (80) and (81) | [`isWeightArray_stableArray`](../RWSD/Linear/Arrays.lean), [`isWeightArray_unstableArray`](../RWSD/Linear/Arrays.lean) |
| (82) | [`exp_smul_jordanMatrix`](../RWSD/Linear/JordanExp.lean), [`criticalKernel_apply`](../RWSD/Linear/Critical.lean) |
| (83) | [`norm_criticalKernel_le`](../RWSD/Linear/Critical.lean), [`exists_norm_critical_le`](../RWSD/Linear/Critical.lean), [`HasCriticalBound`](../RWSD/Linear/CenterArray.lean) |
| (84) | [`HasCriticalBound.exists_sum_norm_sq_le`](../RWSD/Linear/CenterArray.lean) |
| (85) | [`exists_norm_sum_sub_integral_le`](../RWSD/Linear/LogSum.lean), [`sub_one_mul_integral_logPow`](../RWSD/Linear/LogSum.lean), [`exists_norm_logSum_sub_le`](../RWSD/Linear/LogSum.lean), [`exists_norm_logSum_le`](../RWSD/Linear/LogSum.lean) |
| (86) and (87) | [`tendsto_logSum`](../RWSD/Linear/LogSum.lean), [`tendsto_sum_criticalKernel_mul`](../RWSD/Linear/Critical.lean) |
| (88) | [`criticalMatrix`](../RWSD/Linear/Defs.lean), [`tendsto_critical_covariance`](../RWSD/Linear/Critical.lean) |
| The mixed covariances with the unstable part | [`stableArray_mul_unstableArray`](../RWSD/Linear/CenterArray.lean), [`centerArray_mul_unstableArray`](../RWSD/Linear/CenterArray.lean) |
| (89) and (90) | [`exists_sum_norm_stableArray_sq_le`](../RWSD/Linear/Arrays.lean), [`HasCriticalBound.exists_sum_Ioc_norm_sq_le`](../RWSD/Linear/CenterArray.lean), [`tendsto_mixed_stable_center`](../RWSD/Linear/CenterArray.lean) |
| (91) | [`IsWeightArray.fromRows`](../RWSD/Linear/WeightArray.lean), [`exists_tendstoInDistribution_joint`](../RWSD/Linear/Joint.lean) |
| (92) | [`tendsto_integral_center_sub`](../RWSD/Linear/Series.lean), [`tendstoInMeasure_center_sub`](../RWSD/Linear/Joint.lean) |
| (93) | [`isSumInL2_unstableArray`](../RWSD/Linear/Series.lean), [`tendsto_Phi_sub_natPow_mulVec`](../RWSD/Linear/Series.lean) |
| **Theorem 1.3** | [`exists_tendstoInDistribution_spectral`](../RWSD/Linear/MainTheorem.lean), [`exists_tendstoInDistribution_spectral_complex`](../RWSD/Linear/ComplexBasis.lean) |
| **Theorem 1.2(c)**, the case $R=1$ | [`isCriticalJordanForm_oneBlock`](../RWSD/Linear/CriticalCase.lean), [`exists_tendstoInDistribution_critical`](../RWSD/Linear/CriticalCase.lean), [`exists_tendstoInDistribution_critical_complex`](../RWSD/Linear/CriticalCase.lean) |

## Differences from the manuscript

### Results that the manuscript cites

Four of the results that the manuscript takes from the literature are not available in Mathlib, and we did not assume any of them. The Lean proofs avoid them in the following ways.

* **[Proposition A.1](../paper/main.tex#L2709)** (Raimond and Tarrès, for processes in continuous time) is not used. After the truncation of the noise, which is that of the manuscript, we do not embed the sequence into a process in continuous time. We verify the conditions (i)–(v) for the sequence itself, and show directly that $\mathbb P(D\cap\Gamma\cap\lbrace G_n\to0\rbrace)\le\kappa\mathbb P(D)$ for all $D\in\mathcal F_n$ and all large $n$, with a constant $\kappa\lt1$. The proof uses Cantelli's inequality for the martingales in $\lVert G_n\rVert^2$ and $\lVert G_n\rVert$, and then Lévy's zero–one law.
* **[Theorem D.1](../paper/main.tex#L3022)** (non-explosion) and **[Theorem D.2](../paper/main.tex#L3092)** (Menozzi, Pesce and Zhang: well-posedness and bounds for the transition density) are not used. For the equation (1) we show that the Euler scheme converges to every weak solution. This gives the uniqueness in law and the semigroup. The minorisation condition is proved for the Euler scheme by a change of measure, uniformly in the step size. Weak solutions are obtained from Lemma 2.7 for an Euler scheme with Gaussian noise. They are defined for all times, so that there is no explosion.
* **[Proposition D.4](../paper/main.tex#L3182)** is proved for the equation (1) only, as a part of Lemma 2.2. The Lyapunov function $\lVert x\rVert^2$, the minorisation condition and Harris' theorem (Theorem D.3, which is proved in Lean) are used as in the manuscript.

### Path space

Mathlib does not contain the Skorokhod space $D([0,T],\mathbb R^d)$. We define it in [SkorokhodSpace.lean](../RWSD/Probability/SkorokhodSpace.lean) with Skorokhod's distance, and Lemmas 2.4 and 2.7 are proved for the processes $\bar G^{(n)}$ in this space. The proofs make a detour. We consider the piecewise linear process that agrees with $\bar G^{(n)}$ at the jump times, with values in $C([0,\infty),\mathbb R^d)$. For this process the step from the two conditions of Aldous' criterion to the tightness is proved in Lean and not cited ([`isTightMeasureSet_range_of_oscSet`](../RWSD/Nonlinear/Critical/PathSpace.lean)). The process $\bar G^{(n)}$ is the image of the piecewise linear process under the map [`stepOfPath`](../RWSD/Nonlinear/StepPath.lean), which replaces a path by a step function. As $n\to\infty$ these maps converge, uniformly on compact sets of paths, to the restriction of the path to $[0,T]$ ([`tendsto_stepOfPath`](../RWSD/Nonlinear/StepPath.lean)). The tightness and the weak convergence in $D([0,T],\mathbb R^d)$ follow from this ([`isCompact_image_union_iUnion_image`](../RWSD/Probability/ContinuousConvergence.lean), [`tendstoInDistribution_comp_of_tendsto`](../RWSD/Probability/ContinuousConvergence.lean)).

### Details

* **Condition (i) of Aldous' criterion.** Doob's inequality is used in its weak form, which bounds the probability that the maximum is large instead of its second moment.
* **Lemma 2.7.** The manuscript cites the equivalence of the martingale problem and of weak solutions. In Lean we prove that a solution of the martingale problem is a weak solution. The functions $x\mapsto e^{\mathrm i\langle x,\xi\rangle}$ are used as test functions, which identifies the law of the increments of $Y_t-Y_0-\int_0^tF(Y_s)\mathrm ds$.
* **The density for $d=1$.** The manuscript shows that $p$ solves the stationary equation and concludes by the uniqueness of the stationary distribution. In Lean we start from the stationary distribution $\pi$, show that $\int(F\psi+\frac\Sigma2\psi')\mathrm d\pi=0$ for all smooth $\psi$ with compact support, and conclude with the same differential equation for $p$ that $\pi$ has the density $p$.
* **Lemma 2.9** is proved without the stopping times $\sigma_{m,\varepsilon}$. The terms of the martingale are multiplied by the indicators of the events $\lbrace\lVert G_k\rVert\le mk^\varepsilon\rbrace$.
* **The estimate $\lVert t^A\rVert\le Ct^a$** in Lemma 3.1 is proved with the generalised eigenspaces of $A$, not with the Jordan form (55), which is not available in Mathlib. For the critical part, where the Jordan form is given, (55) is used as in the manuscript.
* **The Lyapunov equations** (70) and the corresponding one in part (b) are derived in the variable $t$, without the substitution $t=e^{-u}$.
* **Theorem 1.1(a).** The conditional covariance matrices converge almost surely to $\Sigma$, and the averages by Cesàro's lemma. The manuscript uses that $\sum_k\lVert\delta_k\rVert\lt\infty$. The Lindeberg condition is proved with the moment of order $p$.
