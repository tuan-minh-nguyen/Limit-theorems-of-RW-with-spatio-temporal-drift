# Limit theorems for random walks with spatio-temporal drift

[![Lean verification](https://github.com/tuan-minh-nguyen/Limit-theorems-of-RW-with-spatio-temporal-drift/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Limit-theorems-of-RW-with-spatio-temporal-drift/actions/workflows/verification.yml)
[![Statement check](https://github.com/tuan-minh-nguyen/Limit-theorems-of-RW-with-spatio-temporal-drift/actions/workflows/statements.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Limit-theorems-of-RW-with-spatio-temporal-drift/actions/workflows/statements.yml)

Lean formalisation of Theorems 1.1, 1.2 and 1.3 of the manuscript
*Limit theorems for random walks with spatio-temporal drift* by
Ngo P. N. Ngoc and [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

The verification table follows the manuscript in `paper/main.tex`, added on 27 December 2026.

## Model

Let $X_1,X_2,\dots$ be random vectors in $\mathbb R^d$, not necessarily independent
or identically distributed. Let $S_0=0$ and $S_n=X_1+\cdots+X_n$, and let
$\mathcal F_n=\sigma(X_1,\dots,X_n)$. The walk $(S_n)$ has a conditional drift that
depends on its position and on the time:

```math
\mathbb E\left[X_{n+1}\,\middle|\,\mathcal F_n\right]=\mu(S_n,n),\qquad
\mathbb E\left[X_{n+1}X_{n+1}^\top\,\middle|\,\mathcal F_n\right]=\Sigma+\mathcal E_n,
```

where $\Sigma$ is a positive definite matrix and $\mathbb E\lVert\mathcal E_n\rVert\to0$.

**Assumption 1.** We have $\mathbb E[X_1]=0$, and $\sup_{n\ge1}\mathbb E\lVert X_n\rVert^p\lt\infty$ for some $p\gt2$.

**Assumption 2** (nonlinear drift). Let $0\lt\alpha\le\beta\le1$. For every $n\ge1$,

```math
\mu(s,n)=\frac{H(s)}{n^\beta},\qquad H(s)=\|s\|^{\alpha-1}s,\quad H(0)=0,\qquad\text{and}\quad\mathcal E_n=0.
```

**Assumption 3** (linear drift). For every $n\ge1$ we have $\mu(s,n)=\frac1nAs$, where the
real parts of the eigenvalues of the matrix $A$ belong to $(0,1)$, and $\mathcal E_n$ is
$\mathcal F_n$-measurable. We write $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ for the
smallest and the largest real part of the eigenvalues, and $n^A=\exp(A\log n)$.

## Theorem 1.1 — Nonlinear drift

Suppose that Assumptions 1 and 2 hold.

**(a) Above the critical line.** If $\alpha\lt2\beta-1$, then $S_n/\sqrt n$ converges in distribution to $\mathcal N(0,\Sigma)$.

**(b) On the critical line.** If $0\lt\alpha\lt1$ and $\beta=\frac{\alpha+1}2$, then $S_n/\sqrt n$ converges in distribution to the unique stationary distribution of the stochastic differential equation

```math
\mathrm dX_t=\left(-\tfrac12X_t+H(X_t)\right)\mathrm dt+\Sigma^{1/2}\,\mathrm dB_t.
```

For $d=1$ this distribution has the density

```math
p(x)=C\exp\left(-\Sigma^{-1}\left(\frac{x^2}2-\frac2{\alpha+1}|x|^{\alpha+1}\right)\right).
```

**(c) Under the critical line.** If $\beta\lt1$ and $2\beta-1\lt\alpha$, then

```math
n^{-\gamma}\|S_n\|\to r=\gamma^{-1/(1-\alpha)}\quad\text{almost surely, where}\quad\gamma=\frac{1-\beta}{1-\alpha}.
```

In other words, the distance between $n^{-\gamma}S_n$ and the sphere of radius $r$ tends to zero.

## Theorem 1.2 — Linear drift

Suppose that Assumptions 1 and 3 hold, and consider the Lyapunov equation

```math
\left(\tfrac12I_d-A\right)\Xi+\Xi\left(\tfrac12I_d-A^\top\right)=\Sigma.
```

**(a) Subcritical case.** If $\lambda_{\max}(A)\lt\frac12$, then $S_n/\sqrt n$ converges in distribution to $\mathcal N(0,\Xi)$, where $\Xi$ is the unique solution of the Lyapunov equation.

**(b) Supercritical case.** If $\lambda_{\min}(A)\gt\frac12$, then there is a non-degenerate random vector $W$ such that $n^{-A}S_n\to W$ almost surely and in $L^2$, and $(S_n-n^AW)/\sqrt n$ converges in distribution to $\mathcal N(0,-\Xi)$, where $\Xi$ is the unique solution of the Lyapunov equation.

**(c) Critical case.** Let $A=Q(\lambda I_d+N)Q^{-1}$, where $\lambda$ has the real part $\frac12$ and $N$ has ones on the superdiagonal and zeros elsewhere, and let $D_n=Q\mathrm{diag}((\log n)^{d-1/2},\dots,(\log n)^{3/2},(\log n)^{1/2})Q^{-1}$. Then

```math
D_n^{-1}n^{-A}S_n\xrightarrow{d}\mathcal N(0,Q\mathcal VQ^*),\qquad
\mathcal V_{i,j}=\frac{(-1)^{i+j}}{(d-i)!\,(d-j)!\,(2d-i-j+1)}\left(Q^{-1}\Sigma(Q^{-1})^*\right)_{d,d}.
```

Here $Q^\ast$ is the conjugate transpose of $Q$. If the matrices $D_n$ are not real, then the limit is a law on $\mathbb C^d$; see [docs/STATEMENT.md](docs/STATEMENT.md#readings).

In parts (a) and (b) the solution of the Lyapunov equation is given by $\mathrm{vec}(\Xi)=(I_d\otimes B+B\otimes I_d)^{-1}\mathrm{vec}(\Sigma)$ with $B=\frac12I_d-A$, where $\mathrm{vec}$ stacks the columns of a matrix.

## Theorem 1.3 — Joint convergence on the invariant subspaces

Suppose that Assumptions 1 and 3 hold. Let $E_s$, $E_c$ and $E_u$ be the sums of the real generalised eigenspaces of $A$ for the eigenvalues with real part less than, equal to and greater than $\frac12$. Let $P_s$, $P_c$, $P_u$ be the projections of the decomposition $\mathbb R^d=E_s\oplus E_c\oplus E_u$, and let $A_s$, $A_c$, $A_u$ be the restrictions of $A$. The restriction $A_c$ has the Jordan decomposition $A_c=QJ_cQ^{-1}$ with blocks of the sizes $m_1,\dots,m_R$, and

```math
D_n=Q\bigoplus_{r=1}^R\mathrm{diag}\left((\log n)^{m_r-\frac12},\dots,(\log n)^{\frac32},(\log n)^{\frac12}\right)Q^{-1}.
```

Then $n^{-A}P_uS_n$ converges almost surely to a random vector $W_u$, and

```math
\left(\frac{P_sS_n}{\sqrt n},\;D_n^{-1}n^{-A_c}P_cS_n,\;\frac{P_uS_n-n^{A_u}W_u}{\sqrt n}\right)\xrightarrow{d}\mathcal N\left(0,\begin{pmatrix}\Xi_s&0&0\\0&\Xi_c&0\\0&0&\Xi_u\end{pmatrix}\right).
```

The matrices $\Xi_s$ and $\Xi_u$ are the unique solutions of the Lyapunov equations on $E_s$ and $E_u$, and $\Xi_c=Q\mathcal VQ^{\ast}$ is given by a formula like that in Theorem 1.2(c) for each pair of blocks with the same eigenvalue; see [the manuscript](paper/main.tex#L291). The vectors and the matrices are written in the coordinates of orthonormal bases of $E_s$, $E_c$ and $E_u$.

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

Theorems 1.1, 1.2 and 1.3 are formalised in full, together with the lemmas and
propositions that the manuscript proves for them; Proposition D.4 is proved only for the
equation in Theorem 1.1(b). The Lean proofs follow the arguments of the manuscript, apart from
the [differences](docs/PROOF.md#differences-from-the-manuscript) that are listed in
docs/PROOF.md. The main ones concern results that the manuscript cites from the literature.
[docs/PROOF.md](docs/PROOF.md) also lists the Lean declarations for the individual steps and for
the numbered equations in the proofs that are formalised.

The library contains no `sorry`, project-defined axioms or `native_decide`.

For the exact theorems and their comparison with the manuscript, see
[docs/STATEMENT.md](docs/STATEMENT.md). The [proof graph](docs/PROOF-GRAPH.md)
records textual dependencies in the manuscript, not verification of the proofs.

### Verification status

**Formalised** denotes a verified Lean proof. The correspondence between the manuscript and Lean is an agent review, not a machine check of the manuscript prose.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1(a) · Above the critical line](paper/main.tex#L206) | **Formalised**. [Theorem](RWSD/Nonlinear/AboveCritical.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.1(b) · On the critical line](paper/main.tex#L206) | **Formalised**. [Theorem](RWSD/Nonlinear/OnCritical.lean) · [Density for d = 1](RWSD/SDE/StationaryDensity.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.1(c) · Under the critical line](paper/main.tex#L206) | **Formalised**. [Theorem](RWSD/Nonlinear/BelowCritical.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.2(a) · Subcritical case](paper/main.tex#L242) | **Formalised**. [Theorem](RWSD/Linear/Subcritical.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.2(b) · Supercritical case](paper/main.tex#L242) | **Formalised**. [Theorem](RWSD/Linear/Supercritical.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.2(c) · Critical case](paper/main.tex#L242) | **Formalised**. [Theorem](RWSD/Linear/CriticalCase.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.3 · Joint convergence](paper/main.tex#L291) | **Formalised**. [Theorem for real matrices D](RWSD/Linear/MainTheorem.lean) · [General case](RWSD/Linear/ComplexBasis.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Section 1.1 · The walk and the assumptions](paper/main.tex#L163) | **Formalised**. [Definitions](RWSD/Model.lean) · [Martingale differences](RWSD/Noise.lean) · [Characterisations of the definitions](StatementCheck/Definitions.lean) · [Examples](StatementCheck/Examples.lean) |
| [Lemma 2.1 · Growth above the critical line](paper/main.tex#L382) | **Formalised**. [Lemma and proof](RWSD/Nonlinear/Growth.lean) |
| [Lemma 2.2 · The limiting equation](paper/main.tex#L649) | **Formalised**. [Lemma](RWSD/Nonlinear/LimitEquation.lean) · [Convergence of the Euler scheme](RWSD/SDE/EulerConvergence.lean) · [Semigroup](RWSD/SDE/Semigroup.lean) · [Dynkin's formula and the drift condition](RWSD/SDE/Dynkin.lean) · [Minorisation condition](RWSD/SDE/EulerMinorisation.lean) · [Exponential ergodicity](RWSD/SDE/Ergodicity.lean) |
| [Lemma 2.3 · Second moments](paper/main.tex#L702) | **Formalised**. [Lemma and proof](RWSD/Nonlinear/CriticalWalk.lean) |
| [Lemma 2.4 · Tightness](paper/main.tex#L779) | **Formalised**. [Condition (i)](RWSD/Nonlinear/Critical/CompactContainment.lean) · [Condition (ii)](RWSD/Nonlinear/Critical/Aldous.lean) · [Modulus of continuity](RWSD/Nonlinear/Critical/Modulus.lean) · [Interpolated paths](RWSD/Nonlinear/Critical/Tightness.lean) · [Skorokhod space](RWSD/Probability/SkorokhodSpace.lean) · [Lemma](RWSD/Nonlinear/StepPath.lean) |
| [Lemma 2.5 · Small jumps](paper/main.tex#L1022) | **Formalised**. [Lemma and proof](RWSD/Nonlinear/Critical/SmallJumps.lean) |
| [Lemma 2.6 · Convergence of the generators](paper/main.tex#L1135) | **Formalised**. [One step](RWSD/Nonlinear/Critical/OneStep.lean) · [Lemma](RWSD/Nonlinear/Critical/Generator.lean) |
| [Lemma 2.7 · Diffusion approximation](paper/main.tex#L1420) | **Formalised**. [Martingale problem](RWSD/Nonlinear/Critical/MartingaleProblem.lean) · [Weak solutions](RWSD/Nonlinear/Critical/WeakSolution.lean) · [Interpolated paths](RWSD/Nonlinear/PathConvergence.lean) · [Lemma](RWSD/Nonlinear/StepPath.lean) |
| [Lemma 2.8 · Growth under the critical line](paper/main.tex#L1669) | **Formalised**. [Lemma and proof](RWSD/Nonlinear/Growth.lean) |
| [Lemmas 2.9 and 2.10 · Recursion for the squared norm](paper/main.tex#L1722) | **Formalised**. [Rescaled walk](RWSD/Nonlinear/Rescaled.lean) · [Lemmas and proofs](RWSD/Nonlinear/LimitPoints.lean) |
| [Lemmas 2.11 and 2.12 · Exits from intervals and limit points](paper/main.tex#L1918) | **Formalised**. [Lemmas and proofs](RWSD/Nonlinear/Excursion.lean) |
| [Proposition 2.13 · Convergence of the norm](paper/main.tex#L2159) | **Formalised**. [Proposition and proof](RWSD/Nonlinear/LimitPoints.lean) |
| [Lemma 3.1 · The products Φ(n)](paper/main.tex#L2272) | **Formalised**. [Logarithm of a matrix](RWSD/Linear/Logarithm.lean) · [Powers of a matrix](RWSD/Linear/Spectrum.lean) · [Lemma](RWSD/Linear/Product.lean) |
| [Lemma 3.2 · Weighted sums of martingale differences](paper/main.tex#L2360) | **Formalised**. [Finite sums](RWSD/Probability/WeightedArray.lean) · [Lemma](RWSD/Probability/WeightedSeries.lean) |
| [Section 3.1 · Proof of Theorem 1.2(a)](paper/main.tex#L2426) | **Formalised**. [Covariance sums](RWSD/Linear/CovarianceIntegral.lean) · [Limit of the covariances](RWSD/Linear/SubcriticalCovariance.lean) · [Lyapunov equation](RWSD/Linear/Lyapunov.lean) |
| [Section 3.2 · Proof of Theorem 1.2(b)](paper/main.tex#L2476) | **Formalised**. [Martingale limit](RWSD/Linear/Series.lean) · [Non-degeneracy](RWSD/Linear/NonDegenerate.lean) · [Limit of the covariances](RWSD/Linear/SupercriticalCovariance.lean) |
| [Section 3.3 · Proofs of Theorems 1.2(c) and 1.3](paper/main.tex#L2538) | **Formalised**. [Spectral decomposition](RWSD/Linear/Decomposition.lean) · [Logarithmic sums](RWSD/Linear/LogSum.lean) · [Critical covariances](RWSD/Linear/Critical.lean) · [Mixed covariances](RWSD/Linear/CenterArray.lean) · [Joint convergence](RWSD/Linear/Joint.lean) |
| [Proposition A.2 · Non-convergence](paper/main.tex#L2761) | **Formalised**. [Truncation](RWSD/NonConvergence/Truncation.lean) · [Two phases](RWSD/NonConvergence/Phases.lean) · [Proposition](RWSD/NonConvergence/Main.lean) |
| [Proposition B.1 and Corollary B.2 · Martingale central limit theorems](paper/main.tex#L2937) | **Formalised**. [Real-valued arrays](RWSD/Probability/ScalarCLT.lean) · [Proposition B.1](RWSD/Probability/MultivariateCLT.lean) · [Corollary B.2](RWSD/Probability/NormalizedCLT.lean) |
| [Proposition D.4 · Exponential ergodicity](paper/main.tex#L3182) | **Formalised** for the equation in Theorem 1.1(b), as a part of Lemma 2.2. [Ergodicity.lean](RWSD/SDE/Ergodicity.lean) |

### External inputs

There are none: no theorem from the literature is assumed in Lean. The results that the manuscript cites are treated as follows.

| Result cited in the manuscript | Lean status |
| --- | --- |
| Raimond and Tarrès, *Non-convergence to unstable equilibriums for continuous-time and discrete-time stochastic processes*, 2023, Theorem 2.1.1 ([Proposition A.1](paper/main.tex#L2709)) | **Not used**. Proposition A.2 is proved in discrete time, without the embedding into continuous time: [KeyEstimate.lean](RWSD/NonConvergence/KeyEstimate.lean). |
| Menozzi, Pesce and Zhang, *Density and gradient estimates for non degenerate Brownian SDEs with unbounded measurable drift*, 2021 ([Theorem D.2](paper/main.tex#L3092)), and Meyn and Tweedie, *Stability of Markovian processes III*, 1993 ([Theorem D.1](paper/main.tex#L3022)) | **Not used**. For the equation in Theorem 1.1(b) the uniqueness in law and the minorisation condition are proved with the Euler scheme: [EulerConvergence.lean](RWSD/SDE/EulerConvergence.lean), [EulerMinorisation.lean](RWSD/SDE/EulerMinorisation.lean). |
| Hairer and Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*, 2011 ([Theorem D.3](paper/main.tex#L3149)) | **Formalised**. [Harris.lean](RWSD/SDE/Harris.lean) |
| Robbins and Siegmund, *A convergence theorem for non negative almost supermartingales and some applications*, 1971 ([Proposition C.1](paper/main.tex#L2984)) | **Formalised**. [RobbinsSiegmund.lean](RWSD/Probability/RobbinsSiegmund.lean) |
| Hall and Heyde, *Martingale limit theory and its application*, 1980, Corollary 3.1 ([proof of Proposition B.1](paper/main.tex#L2951)) | **Formalised**. [ScalarCLT.lean](RWSD/Probability/ScalarCLT.lean), adapted from a formalisation by Rémy Degenne; see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). |
| Aldous, *Stopping times and tightness*, 1978, and Billingsley, *Convergence of probability measures*, 1999, Theorems 13.4 and 16.10 ([proof of Lemma 2.4](paper/main.tex#L785), [proof of Lemma 2.7](paper/main.tex#L1433)) | **Not used**. The tightness is proved directly from condition (ii) of Aldous' criterion and Lemmas 2.3 and 2.5, first for the piecewise linear interpolation of the walk: [Modulus.lean](RWSD/Nonlinear/Critical/Modulus.lean), [PathSpace.lean](RWSD/Nonlinear/Critical/PathSpace.lean). The tightness in the Skorokhod space is deduced from this in [StepPath.lean](RWSD/Nonlinear/StepPath.lean); see [docs/PROOF.md](docs/PROOF.md#path-space). |
| Billingsley, 1999, Theorems 2.1 and 2.7, the portmanteau theorem and the continuous mapping theorem ([proof of Theorem 1.1(b)](paper/main.tex#L1534)) | The first one is **in Mathlib**, and the second one is **formalised**. [ContinuousConvergence.lean](RWSD/Probability/ContinuousConvergence.lean) |
| Ethier and Kurtz, *Markov processes*, 1986, on the martingale problem ([proof of Lemma 2.7](paper/main.tex#L1433)) | **Formalised** for the equation in Theorem 1.1(b) and for solutions with bounded second moments. [WeakSolution.lean](RWSD/Nonlinear/Critical/WeakSolution.lean) |

### What the badges report

| Badge | Confirmed by the workflow | Not confirmed |
| --- | --- | --- |
| [Lean verification](.github/workflows/verification.yml) | From a fresh checkout, Lean accepts every proof in the repository in two passes, and the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. | That the theorems say the same as the manuscript. The compiled files of Mathlib are downloaded and not checked again. |
| [Statement check](.github/workflows/statements.yml) | The theorems and lemmas, written out in terms of Mathlib in [StatementCheck](StatementCheck/Theorems.lean), follow from the library. The passages of the manuscript, the text of these statements and the meaning that Lean gives to them are the ones that were compared in [docs/STATEMENT.md](docs/STATEMENT.md). | The comparison itself. It was made by AI agents, as described [here](docs/STATEMENT.md#how-the-comparison-was-made), and can be repeated by reading the two texts. |

The second badge fails if one of the recorded passages of the manuscript or one of the restatements
is changed. It presupposes the first one, which covers the proofs of the library.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
bash scripts/check_all.sh
bash scripts/check_statements.sh
```

```text
scripts/check_all.sh
  lake build --wfail                    both libraries, with warnings as errors
  scripts/check_sources.py              search for placeholders, options, attributes and new syntax
  scripts/check_library_root.py         every module is reachable from the roots
  scripts/axioms.lean                   an axiom scan over the whole repository
  leanchecker                           a second pass of the kernel over all compiled proofs
  scripts/build_proof_graph.py          the proof graph against the manuscript
  scripts/check_doc_links.py            links to files and to lines of the manuscript
  scripts/check_markdown_math.py        formulas in the documents
  scripts/check_declarations.py         the declarations named in the documents exist

scripts/check_statements.sh
  lake build --wfail StatementCheck     the restatements, with warnings as errors
  scripts/check_sources.py              as above
  scripts/statement_check.lean          the restatements use Mathlib only and follow from the library
  leanchecker                           a second pass of the kernel over the restatements
  scripts/check_statements.py           the compared texts and their meaning are unchanged
  scripts/print_statements.lean         the statements as Lean understands them, for the last check
```

The axiom scan is the gate against an unnoticed `sorry`: it imports the library
in a fresh process, follows all constants that occur in the proofs, and fails if
it meets an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Both workflows run on pushes and pull requests to `main` and can be started manually.

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript: `main.tex`, `refs.bib` and `main.pdf` |
| `RWSD/` | the Lean library: the model, and the proofs for the nonlinear drift in `Nonlinear/` and for the linear drift in `Linear/`; `Probability/` contains the martingale theorems, `SDE/` the stochastic differential equation, and `NonConvergence/` Proposition A.2 |
| `StatementCheck/` | the statements of the manuscript in terms of Mathlib, characterisations of the definitions, and examples that satisfy the assumptions |
| `docs/` | the statements and their comparison, the correspondence of the proofs, and the proof graph |
| `scripts/` | the checks |

## Licence

Apache-2.0; see [LICENSE](LICENSE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
