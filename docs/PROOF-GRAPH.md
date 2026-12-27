# The proof graph of the manuscript

This file is generated from `paper/main.tex` by `scripts/build_proof_graph.py`. An entry records that a proof of a result cites another result or a numbered equation. It describes the text of the manuscript and is not a verification of the proofs.

* 27 numbered results and 122 numbered equations.
* 177 citations of a result, an assumption or an equation in the proofs, each counted once per result.
* Unresolved references: 0.

## Dependencies between the results

| Result | Proof | Uses |
| --- | --- | --- |
| [Theorem 1.1](../paper/main.tex#L206) | [lines 444–623](../paper/main.tex#L444), [lines 1534–1630](../paper/main.tex#L1534), [lines 2224–2260](../paper/main.tex#L2224) | Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.7, Proposition 2.13, Proposition A.2, Corollary B.2 |
| [Theorem 1.2](../paper/main.tex#L242) | [lines 2427–2474](../paper/main.tex#L2427), [lines 2477–2536](../paper/main.tex#L2477), [lines 2541–2692](../paper/main.tex#L2541) | Theorem 1.3, Lemma 3.1, Lemma 3.2 |
| [Theorem 1.3](../paper/main.tex#L291) | [lines 2541–2692](../paper/main.tex#L2541) | Theorem 1.2, Lemma 3.1, Lemma 3.2 |
| [Lemma 2.1](../paper/main.tex#L382) | [lines 389–442](../paper/main.tex#L389) | Proposition C.1 |
| [Lemma 2.2](../paper/main.tex#L649) | [lines 663–700](../paper/main.tex#L663) | Theorem D.1, Theorem D.2, Proposition D.4 |
| [Lemma 2.3](../paper/main.tex#L702) | [lines 705–775](../paper/main.tex#L705) | — |
| [Lemma 2.4](../paper/main.tex#L779) | [lines 785–1020](../paper/main.tex#L785) | Lemma 2.3 |
| [Lemma 2.5](../paper/main.tex#L1022) | [lines 1031–1121](../paper/main.tex#L1031) | Lemma 2.4 |
| [Lemma 2.6](../paper/main.tex#L1135) | [lines 1149–1415](../paper/main.tex#L1149) | Lemma 2.3 |
| [Lemma 2.7](../paper/main.tex#L1420) | [lines 1433–1529](../paper/main.tex#L1433) | Lemma 2.2, Lemma 2.4, Lemma 2.5, Lemma 2.6 |
| [Lemma 2.8](../paper/main.tex#L1669) | [lines 1672–1712](../paper/main.tex#L1672) | Lemma 2.1, Proposition C.1 |
| [Lemma 2.9](../paper/main.tex#L1722) | [lines 1732–1869](../paper/main.tex#L1732) | — |
| [Lemma 2.10](../paper/main.tex#L1873) | [lines 1877–1915](../paper/main.tex#L1877) | Lemma 2.9 |
| [Lemma 2.11](../paper/main.tex#L1918) | [lines 1923–2055](../paper/main.tex#L1923) | Lemma 2.9, Lemma 2.10 |
| [Lemma 2.12](../paper/main.tex#L2059) | [lines 2064–2156](../paper/main.tex#L2064) | Lemma 2.9, Lemma 2.10, Lemma 2.11 |
| [Proposition 2.13](../paper/main.tex#L2159) | [lines 2167–2222](../paper/main.tex#L2167) | Lemma 2.8, Lemma 2.10, Lemma 2.11, Lemma 2.12 |
| [Lemma 3.1](../paper/main.tex#L2272) | [lines 2292–2330](../paper/main.tex#L2292) | — |
| [Lemma 3.2](../paper/main.tex#L2360) | [lines 2373–2412](../paper/main.tex#L2373) | Proposition B.1 |
| [Proposition A.1](../paper/main.tex#L2709) | cited from the literature | — |
| [Proposition A.2](../paper/main.tex#L2761) | [lines 2793–2933](../paper/main.tex#L2793) | Proposition A.1 |
| [Proposition B.1](../paper/main.tex#L2937) | [lines 2951–2963](../paper/main.tex#L2951) | — |
| [Corollary B.2](../paper/main.tex#L2964) | [lines 2978–2981](../paper/main.tex#L2978) | Proposition B.1 |
| [Proposition C.1](../paper/main.tex#L2984) | cited from the literature | — |
| [Theorem D.1](../paper/main.tex#L3022) | cited from the literature | — |
| [Theorem D.2](../paper/main.tex#L3092) | cited from the literature | — |
| [Theorem D.3](../paper/main.tex#L3149) | cited from the literature | — |
| [Proposition D.4](../paper/main.tex#L3182) | [lines 3193–3324](../paper/main.tex#L3193) | Theorem D.1, Theorem D.2, Theorem D.3 |

The use of a numbered equation counts as a use of the result in which it is stated or proved. The equations (1) and (2) are excepted, since they only introduce the stochastic differential equation and the Lyapunov equation in the main theorems. Theorem 1.2(c) and Theorem 1.3 have a common proof, which uses equations from the proofs of the parts (a) and (b) of Theorem 1.2.

## Citations in the proofs

| Proof of | Cites |
| --- | --- |
| Theorem 1.1 | Assumption 1, (1), Lemma 2.1, (8), (9), Lemma 2.2, Lemma 2.3, Lemma 2.7, (38), (40), (41), Proposition 2.13, Proposition A.2, (95), Corollary B.2 |
| Theorem 1.2 | (2), (3), Theorem 1.3, (50), (51), (52), (55), (56), (58), (60), Lemma 3.2, (61), (66), (67), (69), (70), (71), (72), (73), (74), (76), (78), (79), (80), (82), (83), (84), (85), (87), (88), (91), (92), (93) |
| Theorem 1.3 | Theorem 1.2, (3), (50), (51), (52), (55), (58), Lemma 3.2, (61), (67), (69), (70), (71), (72), (74), (76), (78), (79), (80), (82), (83), (84), (85), (87), (88), (91), (92), (93) |
| Lemma 2.1 | (4), (5), (6), Proposition C.1 |
| Lemma 2.2 | (1), (12), (13), Theorem D.1, Theorem D.2, Proposition D.4 |
| Lemma 2.3 | (11) |
| Lemma 2.4 | (11), Lemma 2.3, (14), (16), (17), (18), (19) |
| Lemma 2.5 | Assumption 1, (11), Lemma 2.4, (20), (21), (22) |
| Lemma 2.6 | Assumption 1, (11), Lemma 2.3, (24), (25), (26), (27), (28), (30), (31), (32), (33), (34) |
| Lemma 2.7 | Lemma 2.2, Lemma 2.4, Lemma 2.5, (23), Lemma 2.6, (35), (36), (37) |
| Lemma 2.8 | Lemma 2.1, (42), (43), Proposition C.1 |
| Lemma 2.9 | (40), (41), (44), (45) |
| Lemma 2.10 | Lemma 2.9, (44) |
| Lemma 2.11 | Lemma 2.9, (44), Lemma 2.10, (46), (48) |
| Lemma 2.12 | (44), Lemma 2.10, Lemma 2.11, (49) |
| Proposition 2.13 | Lemma 2.8, Lemma 2.10, Lemma 2.11, Lemma 2.12 |
| Lemma 3.1 | (50), (51), (52), (53), (54), (55) |
| Lemma 3.2 | (56), (62), (64), (65), Proposition B.1 |
| Proposition A.1 | — |
| Proposition A.2 | Proposition A.1, (94), (95), (96), (97), (98), (99), (100), (101), (102), (103), (106), (107) |
| Proposition B.1 | — |
| Corollary B.2 | Proposition B.1 |
| Proposition C.1 | — |
| Theorem D.1 | — |
| Theorem D.2 | — |
| Theorem D.3 | — |
| Proposition D.4 | Theorem D.1, (113), Theorem D.2, (115), Theorem D.3, (119), (121), (122) |

## Labels that are never cited

(7), (10), (15), (29), (47), Lemma 3.1, (110), (112), (114), (116), (117), (118), (120).
