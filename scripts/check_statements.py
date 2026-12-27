#!/usr/bin/env python3
"""Check that the statements that were compared have not changed.

`docs/statements.json` contains, for every assumption, definition, lemma and
theorem of the paper that was compared with Lean, its LaTeX text in
`paper/main.tex` with the line numbers, and the text of the Lean restatements in
`StatementCheck/`, together with the imports and the opened namespaces on which
the notation of these restatements depends.  This script fails if one of these
texts is different now, because the comparison recorded in `docs/STATEMENT.md`
then no longer applies.
It also checks that the Lean code quoted in `docs/STATEMENT.md` is that of the
library.  It does not compare the mathematics.

    python3 scripts/check_statements.py             # compare with the current files
    python3 scripts/check_statements.py --record    # after a new comparison
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
RECORD = ROOT / "docs" / "statements.json"
DOCUMENT = ROOT / "docs" / "STATEMENT.md"
THEOREMS = "StatementCheck/Theorems.lean"
LEMMAS = "StatementCheck/Lemmas.lean"

# Definitions: name, the first line, and the last line (the first one after the first line).
PASSAGES: dict[str, tuple[str, str]] = {
    "The walk, its conditional drift and its conditional covariance matrix":
        (r"^Let \$\(X_n\)_\{n\\ge1\}\$ be a sequence of random variables", r"\\to 0\.|\]= 0\.\$$"),
    "The matrices $n^B$ and $Q^*$": (r"^ For \$n>0\$, we define \$n\^\{B\}", r"complex conjugate"),
    "The formula for the solution of the Lyapunov equation":
        (r"^In parts~\(a\) and~\(b\), the solution", r"stacking the columns"),
    "The subspaces $E_s$, $E_c$, $E_u$, the projections and the matrices $D_n$":
        (r"^When \$A\$ is any \$d\\times d\$ matrix", r"\\bigr\)Q\^\{-1\}\."),
    "The rescaled walk on the critical line":
        (r"^Recall that \$\\beta=\(\\alpha\+1\)/2\$\. Define \$G_n", r"^we obtain$"),
    "The generator (23)": (r"^\\mathcal\{L\}\\varphi\(x\)|\\label\{L\.df\}", r"C_c\^2"),
    "The rescaled walk under the critical line":
        (r"^Let \$\\gamma = \(1-\\beta\)/\(1-\\alpha\)\$", r"^Set \$G_n=n\^\{-\\gamma\} S_n\$"),
    "The localisation, $V_n$ and $h$": (r"^Fix a sufficiently small \$\\eps", r"h\(v\):="),
    "The products $\\Phi(n)$":
        (r"^Recall that \$A\$ is a \$d\\times d\$ matrix such that", r"\\left\(I_d\+\\frac Aj"),
    "The martingale differences $(U_k)$ in Section 3":
        (r"^We define \$U_1:=X_1\$ and \$U_\{n\+1\}:=X_\{n\+1\}-AS_n/n", r"^\\rightarrow0\\quad"),
}

# The restatements of definitions.
RESTATED_PASSAGES = {
    "The formula for the solution of the Lyapunov equation": [(THEOREMS, "vec_lyapunov_solution")],
}

# Assumptions and results: name, label, and the restatements.
RESULTS: list[tuple[str, str, list[tuple[str, str]]]] = [
    ("Assumption 1", "assump", []),
    ("Assumption 2", "assump.nonlinear", []),
    ("Theorem 1.1", "thm.nonlinear",
     [(THEOREMS, "theorem_1_1_a"), (THEOREMS, "theorem_1_1_b"),
      (THEOREMS, "theorem_1_1_b_density"), (THEOREMS, "theorem_1_1_c")]),
    ("Assumption 3", "assump2", []),
    ("Theorem 1.2", "thm.1",
     [(THEOREMS, "theorem_1_2_a"), (THEOREMS, "theorem_1_2_b"), (THEOREMS, "theorem_1_2_c"),
      (THEOREMS, "theorem_1_2_c_real")]),
    ("Theorem 1.3", "thm.2", [(THEOREMS, "theorem_1_3"), (THEOREMS, "theorem_1_3_real")]),
    ("Lemma 2.1", "Sb.lem", [(LEMMAS, "lemma_2_1")]),
    ("Lemma 2.2", "sde.unique_solution", [(LEMMAS, "lemma_2_2")]),
    ("Lemma 2.3", "lem:tightness", [(LEMMAS, "lemma_2_3")]),
    ("Lemma 2.4", "Aldous.tightness",
     [(LEMMAS, "lemma_2_4"), (LEMMAS, "lemma_2_4_conditions")]),
    ("Lemma 2.5", "lem:critical_line_small_jumps", [(LEMMAS, "lemma_2_5")]),
    ("Lemma 2.6", "lem:critical_line_generator", [(LEMMAS, "lemma_2_6")]),
    ("Lemma 2.7", "lem:critical_line_finite_horizon", [(LEMMAS, "lemma_2_7")]),
    ("Lemma 2.8", "lem:S.bound", [(LEMMAS, "lemma_2_8")]),
    ("Lemma 2.9", "prop:pathwise_recursion", [(LEMMAS, "lemma_2_9")]),
    ("Lemma 2.10", "lem:small_jumps", [(LEMMAS, "lemma_2_10")]),
    ("Lemma 2.11", "lem:one_sided_exit", [(LEMMAS, "lemma_2_11")]),
    ("Lemma 2.12", "prop:limit_points", [(LEMMAS, "lemma_2_12")]),
    ("Proposition 2.13", "lem:dist", [(LEMMAS, "proposition_2_13")]),
    ("Lemma 3.1", "lem:product", [(LEMMAS, "lemma_3_1")]),
    ("Lemma 3.2", "lem:weighted-array", [(LEMMAS, "lemma_3_2")]),
    ("Proposition A.2", "lem:discrete_antitrap_from_CT", [(LEMMAS, "proposition_A_2")]),
    ("Proposition B.1", "thm.mtg", [(LEMMAS, "proposition_B_1")]),
    ("Corollary B.2", "thm.mtg2", [(LEMMAS, "corollary_B_2")]),
    ("Proposition C.1", "RS.thm", [(LEMMAS, "proposition_C_1")]),
    ("Theorem D.3", "thm:Ber2021", [(LEMMAS, "theorem_D_3")]),
]


def passage(lines: list[str], start: int, end: int) -> dict:
    return {"file": "paper/main.tex", "first_line": start + 1, "last_line": end + 1,
            "text": "\n".join(lines[start:end + 1])}


def extract_passage(lines: list[str], first: str, last: str, name: str) -> dict:
    """The lines from the only match of `first` to the next match of `last`."""
    starts = [i for i, line in enumerate(lines) if re.search(first, line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {name}: {len(starts)} places in paper/main.tex "
                         "look like this passage, expected exactly one")
    end = next((i for i in range(starts[0] + 1, len(lines)) if re.search(last, lines[i])), None)
    if end is None:
        raise SystemExit(f"statement-check: {name}: the end of the passage was not found")
    return passage(lines, starts[0], end)


def extract_result(lines: list[str], label: str, name: str) -> dict:
    """The environment that contains the label."""
    places = [i for i, line in enumerate(lines) if f"\\label{{{label}}}" in line]
    if len(places) != 1:
        raise SystemExit(f"statement-check: {name}: the label {label} occurs {len(places)} times")
    kind = name.split()[0].lower()
    start = next(i for i in range(places[0], -1, -1) if f"\\begin{{{kind}}}" in lines[i])
    end = next(i for i in range(places[0], len(lines)) if f"\\end{{{kind}}}" in lines[i])
    return passage(lines, start, end)


def extract_lean(path: str, theorem: str) -> dict:
    """The statement of a theorem: from the keyword to the `:=` before its proof."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    starts = [i for i, line in enumerate(lines) if re.match(rf"theorem {theorem}(\s|$)", line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {path}: {len(starts)} theorems named {theorem}")
    end = next(i for i in range(starts[0], len(lines)) if lines[i].endswith(":= by"))
    return {"file": path, "theorem": theorem, "text": "\n".join(lines[starts[0]:end + 1])}


def context(path: str) -> str:
    """The commands of a file that determine the meaning of the names and of the notation."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    command = re.compile(r"(public |meta |all )*"
                         r"(import|open|variable|universe|namespace|set_option)\b")
    out = []
    for i, line in enumerate(lines):
        if command.match(line):
            end = next((j for j in range(i + 1, len(lines)) if not lines[j].startswith(" ")),
                       len(lines))
            out += lines[i:end]
    return "\n".join(out)


def current() -> list[dict]:
    lines = TEX.read_text(encoding="utf-8").split("\n")
    items = [{"name": name, "paper": extract_passage(lines, first, last, name),
              "lean": [extract_lean(*lean) for lean in RESTATED_PASSAGES.get(name, [])]}
             for name, (first, last) in PASSAGES.items()]
    items += [{"name": name, "paper": extract_result(lines, label, name),
               "lean": [extract_lean(*lean) for lean in restatements]}
              for name, label, restatements in RESULTS]
    return sorted(items, key=lambda item: item["paper"]["first_line"])


def normalise(text: str) -> str:
    return " ".join(text.split())


def quoted_declarations() -> tuple[int, list[str]]:
    """Compare the Lean code in the document with the sources of the library."""
    library = normalise("\n".join(path.read_text(encoding="utf-8") for path in
                                  sorted((ROOT / "RWSD").rglob("*.lean"))))
    blocks = re.findall(r"^```lean\n(.*?)^```", DOCUMENT.read_text(encoding="utf-8"), re.S | re.M)
    quoted = [code for block in blocks for code in block.strip().split("\n\n")]
    changed = [code.split("\n")[0] for code in quoted if normalise(code) not in library]
    return len(quoted), [f"docs/STATEMENT.md quotes Lean code that is not in the library: {line}"
                         for line in changed]


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true",
                        help="store the current texts; only after a new comparison")
    args = parser.parse_args()
    items = current()
    contexts = {path: context(path) for path in (THEOREMS, LEMMAS)}
    if args.record:
        RECORD.write_text(json.dumps({"context": contexts, "statements": items}, indent=2,
                                     ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"recorded {len(items)} passages in {RECORD.relative_to(ROOT)}")
        return 0

    record = json.loads(RECORD.read_text(encoding="utf-8"))
    recorded = record["statements"]
    failures = []
    for path, text in contexts.items():
        if normalise(record["context"].get(path, "")) != normalise(text):
            failures.append(f"{path}: the imports or the opened namespaces have changed since the "
                            "comparison")
    if [item["name"] for item in recorded] != [item["name"] for item in items]:
        failures.append("the list of statements is different from the recorded one")
    for old, new in zip(recorded, items):
        name = new["name"]
        if normalise(old["paper"]["text"]) != normalise(new["paper"]["text"]):
            failures.append(f"{name}: the text in paper/main.tex has changed since the comparison")
        elif (old["paper"]["first_line"], old["paper"]["last_line"]) != (
                new["paper"]["first_line"], new["paper"]["last_line"]):
            failures.append(f"{name}: the text is unchanged but has moved to lines "
                            f"{new['paper']['first_line']}-{new['paper']['last_line']}; update the "
                            "links and run this script with --record")
        if [lean["theorem"] for lean in old["lean"]] != [lean["theorem"] for lean in new["lean"]]:
            failures.append(f"{name}: a Lean restatement was added or removed")
            continue
        for old_lean, new_lean in zip(old["lean"], new["lean"]):
            if normalise(old_lean["text"]) != normalise(new_lean["text"]):
                failures.append(f"{name}: the Lean restatement {new_lean['theorem']} has changed "
                                "since the comparison")
    quoted, changed = quoted_declarations()
    failures += changed
    if quoted == 0:
        failures.append("docs/STATEMENT.md quotes no Lean code")
    if failures:
        for failure in failures:
            print(f"statement-check: {failure}", file=sys.stderr)
        print("Compare the statements again, update docs/STATEMENT.md, and record the new texts "
              "with --record.", file=sys.stderr)
        return 1
    restated = sum(len(item["lean"]) for item in items)
    print(f"STATEMENT TEXTS OK ({len(items)} passages of the paper and {restated} Lean "
          f"restatements are those that were compared, {quoted} quoted declarations are current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
