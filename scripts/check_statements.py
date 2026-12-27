#!/usr/bin/env python3
"""Check that the statements that were compared have not changed.

`docs/statements.json` is a record of the texts to which the comparison in
`docs/STATEMENT.md` applies.  It contains

* for every assumption, definition, lemma and theorem of the paper that was
  compared with Lean, its LaTeX text in `paper/main.tex` and the line numbers;
* the text of the Lean restatements in `StatementCheck/`, and the imports, the
  opened namespaces and the variables of these files;
* for every restatement the SHA-256 digest of the statement after elaboration,
  that is, of the expression that Lean computes from the text (printed by
  `scripts/print_statements.lean`), and the versions of Lean and Mathlib.

The script fails if one of these is different now, because the comparison then
no longer applies.  It also checks that the Lean code quoted in
`docs/STATEMENT.md` consists of complete statements and definitions of the
library.  It does not compare the mathematics.  Build `StatementCheck` first.

    python3 scripts/check_statements.py             # compare with the current files
    python3 scripts/check_statements.py --record    # after a new comparison
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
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
    "The numbers $\\lambda_{\\max}(A)$ and $\\lambda_{\\min}(A)$":
        (r"^We next consider the linear case", r"largest and smallest real parts"),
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
    end = next((i for i in range(starts[0], len(lines)) if re.search(last, lines[i])), None)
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


def without_comments(text: str) -> str:
    """Replace the comments by spaces. Block comments can be nested."""
    out: list[str] = []
    depth = 0
    for match in re.finditer(r"/-|-/|--[^\n]*|\n|.", text):
        token = match.group(0)
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif not depth and not token.startswith("--"):
            out.append(token)
            continue
        out.append("\n" if token == "\n" else " " * len(token))
    return "".join(out)


def extract_lean(path: str, theorem: str) -> dict:
    """The statement of a theorem: from the keyword to the `:=` before its proof."""
    text = (ROOT / path).read_text(encoding="utf-8")
    lines, code = text.split("\n"), without_comments(text).split("\n")
    starts = [i for i, line in enumerate(code)
              if re.search(rf"\b(?:theorem|lemma|def|abbrev|instance)\s+(?:\S+\.)?{theorem}(?!\S)",
                           line)]
    if len(starts) != 1 or not code[starts[0]].startswith(f"theorem {theorem}"):
        raise SystemExit(f"statement-check: {path}: there is not exactly one line "
                         f"`theorem {theorem}`")
    end = next(i for i in range(starts[0], len(lines)) if code[i].endswith(":= by"))
    return {"file": path, "theorem": theorem, "text": "\n".join(lines[starts[0]:end + 1])}


def context(path: str) -> str:
    """The commands of a file that determine the meaning of the names and of the notation."""
    lines = without_comments((ROOT / path).read_text(encoding="utf-8")).split("\n")
    command = re.compile(r"(?:public |meta |all )*(?:import|open|variable|universe|namespace|"
                         r"section|end|include|omit|set_option|local|scoped)\b")
    out = []
    for i, line in enumerate(lines):
        if command.match(line):
            end = next((j for j in range(i + 1, len(lines)) if not lines[j].startswith(" ")),
                       len(lines))
            out += [part.rstrip() for part in lines[i:end] if part.strip()]
    return "\n".join(out)


def versions() -> dict[str, str]:
    """The versions of Lean and of the libraries."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    return {"lean": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            **{package["name"]: package["rev"] for package in manifest["packages"]}}


def elaborated_statements() -> dict[str, str]:
    """The digests of the statements after elaboration by Lean."""
    run = subprocess.run(["lake", "env", "lean", "scripts/print_statements.lean"], cwd=ROOT,
                         capture_output=True, text=True, encoding="utf-8", check=False)
    if run.returncode != 0:
        raise SystemExit("statement-check: scripts/print_statements.lean failed:\n"
                         + run.stdout[-2000:] + run.stderr[-2000:])
    digests = {}
    for line in run.stdout.splitlines():
        if line.startswith("statement StatementCheck."):
            _, name, code = line.split(" ", 2)
            digests[name.removeprefix("StatementCheck.")] = \
                hashlib.sha256(code.encode("utf-8")).hexdigest()
    return digests


def current() -> list[dict]:
    lines = TEX.read_text(encoding="utf-8").split("\n")
    items = [{"name": name, "paper": extract_passage(lines, first, last, name),
              "lean": [extract_lean(*lean) for lean in RESTATED_PASSAGES.get(name, [])]}
             for name, (first, last) in PASSAGES.items()]
    items += [{"name": name, "paper": extract_result(lines, label, name),
               "lean": [extract_lean(*lean) for lean in restatements]}
              for name, label, restatements in RESULTS]
    digests = elaborated_statements()
    for item in items:
        for lean in item["lean"]:
            if lean["theorem"] not in digests:
                raise SystemExit(f"statement-check: Lean does not know {lean['theorem']}")
            lean["elaborated"] = digests[lean["theorem"]]
    return sorted(items, key=lambda item: item["paper"]["first_line"])


def quoted_declarations() -> tuple[int, list[str]]:
    """Compare the Lean code in the document with the sources of the library."""
    library = "\n\n".join(path.read_text(encoding="utf-8") for path in
                          sorted((ROOT / "RWSD").rglob("*.lean")))
    library = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", library, flags=re.M)
    blocks = re.findall(r"^```lean\n(.*?)^```", DOCUMENT.read_text(encoding="utf-8"), re.S | re.M)
    quoted = [code for block in blocks for code in block.strip().split("\n\n")]
    changed = [code.split("\n")[0] for code in quoted
               if not any("\n" + code + end in library for end in (" := by\n", " :=\n", "\n\n"))]
    return len(quoted), [f"docs/STATEMENT.md quotes Lean code that is not a complete statement or "
                         f"definition of the library: {line}" for line in changed]


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true",
                        help="store the current texts; only after a new comparison")
    args = parser.parse_args()
    items = current()
    contexts = {path: context(path) for path in (THEOREMS, LEMMAS)}
    if args.record:
        RECORD.write_text(json.dumps({"versions": versions(), "context": contexts,
                                      "statements": items}, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8")
        print(f"recorded {len(items)} passages in {RECORD.relative_to(ROOT)}")
        return 0

    record = json.loads(RECORD.read_text(encoding="utf-8"))
    recorded = record["statements"]
    failures = []
    if record["versions"] != versions():
        failures.append("the version of Lean or of a library has changed since the comparison")
    for path, text in contexts.items():
        if record["context"].get(path) != text:
            failures.append(f"{path}: the imports, the opened namespaces or the variables have "
                            "changed since the comparison")
    if [item["name"] for item in recorded] != [item["name"] for item in items]:
        failures.append("the list of statements is different from the recorded one")
    for old, new in zip(recorded, items):
        name = new["name"]
        if old["paper"]["text"] != new["paper"]["text"]:
            failures.append(f"{name}: the text in paper/main.tex has changed since the comparison")
        elif old["paper"] != new["paper"]:
            failures.append(f"{name}: the text is unchanged but has moved to lines "
                            f"{new['paper']['first_line']}-{new['paper']['last_line']}; update the "
                            "links and run this script with --record")
        if [lean["theorem"] for lean in old["lean"]] != [lean["theorem"] for lean in new["lean"]]:
            failures.append(f"{name}: a Lean restatement was added or removed")
            continue
        for old_lean, new_lean in zip(old["lean"], new["lean"]):
            if old_lean["elaborated"] != new_lean["elaborated"]:
                failures.append(f"{name}: the meaning of the Lean restatement "
                                f"{new_lean['theorem']} has changed since the comparison")
            elif old_lean["text"] != new_lean["text"]:
                failures.append(f"{name}: the text of the Lean restatement {new_lean['theorem']} "
                                "has changed since the comparison")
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
