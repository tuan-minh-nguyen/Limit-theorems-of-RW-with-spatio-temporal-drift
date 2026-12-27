#!/usr/bin/env bash
# The statement check. The comparison of the Lean statements with the paper is
# recorded in docs/STATEMENT.md. This script confirms that it still applies:
#
# * the restatements in StatementCheck/ are proved from the theorems of the
#   library, use no definition of this repository in their statements, and use
#   only the standard axioms;
# * the text of the paper and of the restatements has not changed since the
#   comparison, and the sources contain no new syntax that could change its
#   meaning.
#
#     bash scripts/check_statements.sh
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build the restatements, with warnings as errors =="
lake build --wfail StatementCheck

echo
echo "== the sources contain no placeholders, changed limits or new syntax =="
python3 -I scripts/check_sources.py

echo
echo "== the restatements follow from the library =="
lake env lean scripts/statement_check.lean

echo
echo "== second pass of the kernel over the restatements =="
mapfile -t modules < <(find StatementCheck.lean StatementCheck -name '*.lean' |
  sed 's/\.lean$//; s#/#.#g' | sort)
lake env "$(lean --print-prefix)/bin/leanchecker" "${modules[@]}"
echo "KERNEL REPLAY OK (${#modules[@]} modules)"

echo
echo "== the compared texts are unchanged =="
python3 -I scripts/check_statements.py

echo
echo "STATEMENT CHECK PASSED"
