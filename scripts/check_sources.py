#!/usr/bin/env python3
"""Check that the Lean sources contain only ordinary declarations.

The script searches the code, without the comments, for

* placeholders and unchecked declarations: `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `debug.skipKernelTC`, ...;
* changed resource limits: `maxHeartbeats`, `maxRecDepth`;
* new notation, macros and commands that run code, which could change the
  meaning of the text of a statement;
* options other than those of the linters.

    python3 scripts/check_sources.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARIES = ["RWSD", "StatementCheck"]

ANYWHERE = {
    "a placeholder or an unchecked declaration":
        r"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern|csimp|opaque|"
        r"ofReduceBool|trustCompiler|skipKernelTC)\b",
    "a changed resource limit": r"\b(maxHeartbeats|maxRecDepth|maxSize)\b",
    "an option that is not a linter option": r"\bset_option\s+(?!linter\.)",
}
MODIFIERS = r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:local|scoped|private|public|protected|meta)\s+)*"
COMMANDS = {
    "an axiom": r"axiom\b",
    "new syntax or a command that runs code":
        r"(?:notation3?|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|"
        r"declare_syntax_cat|unif_hint|initialize|builtin_initialize|run_cmd|run_elab|run_meta|"
        r"attribute|#\w+)(?=[\s(:\"]|$)",
}


def without_comments(text: str) -> str:
    """Replace the comments by spaces. Block comments can be nested."""
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise SystemExit("source guard: an unfinished comment")
    return "".join(out)


def main() -> int:
    files = sorted(path for name in LIBRARIES
                   for path in [ROOT / f"{name}.lean", *(ROOT / name).rglob("*.lean")])
    problems = []
    for path in files:
        for number, line in enumerate(
                without_comments(path.read_text(encoding="utf-8")).split("\n"), 1):
            for what, pattern in ANYWHERE.items():
                if re.search(pattern, line):
                    problems.append(f"{path.relative_to(ROOT)}:{number}: {what}: {line.strip()}")
            for what, pattern in COMMANDS.items():
                if re.search(MODIFIERS + pattern, line):
                    problems.append(f"{path.relative_to(ROOT)}:{number}: {what}: {line.strip()}")
    if problems:
        print("SOURCE GUARD FAILED", file=sys.stderr)
        for problem in problems:
            print("  " + problem, file=sys.stderr)
        return 1
    print(f"SOURCE GUARD OK ({len(files)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
