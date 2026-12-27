import Lean
import StatementCheck

/-! Prints the restatements in `StatementCheck/` as Lean understands them: one line for each theorem
of the files `Theorems.lean` and `Lemmas.lean`, with its name and with the expression that Lean has
computed from the text of the statement. The names of the bound variables are omitted, and the
universe levels are normalised. The script `scripts/check_statements.py` compares these expressions
with those at the time when the statements were compared with the paper. In this way it notices also
changes that do not affect the text, such as another meaning of a symbol. -/

open Lean Elab Command

def levelCode : Level → String
  | .zero => "0"
  | .succ u => s!"S{levelCode u}"
  | .max u v => s!"(max {levelCode u} {levelCode v})"
  | .imax u v => s!"(imax {levelCode u} {levelCode v})"
  | .param n => s!"{n}"
  | .mvar _ => "?"

def binderCode : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- A string that determines the expression up to the names of the bound variables. -/
partial def exprCode : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "?f"
  | .mvar _ => "?m"
  | .sort u => s!"(Sort {levelCode u.normalize})"
  | .const n us => s!"{n}.\{{us.map fun u ↦ levelCode u.normalize}}"
  | .app f x => s!"({exprCode f} {exprCode x})"
  | .lam _ t b i => s!"(fun {binderCode i} {exprCode t} {exprCode b})"
  | .forallE _ t b i => s!"(forall {binderCode i} {exprCode t} {exprCode b})"
  | .letE _ t v b _ => s!"(let {exprCode t} {exprCode v} {exprCode b})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"{repr s}"
  | .mdata _ e => exprCode e
  | .proj n i e => s!"(proj {n} {i} {exprCode e})"

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let mut names : Array Name := #[]
  for m in [`StatementCheck.Theorems, `StatementCheck.Lemmas] do
    let some i := moduleNames.idxOf? m | throwError "there is no module {m}"
    for c in env.header.moduleData[i]!.constNames do
      if !c.isInternal && (env.find? c matches some (.thmInfo _)) then names := names.push c
  for c in names.qsort fun a b ↦ a.toString < b.toString do
    if let some info := env.find? c then
      IO.println s!"statement {c} {exprCode info.type}"
