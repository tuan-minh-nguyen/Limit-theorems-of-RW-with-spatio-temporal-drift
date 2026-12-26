import Lake

open Lake DSL

package limit_theorems_of_rw_with_spatio_temporal_drift where
  leanOptions := #[⟨`autoImplicit, false⟩]

require "leanprover-community" / "mathlib" from git
  "https://github.com/leanprover-community/mathlib4" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib RWSD where
  globs := #[`RWSD.*]

/-- The statements of the paper written out in terms of Mathlib, and examples. -/
lean_lib StatementCheck where
  globs := #[`StatementCheck.*]
