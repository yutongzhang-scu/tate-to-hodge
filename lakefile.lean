import Lake
open Lake DSL

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

package «tate-to-hodge» where
  version := v!"0.1.0"

@[default_target]
lean_lib TateToHodge

