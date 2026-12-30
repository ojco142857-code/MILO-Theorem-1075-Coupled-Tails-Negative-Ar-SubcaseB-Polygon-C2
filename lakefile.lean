import Lake
open Lake DSL

package «Teorema1075ColasAcopladas» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1075ColasAcopladas»

lean_lib «Teorema1075ColasAcopladasVerificado»
