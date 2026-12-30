import Lake
open Lake DSL

package «Teorema685DescomposicionKGeUno» where
  moreServerArgs := #["-DautoImplicit=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema685DescomposicionKGeUno» where
  roots := #[`Teorema685DescomposicionKGeUno, `Teorema685DescomposicionKGeUnoVerificado]
