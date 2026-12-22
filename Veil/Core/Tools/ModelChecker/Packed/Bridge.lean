module

public meta import Veil.Core.Tools.ModelChecker.Packed.BridgeCore

/-!
# Explicit `#veil_pack_model` Command

Separate from `BridgeCore.lean` so its keyword tokens (`label`, `state`, `init`, etc.)
are never imported into user `veil module` files via `Veil.Frontend.DSL.Module.Elaborators.Core`.
-/

public meta section

open Lean Elab Command

namespace Veil.ModelChecker.Packed

/-- Command `#veil_pack_model <ModelName> (label := ...) (dom := ...) (cod := ...) (state := ...) (init := ...) (nextFold := ...) (inv := ...)`
    automatically derives a `Packed1Model` (`K = 1`, `≤ 62` bits) or `PackedKModel` (arbitrary `K ≥ 2`)
    directly from an unmodified Veil module's `#gen_executable` definitions
    (`initializer.ext.extracted`, `NextAct.fold`, and invariant(s)), with solver-guided co-access
    layout, zero data-structure reverse-engineering, and strictly 3 axioms. -/
syntax (name := veilPackModelCmd)
  "#veil_pack_model" ident
  "(" "label" ":=" term ")"
  "(" "dom" ":=" term ")"
  "(" "cod" ":=" term ")"
  "(" "state" ":=" term ")"
  "(" "init" ":=" term ")"
  "(" "nextFold" ":=" term ")"
  "(" "inv" ":=" term ")" : command

@[command_elab veilPackModelCmd]
def elabVeilPackModel : CommandElab := fun stx => do
  let `(#veil_pack_model $nameId:ident
        (label := $labelStx)
        (dom := $domStx)
        (cod := $codStx)
        (state := $stateStx)
        (init := $initStx)
        (nextFold := $nextFoldStx)
        (inv := $invStx)) := stx
    | throwUnsupportedSyntax
  discard <| packModelCore nameId.getId labelStx domStx codStx stateStx initStx nextFoldStx invStx

end Veil.ModelChecker.Packed
