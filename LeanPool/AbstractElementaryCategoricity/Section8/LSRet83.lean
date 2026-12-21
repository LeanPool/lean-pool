/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module
public import LeanPool.AbstractElementaryCategoricity.Section8.LSNested83


/-!
# Lemma 8.3: adding a retraction-evaluation symbol to the LS language

"Include a sort of retraction indices and an evaluation function for a family `r_i : Y → X`."
We add one binary function symbol `ret` to `lsLang K`.  Any interpretation keeps the hulls
strong (`LS83.hullStrong_exp`), and an interpretation preserving the closed sorts keeps them
closed under all functions of the larger language.
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal Hull83

variable {K : AbstractElementaryClass.{u}}

/-- One binary function symbol. -/
def retSym : Language.{u, u} where
  Functions n := match n with
    | 2 => PUnit
    | _ => PEmpty
  Relations _ := PEmpty

/-- The LS language with the retraction-evaluation symbol. -/
abbrev retLang (K : AbstractElementaryClass.{u}) : Language.{u, u} := (lsLang K).sum retSym

end LS83
end AEC
