/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.LSRet83
public import LeanPool.AbstractElementaryCategoricity.Section8.LabLang83

/-!
# Lemma 8.3: the pair language `τ(K)` + LS witnesses + `ret` + old template labels
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)

/-- The pair language. -/
abbrev pairLang : Language.{u, u} := (retLang K).sum (Lab83.labLang E)

/-- The inclusion of the LS language into the pair language. -/
abbrev pairInl : lsLang K →ᴸ pairLang E :=
  (LHom.sumInl : retLang K →ᴸ pairLang E).comp (LHom.sumInl : lsLang K →ᴸ retLang K)


end LS83
end AEC
