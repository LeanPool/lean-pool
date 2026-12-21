/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.PairLang83
public import LeanPool.AbstractElementaryCategoricity.Section8.LabRepT83

/-!
# Lemma 8.3: the pair languages with representation positions

`pairLangR` = `pairLang` + representation positions (the `X`-language), `pairLangR2` adds the
`Y`-labels, `pairLangR3` the full labels.
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)


/-- The `X`-language: pair language plus representation positions. -/
abbrev pairLangR : Language.{u, u} := (pairLang E).sum Lab83.repLang

/-- Include the base language in the marked-pair language naming retractions. -/
abbrev pairInlR : lsLang K →ᴸ pairLangR E :=
  (LHom.sumInl : pairLang E →ᴸ pairLangR E).comp (pairInl E)

/-- The `Y`-sort additions: transported labels and transported representation positions. -/
abbrev yLang : Language.{u, u} := (Lab83.labLang E).sum Lab83.repLang


end LS83
end AEC
