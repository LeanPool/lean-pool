/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ChartRel83
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkLang83

/-!
# Lemma 8.3: the pair languages with the mark constants in the `Y`-language
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal Hull83

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (n : ℕ)

/-- The `Y`-language with mark constants. -/
abbrev pairLangM2 : Language.{u, u} := (pairLangR E).sum ((yLang E).sum (Mark83.markLang n))

/-- The full language. -/
abbrev pairLangM3 : Language.{u, u} :=
  ((pairLangM2 E n).sum (Lab83.labLang E)).sum Lab83.chartLang

/-- Include the base Löwenheim–Skolem language in the three-copy marked-pair language. -/
abbrev pairInlM3 : lsLang K →ᴸ pairLangM3 E n :=
  ((LHom.sumInl : (pairLangM2 E n).sum (Lab83.labLang E) →ᴸ pairLangM3 E n).comp
    (LHom.sumInl : pairLangM2 E n →ᴸ (pairLangM2 E n).sum (Lab83.labLang E))).comp
    ((LHom.sumInl : pairLangR E →ᴸ pairLangM2 E n).comp (pairInlR E))


end LS83
end AEC
