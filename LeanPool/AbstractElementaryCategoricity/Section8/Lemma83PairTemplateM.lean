/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.PairLangM83
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83MarkValues
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83StripSat
public import LeanPool.AbstractElementaryCategoricity.Section8.LSNested83
public import LeanPool.AbstractElementaryCategoricity.Section8.LSRet83
public import LeanPool.AbstractElementaryCategoricity.Section8.HullBundle83
public import LeanPool.AbstractElementaryCategoricity.Section8.PairLang83
public import LeanPool.AbstractElementaryCategoricity.Section8.PairLangR83
public import LeanPool.AbstractElementaryCategoricity.Section8.HullSubBundle83
public import LeanPool.AbstractElementaryCategoricity.Section8.ChartRel83

/-!
# Lemma 8.3 for the Prop 5.6 scheme: the template with the mark as designated terms

As `Lemma83PairTemplateR4`, with the mark constants (`Fin Pr.n`, interpreted by the sample's
mark in `Y`) in the `Y`-language `pairLangM2`, and the full language `pairLangM3`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The sublanguage maps of the marked chain. -/
abbrev chiM (E : OrderPresentation K) (n : ℕ) : LS83.pairLangR E →ᴸ LS83.pairLangM2 E n :=
  Language.LHom.sumInl

/-- The language inclusion extending the two-copy presentation to the three-copy language. -/
abbrev psiM (E : OrderPresentation K) (n : ℕ) : LS83.pairLangM2 E n →ᴸ LS83.pairLangM3 E n :=
  (Language.LHom.sumInl : (LS83.pairLangM2 E n).sum (Lab83.labLang E) →ᴸ LS83.pairLangM3 E n).comp
    Language.LHom.sumInl

/-- The condition that a structure realizes the designated marked-pair expansion. -/
abbrev pairMAdmitted (E : OrderPresentation K) (n : ℕ) (N : Type u)
    [(LS83.pairLangM3 E n).Structure N] : Prop :=
  @LS83.LSClosed K N ((LS83.pairInlM3 E n).reduct N)


end AEC
