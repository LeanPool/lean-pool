/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sRealizeLarger

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:418-419
- step: Corollary 6.7 embeds A_{H'} into C over the copy of V.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Corollary 6.7 then embeds A_{H'} into C over this
copy of V." aec.tex 2664: "Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects
and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow
on A." -/
theorem infra_84_cor67_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Cor67 W :=
  fun T5 hT5 => infra_67s_realize_larger W _hW T5 hT5

end
end AEC
