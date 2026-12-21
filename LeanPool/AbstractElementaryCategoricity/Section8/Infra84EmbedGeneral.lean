/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:416-417
- step: The presentation-invariant universal-strip result embeds V over A into A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "The presentation-invariant universal-strip result
embeds V over A into A_{H'}." That result is Proposition 6.15 (aec.tex 2761). -/
theorem infra_84_embed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Embed W := by
  intro T5 hT5
  obtain ⟨TT⟩ := infra_72_testing_tail W _hW T5 hT5
  refine ⟨TT, ?_⟩
  intro ν hνT hν J _ _ _ hJ hJp B f hf
  exact infra_67s_strip_embed _hW TT hνT hν J hJ hJp B f hf

end
end AEC
