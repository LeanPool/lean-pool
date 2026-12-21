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
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-454
- step: Proposition 6.3's bound, with ν closed under the testing and placement costs.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3415): "Proposition 6.3 gives a bound depending on the
candidate arity and the fixed template, not on H, H' or V." aec.tex 3417: "Close ν under the
testing and placement costs for this fixed layout." -/
theorem infra_84_bound_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Bound W := by
  intro T5 hT5
  obtain ⟨TT⟩ := infra_72_testing_tail W _hW T5 hT5
  refine ⟨TT.g, TT.T, ⟨?_, TT.subclass.2.1⟩, TT.subclass.1, ?_⟩
  · intro μ hμ
    exact hT5.1 (TT.subclass.1 hμ)
  · intro μ hμ σ hσ hσμ
    exact (TT.mem hμ).2.2 σ hσ hσμ

end
end AEC
