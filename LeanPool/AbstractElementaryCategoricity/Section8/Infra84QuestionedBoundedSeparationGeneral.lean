/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84QuestionedSmallTestGeneral

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:437-446
- step: Assemble the bounded separating test in `U` and `C`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Turn the second segment of the bounded test into actual `C`-parameters.
The map is the layout's existing `A_{H'} → C` arrow, so the factorization is
recorded explicitly rather than inferred from the final disagreement. -/
theorem infra_84_questioned_small_test_C_image_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {b : Cardinal.{u}} {F : Infra84Frame W P} {B : Infra84Built F} {α : Type u}
    {v : α → Occurrence K S (W.asSystem F.hμ F.Tt)}
    {v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')}
    (test : Infra84QuestionedSmallTest b F B v v') :
    ∃ ZC' : test.ιAH' → Occurrence K S (W.asSystem F.hμ F.C),
      (∃ z : test.ιAH' → Occurrence K S (W.asSystem B.base.hμ B.AH),
        ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v test.ZU' ZC') (F.candT' v' test.ZU' ZC') := by
  let ZC' := fun i => B.jAH.mapOcc (test.ZAH' i)
  refine ⟨ZC', ⟨test.ZAH', fun _ => rfl⟩, ?_⟩
  simpa [ZC'] using test.hdis

/-- Assemble the bounded test and its `A_{H'} → C` image into the exact witness required by
Lemma 8.4: a joint test from `U` and `C` whose `C`-part factors through the built `A_{H'}`. -/
theorem infra_84_questioned_bounded_separation_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {b : Cardinal.{u}} {F : Infra84Frame W P} {B : Infra84Built F} {α : Type u}
    {v : α → Occurrence K S (W.asSystem F.hμ F.Tt)}
    {v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')}
    (test : Infra84QuestionedSmallTest b F B v v') :
    ∃ (ιU' ιC' : Type u)
      (ZU' : ιU' → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
      (ZC' : ιC' → Occurrence K S (W.asSystem F.hμ F.C)),
      #ιU' + #ιC' ≤ b ∧
      (∃ z : ιC' → Occurrence K S (W.asSystem B.base.hμ B.AH),
        ∀ i, ZC' i = B.jAH.mapOcc (z i)) ∧
      ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
        (F.candT v ZU' ZC') (F.candT' v' ZU' ZC') := by
  obtain ⟨ZC', hfactor, hdis'⟩ := infra_84_questioned_small_test_C_image_general test
  exact ⟨test.ιU', test.ιAH', test.ZU', ZC', test.hbound, hfactor, hdis'⟩

end
end AEC
