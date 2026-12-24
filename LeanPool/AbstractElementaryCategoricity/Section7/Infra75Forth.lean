/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthEmpty
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthPos

/-!
Extend a matched bounded list by a bounded list from the first all-dominated object.
An empty list leaves the match unchanged. A nonempty list is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_forth {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T, ForthStep W T (EligibleSubclass.trans hE hR) := by
  obtain ⟨T, hE, hpos⟩ := infra_75_forth_pos W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d hι hκ hmatch
  by_cases hempty : IsEmpty κ
  · exact infra_75_forth_empty W incl hincl incl₂ hincl₂ b b₂ c c₂ d hempty hmatch
  · have hne : Nonempty κ := not_isEmpty_iff.mp hempty
    exact hpos μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne hmatch

end
end AEC
