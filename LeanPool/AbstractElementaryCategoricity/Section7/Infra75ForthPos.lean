/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthBase
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthFresh

/-!
Extend a matched bounded list by a nonempty bounded list from the first all-dominated object.
Points already on the base arrow are copied by the other base arrow. A point outside that
image is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_forth_pos {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        {X Y Y₂ : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
        (_hb : #bIdx < μ)
        (_hAll : AllDominated incl hincl bIdx b)
        (_hAll₂ : AllDominated incl₂ hincl₂ bIdx b₂)
        (_hGal : SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx))
        {ι : Type u} (c : ι → Occurrence K S (W.asSystem _ Y))
        (c₂ : ι → Occurrence K S (W.asSystem _ Y₂))
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y)),
        #ι < μ → #κ < μ → Nonempty κ →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y₂),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hE, hfresh⟩ := infra_75_forth_fresh W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
    hι hκ hne hmatch
  by_cases himg : ∀ i, InBaseImage incl (d i)
  · exact infra_75_forth_base W incl hincl incl₂ hincl₂ b b₂ c c₂ d himg hmatch
  · exact hfresh μ hμ incl hincl incl₂ hincl₂ b b₂ hb hAll hAll₂ hGal c c₂ d hι hκ hne
      himg hmatch

end
end AEC
