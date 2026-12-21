/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75ForthFreshpoint
public import LeanPool.AbstractElementaryCategoricity.Section6.BoundedProducts

/-!
Extend a matched list from the second object by a nonempty list containing a point that lies
neither on the base arrow nor on any finite chain of specified arrows from the current match.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_back_freshpoint {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
        {κ : Type u} (d : κ → Occurrence K S (W.asSystem _ Y₂)),
        #ι < μ → #κ < μ → Nonempty κ →
        (¬ ∀ i, InBaseImage incl₂ (d i) ∨
          IsWalkOfMatch (W.asSystem _ Y₂) (seqJoint b₂ c₂) (d i)) →
        SameGaloisType (asTuple incl hincl (seqJoint b c))
          (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _) →
        ∃ e : κ → Occurrence K S (W.asSystem _ Y),
          SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
            (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
            (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨T, hE, hforth⟩ := infra_75_forth_freshpoint W hW R hR
  refine ⟨T, hE, ?_⟩
  intro μ hμ X Y Y₂ incl hincl incl₂ hincl₂ bIdx b b₂ hb hAll hAll₂ hGal ι c c₂ κ d
    hι hκ hne hfresh hmatch
  obtain ⟨e, he⟩ := hforth μ hμ incl₂ hincl₂ incl hincl b₂ b hb hAll₂ hAll
    (SameGaloisType.symm hGal) c₂ c d hι hκ hne hfresh (SameGaloisType.symm hmatch)
  exact ⟨e, SameGaloisType.symm he⟩

end
end AEC
