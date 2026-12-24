/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Match

/-!
Adding an empty list of points on the second side of a matched pair leaves the match unchanged.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_back_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y₂))
    (hempty : IsEmpty κ)
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c e)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ d)))
        (Equiv.refl _) (Equiv.refl _) := by
  let e : κ → Occurrence K S (W.asSystem hμ Y) := fun k => hempty.elim k
  refine ⟨e, ?_⟩
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  simp only [Equiv.refl_symm] at hval ⊢
  intro j
  cases j with
  | inl i =>
    exact hval (Sum.inl i)
  | inr k =>
    cases k with
    | inl i =>
      exact hval (Sum.inr i)
    | inr k =>
      exact hempty.elim k

end
end AEC
