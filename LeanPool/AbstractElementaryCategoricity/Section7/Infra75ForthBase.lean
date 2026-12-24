/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75BaseMatch

/-!
A forth step whose new points already lie on the base arrow is the other base arrow.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_forth_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
    {κ : Type u} (d : κ → Occurrence K S (W.asSystem hμ Y))
    (himg : ∀ i, InBaseImage incl (d i))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _)) :
    ∃ e : κ → Occurrence K S (W.asSystem hμ Y₂),
      SameGaloisType (asTuple incl hincl (seqJoint b (seqJoint c d)))
        (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂ e)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  choose x hx using himg
  let p : κ → Occurrence K S (W.asSystem hμ X) := fun i => ⟨(d i).1, x i⟩
  let e : κ → Occurrence K S (W.asSystem hμ Y₂) :=
    fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩
  have hd : d = fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩ := by
    funext i
    apply Sigma.ext
    · rfl
    · simpa [p] using hx i
  have hgoal :=
    match_append_base W incl hincl incl₂ hincl₂ b b₂ c c₂ hmatch p
  refine ⟨e, ?_⟩
  rw [hd]
  exact hgoal

end
end AEC
