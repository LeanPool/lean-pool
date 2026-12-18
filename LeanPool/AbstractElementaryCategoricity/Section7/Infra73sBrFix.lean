/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TiedOfIsolatedScheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: bounded diagram homogeneity: an isomorphism A ≃ A_* fixing a bounded list of the block copy
- excerpt: aec.tex 2876 "Also, an isomorphism f: A_* ≃ A may be chosen to fix those bounded lists,
  by bounded
  diagram homogeneity."
- note: piece of `infra_73s_block_restrict`. The list `xs` of A_* and its image in A have the same
  diagram
  (Definition 5.2(3), arrows preserve bounded diagrams); homogeneity (`W.diagram_iso`) gives a
  structural
  isomorphism φ : A → A_* sending the image back to `xs` (the inverse direction of the paper's f).
  Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Prop 7.3, homogeneity for the block copy (any scheme).** -/
theorem infra_73s_br_fix {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A Astar : W.Object μ hμ}
    (i : SystemArrow K S (W.asSystem hμ Astar) (W.asSystem hμ A))
    (hi : W.permitted (X := Astar) (Y := A) i)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ Astar)) (hα : #α < μ) :
    ∃ (φ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ Astar))
      (_hφ : W.permitted (X := A) (Y := Astar) φ),
      ∀ a, (⟨(xs a).1, φ.onVertex (xs a).1 (i.onVertex (xs a).1 (xs a).2)⟩ :
        Occurrence K S (W.asSystem hμ Astar)) = xs a := by
  have hD := W.diagram_symm _ _ _ _ (W.diagram_preserved Astar A i hi xs hα hα)
  obtain ⟨φ, hφ, hval⟩ := (W.diagram_iso A Astar _ xs hα).1 hD
  exact ⟨φ, W.structural_iso A Astar φ hφ, fun a => (hval a).symm⟩

end
end AEC
