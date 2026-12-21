/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-624
- step: the return isomorphism: an isomorphism V ≃ X fixing f.
- excerpt: aec.tex 4494 "At a node V, the arrow from X preserves the diagram of f. Bounded-tuple
  homogeneity therefore supplies an isomorphism X ≃ V fixing f. ... Notice that the return
  isomorphism fixing f uses diagram homogeneity, not categoricity alone."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. The isomorphism is returned in
  the direction V → X (the inverse is not a field of the scheme, and bounded homogeneity gives
  either direction).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Return isomorphism (aec.tex 4494): a permitted arrow `X → V` at the level `μ` preserves the
diagram of the bounded list `f`, so bounded homogeneity gives a structural isomorphism `V ≃ X`
taking the image of `f` back to `f`. -/
theorem infra_11_10_tb_return_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X V : W.Object μ hμ}
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hsf : W.permitted (X := X) (Y := V) sf) {β : Type u}
    (f : β → Occurrence K S (W.asSystem hμ X)) (hβ : #β < μ) :
    ∃ d : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ X),
      W.IsStructIso V X d ∧ ∀ j, d.mapOcc (sf.mapOcc (f j)) = f j := by
  have hd := W.diagram_preserved X V sf hsf f hβ hβ
  obtain ⟨d, hd1, hd2⟩ := (W.diagram_iso V X _ f hβ).mp (W.diagram_symm _ _ _ _ hd)
  exact ⟨d, hd1, fun j => (hd2 j).symm⟩

end
end AEC
