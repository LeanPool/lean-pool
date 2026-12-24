/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136-140
- step: (t1a) the reference step R_i → R_{i+1}: a pointed uniform step of shape Q over R_i (the
  minus child of the return transport over R_i, along the arrow X⁻ = R_0 → R_i).
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists:
  categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along
  that identification."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference
  step, the children of each branch world, and the assembly of the new level with the plus-child
  boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


theorem infra_12_3_tree_succ_ref (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ) :
    ∃ (R' : GeometricSystem K m L) (PR' : R'.IsPointed D) (_ : R'.UniformAt μ)
      (r : GeometricArrow K (T.R i hi) R'), r.IsPointed (T.PR i hi) PR' ∧ r.IsStepOfShape Q μ := by
  have key : ∀ (Z : GeometricSystem K m L) (PZ : Z.IsPointed D), Z = X → HEq PZ PX →
      ∀ {W : GeometricSystem K m L} {PW : W.IsPointed D} (g : GeometricArrow K Z W),
      g.IsPointed PZ PW → ∃ g' : GeometricArrow K X W, g'.IsPointed PX PW := by
    rintro Z PZ rfl hP W PW g hg
    obtain rfl := eq_of_heq hP
    exact ⟨g, hg⟩
  have h0 : (0 : Ordinal.{u}) < ℓ := lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ i) hi
  obtain ⟨g, hg⟩ := key _ _ (T.R_root h0) (T.PR_root h0)
    (T.incR (zero_le : (0 : Ordinal.{u}) ≤ i) hi) (T.incR_pointed _ hi)
  obtain ⟨ch⟩ := hret (T.R i hi) (T.PR i hi) (T.R_uniform i hi) g hg
  exact ⟨ch.child false, ch.P false, ch.uniform false, ch.inc false, ch.inc_pointed false,
    ch.inc_step false⟩

end
end AEC
