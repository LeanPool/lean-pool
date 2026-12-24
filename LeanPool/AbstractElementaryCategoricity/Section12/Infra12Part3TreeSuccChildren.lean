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
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:145-150
- step: (t1b) the two children of a branch world C_η at level i, for its copy f_η of f: the return
  transport over C_η along the arrow X⁻ = C_∅ → C_η, which carries f to f_η.
- excerpt: aec.tex 4710 "For each η ∈ 2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η.
  ... Transport the minus and plus extensions along this return isomorphism, using e on the plus
  base. They give children ... over C_η, with opposite comparisons to f_η and with the given
  identification between their proper upper vertices."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference
  step, the children of each branch world, and the assembly of the new level with the plus-child
  boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


theorem infra_12_3_tree_succ_children (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ)
    (η : Set.Iio i → Bool) :
    Nonempty (BranchChildren D SD Q μ β (T.PC i hi η) (T.copyF i hi η)) := by
  have key : ∀ (Z : GeometricSystem K m L) (PZ : Z.IsPointed D), Z = X → HEq PZ PX →
      ∀ (cz : α → (Z.vertex Finset.univ).carrier), (∀ a, HEq (cz a) (f a)) →
      ∀ {W : GeometricSystem K m L} {PW : W.IsPointed D} (g : GeometricArrow K Z W),
      g.IsPointed PZ PW → ∃ g' : GeometricArrow K X W, g'.IsPointed PX PW ∧
        ∀ a, g'.onVertex Finset.univ (f a) = g.onVertex Finset.univ (cz a) := by
    rintro Z PZ rfl hP cz hc W PW g hg
    obtain rfl := eq_of_heq hP
    obtain rfl : cz = f := funext fun a => eq_of_heq (hc a)
    exact ⟨g, hg, fun a => rfl⟩
  have h0 : (0 : Ordinal.{u}) < ℓ := lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ i) hi
  obtain ⟨g, hg, hgf⟩ := key _ _ (T.C_root h0 _) (T.PC_root h0 _) _ (T.copyF_root h0 _)
    (T.incC (zero_le : (0 : Ordinal.{u}) ≤ i) hi η) (T.incC_pointed _ hi η)
  have hn := hret (T.C i hi η) (T.PC i hi η) (T.C_uniform i hi η) g hg
  have hfun : (fun a => g.onVertex Finset.univ (f a)) = T.copyF i hi η :=
    funext fun a => (hgf a).trans (T.copyF_inc _ hi η a)
  rw [hfun] at hn
  exact hn

end
end AEC
