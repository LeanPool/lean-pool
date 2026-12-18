/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree
public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112Bounded

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:135-136
- step: (t3a) the root stage of strict height 1: C_∅ = R_0 = X⁻ with the copy f and the identity
  boundary map.
- excerpt: aec.tex 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the
  objects at level i have been constructed."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages
  `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2
  limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top
  level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn
  `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ε as a BranchTree
  `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


/-- The identity prescribed boundary isomorphism of a system (aec.tex 4706 "the identity boundary
map"). -/
def PrescribedBoundaryIso.refl {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) : PrescribedBoundaryIso K X X where
  onFace s _ := FirstOrder.Language.Equiv.refl K.τ (X.vertex s).carrier
  onFace_strong s _ := by simpa using K.strong_refl (X.vertex s) (X.inK s)
  comm _ _ _ _ _ := by ext x; rfl

theorem infra_12_3_tree_root (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) :
    Nonempty (StrictTree K D SD L Q μ 1 β X PX f) := by
  have no : ∀ {i : Ordinal.{u}}, ¬ Order.succ i < 1 := fun h =>
    absurd h (not_lt.mpr (by simp))
  exact ⟨{ C := fun _ _ _ => X
           R := fun _ _ => X
           PC := fun _ _ _ => PX
           PR := fun _ _ => PX
           C_uniform := fun _ _ _ => hX
           R_uniform := fun _ _ => hX
           incC := fun _ _ _ => GeometricArrow.idArrow X
           incR := fun _ _ => GeometricArrow.idArrow X
           incC_pointed := fun _ _ _ t => by ext a; rfl
           incR_pointed := fun _ _ t => by ext a; rfl
           incC_refl := fun _ _ _ _ => rfl
           incR_refl := fun _ _ _ => rfl
           incC_comp := fun _ _ _ _ _ _ => rfl
           incR_comp := fun _ _ _ _ _ => rfl
           R_step := fun _ hi => (no hi).elim
           copyF := fun _ _ _ => f
           copyF_inc := fun _ _ _ _ => rfl
           b := fun _ _ _ => PrescribedBoundaryIso.refl X
           b_pointed := fun _ _ _ _ _ _ => rfl
           b_comm := fun _ _ _ _ _ _ => rfl
           testFace := fun _ hi => (no hi).elim
           test := fun _ hi => (no hi).elim
           test_same := fun _ hi => (no hi).elim
           splits := fun _ hi => (no hi).elim
           C_root := fun _ _ => rfl
           R_root := fun _ => rfl
           PC_root := fun _ _ => HEq.rfl
           PR_root := fun _ => HEq.rfl
           copyF_root := fun _ _ _ => HEq.rfl
           b_root := fun _ _ _ _ _ => HEq.rfl }⟩

end
end AEC
