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
- step: (t3b) adding a top level: a stage of strict height ℓ > 0 together with the data of a new
  top level ℓ extends to a stage of strict height succ ℓ restricting to it.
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


variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {SD : StableDiagram K} {n : ℕ}
  {L Q : Set (Finset (Fin n))} {μ : Cardinal.{u}} {α β : Type u} {X : GeometricSystem K n L}
  {PX : X.IsPointed D} {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}

/-- A level below succ ℓ is below ℓ or is ℓ. -/
noncomputable def topCase {i : Ordinal.{u}} (hi : i < Order.succ ℓ) : PSum (i < ℓ) (i = ℓ) :=
  if h : i < ℓ then .inl h else .inr (le_antisymm (Order.lt_succ_iff.mp hi) (not_lt.mp h))

theorem topCase_bad {i j : Ordinal.{u}} (h1 : i = ℓ) (h2 : i ≤ j) (h3 : j < ℓ) : False :=
  lt_irrefl ℓ (lt_of_le_of_lt (h1.symm.le.trans h2) h3)

/-- The branch worlds of the extended stage. -/
def extC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : GeometricSystem K n L :=
  match c with
  | .inl h => T.C i h η
  | .inr h => top.C (nodeCast h η)

/-- Read the reference system below the old length or at the added top level. -/
def extR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ)) :
    GeometricSystem K n L :=
  match c with
  | .inl h => T.R i h
  | .inr _ => top.R

/-- Read the pointed data of a branch below the old length or at the added level. -/
def extPC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : (extC T top i c η).IsPointed D :=
  match c with
  | .inl h => T.PC i h η
  | .inr h => top.PC (nodeCast h η)

/-- Read the pointed data of the reference below the old length or at the added level. -/
def extPR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ)) :
    (extR T top i c).IsPointed D :=
  match c with
  | .inl h => T.PR i h
  | .inr _ => top.PR

theorem extC_uniform (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : (extC T top i c η).UniformAt μ :=
  match c with
  | .inl h => T.C_uniform i h η
  | .inr h => top.C_uniform (nodeCast h η)

theorem extR_uniform (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ)) :
    (extR T top i c).UniformAt μ :=
  match c with
  | .inl h => T.R_uniform i h
  | .inr _ => top.R_uniform

/-- Extend the branch transition maps to the tree with the added top level. -/
def extIncC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) {i j : Ordinal.{u}}
    (hij : i ≤ j)
    (ci : PSum (i < ℓ) (i = ℓ)) (cj : PSum (j < ℓ) (j = ℓ)) (η : Set.Iio j → Bool) :
    GeometricArrow K (extC T top i ci (branchRestrict hij η)) (extC T top j cj η) :=
  match ci, cj with
  | .inl _, .inl hj => T.incC hij hj η
  | .inl hi, .inr hj => top.incC hi (nodeCast hj η)
  | .inr hi, .inl hj => (topCase_bad hi hij hj).elim
  | .inr _, .inr hj => GeometricArrow.idArrow (top.C (nodeCast hj η))

/-- Extend the reference transition maps to the tree with the added top level. -/
def extIncR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) {i j : Ordinal.{u}}
    (hij : i ≤ j)
    (ci : PSum (i < ℓ) (i = ℓ)) (cj : PSum (j < ℓ) (j = ℓ)) :
    GeometricArrow K (extR T top i ci) (extR T top j cj) :=
  match ci, cj with
  | .inl _, .inl hj => T.incR hij hj
  | .inl hi, .inr _ => top.incR hi
  | .inr hi, .inl hj => (topCase_bad hi hij hj).elim
  | .inr _, .inr _ => GeometricArrow.idArrow top.R

/-- Read the designated points in the extended tree at a given node. -/
def extCopy (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : α → ((extC T top i c η).vertex Finset.univ).carrier :=
  match c with
  | .inl h => T.copyF i h η
  | .inr h => top.copyF (nodeCast h η)

/-- Read the boundary isomorphism of a node in the extended tree. -/
def extB (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : PrescribedBoundaryIso K (extC T top i c η) (extR T top i c) :=
  match c with
  | .inl h => T.b i h η
  | .inr h => top.b (nodeCast h η)

/-- Select the proper test face of a split in the extended tree. -/
def extTF (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (Order.succ i < ℓ) (Order.succ i = ℓ)) (η : Set.Iio i → Bool) (j : β) :
    {s : Finset (Fin n) // s ≠ Finset.univ} :=
  match c with
  | .inl h => T.testFace i h η j
  | .inr h => top.testFace i h η j

/-- Read the testing points in a child of a split in the extended tree. -/
def extTest (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (Order.succ i < ℓ) (Order.succ i = ℓ)) (η : Set.Iio i → Bool) (cc : Bool) (j : β) :
    ((extC T top (Order.succ i) c (branchSnoc η cc)).vertex (extTF T top i c η j).val).carrier :=
  match c with
  | .inl h => T.test i h η cc j
  | .inr h => top.test i h η cc j

private noncomputable def extendTree {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : 0 < ℓ) (top : T.TopData) :
    StrictTree K D SD L Q μ (Order.succ ℓ) β X PX f := by
  refine {
    C := fun i hi η => extC T top i (topCase hi) η
    R := fun i hi => extR T top i (topCase hi)
    PC := fun i hi η => extPC T top i (topCase hi) η
    PR := fun i hi => extPR T top i (topCase hi)
    C_uniform := fun i hi η => extC_uniform T top i _ η
    R_uniform := fun i hi => extR_uniform T top i _
    incC := fun hij hj η => extIncC T top hij (topCase (hij.trans_lt hj)) (topCase hj) η
    incR := fun hij hj => extIncR T top hij (topCase (hij.trans_lt hj)) (topCase hj)
    incC_pointed := by
      intro i j hij hj η
      generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
      all_goals first
        | exact T.incC_pointed hij h1 η
        | exact top.incC_pointed h0 _
        | exact (topCase_bad h0 hij h1).elim
        | (intro t; ext a; rfl)
    incR_pointed := by
      intro i j hij hj
      generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
      all_goals first
        | exact T.incR_pointed hij h1
        | exact top.incR_pointed h0
        | exact (topCase_bad h0 hij h1).elim
        | (intro t; ext a; rfl)
    incC_refl := by
      intro j hj η
      generalize topCase hj = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.incC_refl h0 η
        | (intro t x; rfl)
    incR_refl := by
      intro j hj
      generalize topCase hj = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.incR_refl h0
        | (intro t x; rfl)
    incC_comp := by
      intro i j k hij hjk hk η
      generalize topCase ((hij.trans hjk).trans_lt hk) = c0; generalize topCase
        (hjk.trans_lt hk) = c1; generalize topCase hk = c2
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
      all_goals first
        | exact T.incC_comp hij hjk h2 η
        | exact top.incC_comp hij h1 (nodeCast h2 η)
        | (intro t x; rfl)
        | exact (topCase_bad h0 hij h1).elim
        | exact (topCase_bad h1 hjk h2).elim
    incR_comp := by
      intro i j k hij hjk hk
      generalize topCase ((hij.trans hjk).trans_lt hk) = c0; generalize topCase
        (hjk.trans_lt hk) = c1; generalize topCase hk = c2
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
      all_goals first
        | exact T.incR_comp hij hjk h2
        | exact top.incR_comp hij h1
        | (intro t x; rfl)
        | exact (topCase_bad h0 hij h1).elim
        | exact (topCase_bad h1 hjk h2).elim
    R_step := by
      intro i hi
      generalize topCase ((Order.le_succ i).trans_lt hi) = c0; generalize topCase hi = c1
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
      all_goals first
        | exact T.R_step i h1
        | exact top.R_step i h1
        | exact (topCase_bad h0 (Order.le_succ i) h1).elim
        | exact ((Order.lt_succ i).ne' (h1.trans h0.symm)).elim
    copyF := fun i hi η => extCopy T top i (topCase hi) η
    copyF_inc := by
      intro i j hij hj η a
      generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
      all_goals first
        | exact T.copyF_inc hij h1 η a
        | exact top.copyF_inc h0 _ a
        | exact (topCase_bad h0 hij h1).elim
        | rfl
    b := fun i hi η => extB T top i (topCase hi) η
    b_pointed := by
      intro i hi η
      generalize topCase hi = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.b_pointed i h0 η
        | exact top.b_pointed _
    b_comm := by
      intro i j hij hj η s hs
      generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
      rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
      all_goals first
        | exact T.b_comm hij h1 η s hs
        | exact top.b_comm h0 (nodeCast h1 η) s hs
        | exact (topCase_bad h0 hij h1).elim
        | (intro x; rfl)
    testFace := fun i hi => extTF T top i (topCase hi)
    test := fun i hi η cc j => extTest T top i (topCase hi) η cc j
    test_same := by
      intro i hi η j
      generalize topCase hi = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.test_same i h0 η j
        | exact top.test_same i h0 η j
    splits := by
      intro i hi η
      generalize topCase hi = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.splits i h0 η
        | exact top.splits i h0 η
    C_root := by
      intro h η
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.C_root h0 η
        | exact (hℓ.ne h0).elim
    R_root := by
      intro h
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.R_root h0
        | exact (hℓ.ne h0).elim
    PC_root := by
      intro h η
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.PC_root h0 η
        | exact (hℓ.ne h0).elim
    PR_root := by
      intro h
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.PR_root h0
        | exact (hℓ.ne h0).elim
    copyF_root := by
      intro h η a
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.copyF_root h0 η a
        | exact (hℓ.ne h0).elim
    b_root := by
      intro h η s hs
      generalize topCase h = c0
      rcases c0 with h0 | h0
      all_goals first
        | exact T.b_root h0 η s hs
        | exact (hℓ.ne h0).elim
  }

theorem infra_12_3_tree_extend {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {SD : StableDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : 0 < ℓ) (top : T.TopData) :
    ∃ T' : StrictTree K D SD L Q μ (Order.succ ℓ) β X PX f, T'.restrict (Order.le_succ ℓ) = T := by
  have hs : ∀ {i : Ordinal.{u}}, i < ℓ → i < Order.succ ℓ := fun h => h.trans_le (Order.le_succ ℓ)
  refine ⟨extendTree T hℓ top, StrictTree.ext_pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi η
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi η
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i j hij hj η
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs (hij.trans_lt hj)) = c0; generalize topCase (hs hj) = c1
    rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h1.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i j hij hj
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs (hij.trans_lt hj)) = c0; generalize topCase (hs hj) = c1
    rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h1.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi η
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi η
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
  · intro i hi η cc j
    dsimp only [StrictTree.restrict, extendTree]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim


end
end AEC
