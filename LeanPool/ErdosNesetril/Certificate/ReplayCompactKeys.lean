/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayPatternCatalogue

/-! Check canonical keys with each stabilizer computed once per graph mask. -/

@[expose] public section

namespace EN.Certificate

/-- Stored images and inverse images of one automorphism. -/
structure CompactAction where
  /-- The image of each active vertex, indexed by its original position. -/
  images : Array ℕ
  /-- The original position of each vertex, indexed by its image. -/
  inverse : Array ℕ
  deriving DecidableEq

/-- Store a finite permutation and its inverse as indexed arrays. -/
def compactAction {a : ℕ} (p : Equiv.Perm (Fin a)) : CompactAction :=
  ⟨Array.ofFn (fun i => (p i).val), Array.ofFn (fun i => (p.symm i).val)⟩

/-- Key calculation using only the stored image arrays of an automorphism. -/
def compactKey {n : Fin 6} (T : LabelledPattern (n.val + 2)) (p : CompactAction) : List ℕ :=
  let pm := fun (x y : Fin (n.val + 2)) => pairNumber (n.val + 2) p.images[x.val]! p.images[y.val]!
  let a := pm T.firstMark.1 T.firstMark.2
  let b := pm T.secondMark.1 T.secondMark.2
  [T.mask.val, min a b, max a b] ++
    List.ofFn (fun i : Fin (n.val + 2) => (T.leaves (Fin.ofNat _ p.inverse[i.val]!)).val)

theorem compactKey_eq {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (p : Equiv.Perm (Fin (n.val + 2))) :
    compactKey T (compactAction p) = keyWithMask T T.mask p := by
  have himage (i : Fin (n.val + 2)) : (compactAction p).images[i.val]! = (p i).val := by
    simp only [compactAction]
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
  have hinv (i : Fin (n.val + 2)) : (compactAction p).inverse[i.val]! = (p.symm i).val := by
    simp only [compactAction]
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
  simp only [compactKey, keyWithMask, himage, hinv, Fin.ofNat_val_eq_self]
  rfl

/-- Executable action tables, with the original stabilizer order. -/
def compactStabilizer {n : Fin 6} (m : ActiveMask n) : List CompactAction :=
  (fastStabilizer m).map compactAction

/-- Check the permutations with one fixed initial swap in isolation. -/
def compactStabilizerBranch {n : Fin 6} (m : ActiveMask n)
    (swap : Equiv.Perm (Fin (n.val + 2))) (tail : List (Fin (n.val + 2))) :
    List CompactAction :=
  let colours : Array ℕ := Array.ofFn (maskVertexColour m)
  (((colourPerms (fun i : Fin (n.val + 2) => colours[i.val]'(by simp [colours])) tail).map
    (fun p => swap * p)).filter (fun p => permuteMaskFast m p == m)).map compactAction

theorem compactStabilizer_branches {n : Fin 6} (m : ActiveMask n)
    (a : Fin (n.val + 2)) (tail : List (Fin (n.val + 2)))
    (h : List.finRange (n.val + 2) = a :: tail) :
    compactStabilizer m = compactStabilizerBranch m 1 tail ++
      (tail.filter fun b => maskVertexColour m a == maskVertexColour m b).flatMap
        (fun b => compactStabilizerBranch m (Equiv.swap a b) tail) := by
  simp only [compactStabilizer, fastStabilizer, h, colourPerms, compactStabilizerBranch,
    List.filter_append, List.map_append, List.filter_flatMap, List.map_flatMap,
    one_mul, List.map_id_fun', id_eq, Array.getElem_ofFn]

/-- Enumerate canonical keys using supplied actions. The caller checks the
actions against `compactStabilizer`. -/
def compactKeysOfMask {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction) : List
    PatternKey :=
  if (graphFromMask (n.val + 2) m.val).Connected then
    let marks := markList m
    let leaves := leafList n
    marks.flatMap fun p => marks.flatMap fun q => leaves.filterMap fun l =>
      let T : LabelledPattern (n.val + 2) := ⟨m, p.val, q.val, l.val⟩
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions.all (fun s => decide (keyWithMask T m (Equiv.refl _) ≤ compactKey T s))
        then
        some ⟨n.val + 2, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
      else none
  else []

theorem compactKeysOfMask_eq {n : Fin 6} (m : ActiveMask n) (hmin : ∀ p, m ≤ permuteMask m p)
    (actions : List CompactAction) (h : compactStabilizer m = actions) :
    compactKeysOfMask m actions = (fastPatternsOfMask m hmin).map serialize := by
  subst actions
  unfold compactKeysOfMask fastPatternsOfMask patternsOfMask
  split <;> rename_i hconn
  · simp only [List.map_flatMap, List.map_filterMap, Function.comp_def,
    compactStabilizer,
      List.all_map, compactKey_eq]
    apply List.flatMap_congr
    intro p _
    apply List.flatMap_congr
    intro q _
    apply List.filterMap_congr rfl
    intro l _
    split <;> split <;> simp_all [serialize]
  · simp

/-- The serialized catalogue, computed from the individual graph masks. -/
def compactCatalogue {n : Fin 6} (masks : List (ActiveMask n)) : List PatternKey :=
  masks.flatMap fun m => compactKeysOfMask m (compactStabilizer m)

theorem compactCatalogue_eq {n : Fin 6} (masks : List (ActiveMask n))
    (hmin : ∀ m ∈ masks, ∀ p, m ≤ permuteMask m p) :
    compactCatalogue masks = (fastPatternsAt masks hmin).map serialize := by
  let f := fun m : ActiveMask n => compactKeysOfMask m (compactStabilizer m)
  have he : masks.attach.flatMap (fun m => f m.val) = masks.flatMap f := by
    simpa only [List.flatMap_map, Function.comp_def] using
      congrArg (fun l => l.flatMap f) (List.attach_map_subtype_val masks)
  change masks.flatMap f = _
  unfold fastPatternsAt
  rw [← he, List.map_flatMap]
  apply List.flatMap_congr
  intro m _
  exact compactKeysOfMask_eq m.val (hmin m.val m.property) _ rfl

theorem mem_compactCatalogue {n : Fin 6} (catalogue : ReplayCatalogue n)
    (T : LabelledPattern (n.val + 2)) (ht : T.valid) :
    serialize (⟨⟨n, T⟩, ht⟩ : Pattern) ∈ compactCatalogue catalogue.masks := by
  rw [compactCatalogue_eq _ catalogue.minimum]
  exact List.mem_map.mpr ⟨⟨⟨n, T⟩, ht⟩,
    mem_fastPatternsAt _ _ catalogue.cover T ht, rfl⟩

theorem length_compactCatalogue {n : Fin 6} (masks : List (ActiveMask n)) :
    (compactCatalogue masks).length =
      (masks.map fun m => (compactKeysOfMask m (compactStabilizer m)).length).sum := by
  induction masks with
  | nil => rfl
  | cons m ms ih =>
    simp only [compactCatalogue, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

end EN.Certificate
