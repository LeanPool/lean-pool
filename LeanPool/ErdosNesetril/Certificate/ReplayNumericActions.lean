/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Compute vertex permutation arrays directly. The swap recursion has the same
order as the typed enumeration, and each array is checked against its action
on the graph mask. -/

@[expose] public section

namespace EN.Certificate

/-- Apply a transposition to a natural-number index. -/
def swapIndex (a b i : ℕ) : ℕ :=
  if i = a then b else if i = b then a else i

theorem swapIndex_eq {k : ℕ} (a b i : Fin k) :
    swapIndex a.val b.val i.val = (Equiv.swap a b i).val := by
  by_cases ha : i = a
  · subst i
    simp [swapIndex]
  by_cases hb : i = b
  · subst i
    have h : b.val ≠ a.val := fun he => ha (Fin.ext he)
    simp [swapIndex, h]
  · have ha' : i.val ≠ a.val := fun he => ha (Fin.ext he)
    have hb' : i.val ≠ b.val := fun he => hb (Fin.ext he)
    simp [swapIndex, ha', hb', Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Update a compact action by the specified vertex transposition. -/
def swapCompact {k : ℕ} (a b : Fin k) (p : CompactAction) : CompactAction :=
  ⟨p.images.map (swapIndex a.val b.val),
    Array.ofFn fun i : Fin k => p.inverse[swapIndex a.val b.val i.val]!⟩

theorem swapCompact_eq {k : ℕ} (a b : Fin k) (p : Equiv.Perm (Fin k)) :
    swapCompact a b (compactAction p) = compactAction (Equiv.swap a b * p) := by
  unfold swapCompact compactAction
  congr 1
  · rw [Array.map_ofFn]
    congr 1
    funext i
    exact swapIndex_eq a b (p i)
  · congr 1
    funext i
    rw [swapIndex_eq, getElem!_pos _ _ (by simp), Array.getElem_ofFn]
    rfl

/-- Numerical form of the colour-preserving swap recursion. -/
def compactColourPerms {k : ℕ} (colour : Fin k → ℕ) :
    List (Fin k) → List CompactAction
  | [] => [compactAction (Equiv.refl (Fin k))]
  | a :: tail =>
    let smaller := compactColourPerms colour tail
    smaller ++ (tail.filter fun b => colour a == colour b).flatMap fun b =>
      smaller.map (swapCompact a b)

theorem compactColourPerms_eq {k : ℕ} (colour : Fin k → ℕ) (l : List (Fin k)) :
    compactColourPerms colour l = (colourPerms colour l).map compactAction := by
  induction l with
  | nil => rfl
  | cons a tail ih =>
    simp only [compactColourPerms, colourPerms, List.map_append, List.map_flatMap, ih]
    congr 1
    apply List.flatMap_congr
    intro b _
    simp only [List.map_map, Function.comp_def, swapCompact_eq]

/-- The encoded images of the two marked edges under a compact action. -/
def compactPairImages (k : ℕ) (p : CompactAction) : Array ℕ :=
  (pairs k).map fun (i, j) => pairNumber k p.images[i]! p.images[j]!

theorem compactPairImages_eq {k : ℕ} (p : Equiv.Perm (Fin k)) :
    compactPairImages k (compactAction p) = (Relabelling.ofPerm (pairs k) p).pairImages := rfl

/-- The stabilizer computation operates on arrays throughout. -/
def numericStabilizer {n : Fin 6} (m : ActiveMask n) : List CompactAction :=
  let colours : Array ℕ := Array.ofFn (maskVertexColour m)
  (compactColourPerms (fun i : Fin (n.val + 2) => colours[i.val]'(by simp [colours]))
    (List.finRange (n.val + 2))).filter fun p => remapMask (compactPairImages (n.val + 2) p)
      m.val == m.val

theorem numericStabilizer_eq {n : Fin 6} (m : ActiveMask n) :
    numericStabilizer m = compactStabilizer m := by
  unfold numericStabilizer compactStabilizer fastStabilizer
  simp only [compactColourPerms_eq, List.filter_map, compactPairImages_eq, Function.comp_def]
  apply congrArg (fun l : List (Equiv.Perm (Fin (n.val + 2))) => l.map compactAction)
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

end EN.Certificate
