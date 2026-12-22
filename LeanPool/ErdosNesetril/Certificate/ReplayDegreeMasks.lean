/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! The adjacency masks of the active extensions in a degree identity
only depend on the position of attachment and the original graph mask. -/

@[expose] public section

namespace EN.Certificate

/-- Compute the active extension masks in the order of the reference recipe. -/
def degreeMasksAt (n : Fin 6) (h : n.val < 5) (m : ActiveMask n) (i : Fin (n.val + 2)) : List ℕ :=
  let next : Fin 6 := ⟨n.val + 1, by omega⟩
  let program := adjacencyProgram next (extensionBit (maskAdj m))
  (signatureList (n.val + 2)).filterMap fun s =>
    if s i then some (runAdjacencyProgram program s) else none

/-- A checked extension-mask row can be used with every choice of marks
and attachments on the same active graph. -/
structure CheckedDegreeMasks where
  /-- The active-size index before adjoining a vertex. -/
  level : Fin 6
  smaller : level.val < 5
  /-- The active mask of the graph being extended. -/
  mask : ActiveMask level
  /-- The marked vertex at which the degree identity is applied. -/
  vertex : Fin (level.val + 2)
  /-- The stored active masks of the admissible extensions. -/
  masks : List ℕ
  verified : degreeMasksAt level smaller mask vertex = masks

/-- Construct the degree identity input labels from the checked active mask data. -/
def degreeInputsFromMasks (K : Pattern) (h : size K ≤ 6) (i : K.Active) (masks : List ℕ) :
    List (Fin 6 × ReplayLabel) :=
  let a := extendedActiveSize K h
  let marks (p : K.Active × K.Active) := (p.1.val, p.2.val)
  let l := Fin.snoc (α := fun _ => Fin 6) K.data.leaves 0
  let leaves := Array.ofFn fun j => (l j).val
  (K.val.1, ReplayLabel.ofLabel (leafExtensionData K h i)) ::
    masks.map fun m => (a, ⟨m, marks K.data.firstMark, marks K.data.secondMark, leaves⟩)

private theorem degreeInputsFromMasks_eq (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (hs : K.val.1.val < 5) :
    degreeInputsFromMasks K h i (degreeMasksAt K.val.1 hs K.data.mask i) = programDegreeInputs K
      h i := by
  simp only [degreeInputsFromMasks, degreeMasksAt, programDegreeInputs, extensionSignatures,
    List.cons.injEq, true_and, List.map_filterMap]
  congr 1
  funext f
  split <;> rfl

private theorem CheckedDegreeMasks.inputs_eq (d : CheckedDegreeMasks) (K : Pattern)
    (h : size K ≤ 6) (i : K.Active)
    (hv : K.val.1.val = d.level.val ∧ K.data.mask.val = d.mask.val ∧ i.val = d.vertex.val) :
    degreeInputsFromMasks K h i d.masks = programDegreeInputs K h i := by
  obtain ⟨level, smaller, mask, vertex, masks, verified⟩ := d
  have hl : level = K.val.1 := Fin.ext hv.1.symm
  subst level
  have hm : mask = K.data.mask := Fin.ext hv.2.1.symm
  have hi : vertex = i := Fin.ext hv.2.2.symm
  subst mask
  subst vertex
  change degreeInputsFromMasks K h i masks = programDegreeInputs K h i
  rw [← verified, degreeInputsFromMasks_eq]

/-- Replay a degree row using previously checked masks and relabellings. -/
def degreeRowCachedMasksOK (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) : Bool :=
  if K.val.1.val = data.level.val ∧ K.data.mask.val = data.mask.val ∧ i.val = data.vertex.val then
    (replayMaskMoveKeys (degreeInputsFromMasks K h i data.masks) witnesses).any fun keys =>
      decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k =>
        (k, -1)) =
        replayCollect replayPatternDescending row.terms.toList)
  else false

theorem replayDegreeOK_of_cachedMasks (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) (hc : degreeRowCachedMasksOK K h i data witnesses row = true) :
    replayDegreeOK K h i row = true := by
  unfold degreeRowCachedMasksOK at hc
  split at hc
  · rename_i hv
    apply replayDegreeOK_of_maskMoves K h i witnesses row
    rw [data.inputs_eq K h i hv] at hc
    exact hc
  · contradiction

end EN.Certificate
