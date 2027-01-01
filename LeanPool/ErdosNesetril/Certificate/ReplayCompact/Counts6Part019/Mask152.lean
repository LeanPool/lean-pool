/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask152Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check the canonical keys of the six-vertex mask with code 15870 in first-mark slices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount152 : (compactKeysOfMask (15870 : ActiveMask 4)
    (compactStabilizer (15870 : ActiveMask 4))).length = 21 := by
  let m : ActiveMask 4 := 15870
  change (compactKeysOfMask m (compactStabilizer m)).length = 21
  rw [actionsOK152, compactKeysOfMask_grouped]
  unfold groupedMaskKeys
  have connected : (graphFromMask ((4 : Fin 6).val + 2) m.val).Connected := by
    dsimp only [m]
    decide +kernel
  rw [ite_eq_left connected]
  let keys (p : Mark m) : List PatternKey :=
    (markList m).flatMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions152.all (markPrefixOK p q a b) then
        let ties := actions152.filter (markPrefixTie p q a b)
        (leafList 4).filterMap fun l =>
          if ties.all (leafSuffixOK l) then
            some ⟨6, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
          else none
      else []
  change ((markList m).flatMap keys).length = 21
  have firstCount : (((markList m).take 4).flatMap keys).length = 21 := by
    dsimp only [keys, m]
    decide +kernel
  have secondCount : ((((markList m).drop 4).take 4).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have lastCount : (((markList m).drop 8).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have allMarks : (markList m).take 4 ++ ((markList m).drop 4).take 4 ++
      (markList m).drop 8 = markList m := by
    dsimp only [m]
    decide +kernel
  rw [← allMarks]
  simp only [List.flatMap_append, List.length_append, firstCount, secondCount, lastCount,
    Nat.add_zero]

end EN.Certificate.ReplayCompact.Counts6
