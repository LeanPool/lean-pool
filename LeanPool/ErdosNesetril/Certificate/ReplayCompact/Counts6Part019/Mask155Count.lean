/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask155Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check the canonical keys of the complete six-vertex mask in first-mark slices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount155 : (compactKeysOfMask (32767 : ActiveMask 4)
    (compactStabilizer (32767 : ActiveMask 4))).length = 10 := by
  let m : ActiveMask 4 := 32767
  change (compactKeysOfMask m (compactStabilizer m)).length = 10
  rw [actionsOK155, compactKeysOfMask_grouped]
  unfold groupedMaskKeys
  have connected : (graphFromMask ((4 : Fin 6).val + 2) m.val).Connected := by
    dsimp only [m]
    decide +kernel
  rw [ite_eq_left connected]
  let keys (p : Mark m) : List PatternKey :=
    (markList m).flatMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions155.all (markPrefixOK p q a b) then
        let ties := actions155.filter (markPrefixTie p q a b)
        (leafList 4).filterMap fun l =>
          if ties.all (leafSuffixOK l) then
            some ⟨6, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
          else none
      else []
  change ((markList m).flatMap keys).length = 10
  have firstCount : (((markList m).take 5).flatMap keys).length = 10 := by
    dsimp only [keys, m]
    decide +kernel
  have secondCount : ((((markList m).drop 5).take 5).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have lastCount : (((markList m).drop 10).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have allMarks : (markList m).take 5 ++ ((markList m).drop 5).take 5 ++
      (markList m).drop 10 = markList m := by
    dsimp only [m]
    decide +kernel
  rw [← allMarks]
  simp only [List.flatMap_append, List.length_append, firstCount, secondCount, lastCount,
    Nat.add_zero]

end EN.Certificate.ReplayCompact.Counts6
