/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the stabilizer and compact canonical-key count for one graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 7100, in enumeration order. -/
def actions144 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩,
  ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩,
  ⟨#[2, 4, 0, 5, 1, 3], #[2, 4, 0, 5, 1, 3]⟩,
  ⟨#[3, 1, 5, 0, 4, 2], #[3, 1, 5, 0, 4, 2]⟩,
  ⟨#[3, 5, 1, 4, 0, 2], #[4, 2, 5, 0, 3, 1]⟩,
  ⟨#[4, 2, 5, 0, 3, 1], #[3, 5, 1, 4, 0, 2]⟩,
  ⟨#[4, 5, 2, 3, 0, 1], #[4, 5, 2, 3, 0, 1]⟩,
  ⟨#[5, 3, 4, 1, 2, 0], #[5, 3, 4, 1, 2, 0]⟩,
  ⟨#[5, 4, 3, 2, 1, 0], #[5, 4, 3, 2, 1, 0]⟩
]

private theorem actions144Branch0 :
    compactStabilizerBranch (7100 : ActiveMask 4) 1 [1, 2, 3, 4, 5] =
      actions144.take 2 := by
  decide +kernel

private theorem actions144Branch1 :
    compactStabilizerBranch (7100 : ActiveMask 4) (Equiv.swap 0 1) [1, 2, 3, 4, 5] =
      (actions144.drop 2).take 2 := by
  decide +kernel

private theorem actions144Branch2 :
    compactStabilizerBranch (7100 : ActiveMask 4) (Equiv.swap 0 2) [1, 2, 3, 4, 5] =
      (actions144.drop 4).take 2 := by
  decide +kernel

private theorem actions144Branch3 :
    compactStabilizerBranch (7100 : ActiveMask 4) (Equiv.swap 0 3) [1, 2, 3, 4, 5] =
      (actions144.drop 6).take 2 := by
  decide +kernel

private theorem actions144Branch4 :
    compactStabilizerBranch (7100 : ActiveMask 4) (Equiv.swap 0 4) [1, 2, 3, 4, 5] =
      (actions144.drop 8).take 2 := by
  decide +kernel

private theorem actions144Branch5 :
    compactStabilizerBranch (7100 : ActiveMask 4) (Equiv.swap 0 5) [1, 2, 3, 4, 5] =
      (actions144.drop 10).take 2 := by
  decide +kernel

theorem actionsOK144 : compactStabilizer (7100 : ActiveMask 4) = actions144 := by
  rw [compactStabilizer_branches _ 0 [1, 2, 3, 4, 5] (by decide +kernel)]
  have colours : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
      (fun b => maskVertexColour (7100 : ActiveMask 4) 0 ==
        maskVertexColour (7100 : ActiveMask 4) b) = [1, 2, 3, 4, 5] := by
    decide +kernel
  rw [colours]
  simp only [List.flatMap_cons, List.flatMap_nil, actions144Branch0, actions144Branch1,
    actions144Branch2, actions144Branch3, actions144Branch4, actions144Branch5]
  rfl

theorem maskCount144 : (compactKeysOfMask (7100 : ActiveMask 4)
    (compactStabilizer (7100 : ActiveMask 4))).length = 35 := by
  let m : ActiveMask 4 := 7100
  change (compactKeysOfMask m (compactStabilizer m)).length = 35
  rw [actionsOK144, compactKeysOfMask_grouped]
  unfold groupedMaskKeys
  have connected : (graphFromMask ((4 : Fin 6).val + 2) m.val).Connected := by
    dsimp only [m]
    decide +kernel
  rw [ite_eq_left connected]
  let keys (p : Mark m) : List PatternKey :=
    (markList m).flatMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions144.all (markPrefixOK p q a b) then
        let ties := actions144.filter (markPrefixTie p q a b)
        (leafList 4).filterMap fun l =>
          if ties.all (leafSuffixOK l) then
            some ⟨6, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
          else none
      else []
  change ((markList m).flatMap keys).length = 35
  have firstCount : (((markList m).take 3).flatMap keys).length = 35 := by
    dsimp only [keys, m]
    decide +kernel
  have secondCount : ((((markList m).drop 3).take 3).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have lastCount : (((markList m).drop 6).flatMap keys).length = 0 := by
    dsimp only [keys, m]
    decide +kernel
  have allMarks : (markList m).take 3 ++ ((markList m).drop 3).take 3 ++
      (markList m).drop 6 = markList m := by
    dsimp only [m]
    decide +kernel
  rw [← allMarks]
  simp only [List.flatMap_append, List.length_append, firstCount, secondCount, lastCount,
    Nat.add_zero]

/-- The automorphisms of the active graph with mask 7101, in enumeration order. -/
def actions145 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK145 : compactStabilizer (7101 : ActiveMask 4) = actions145 := by
  decide +kernel

theorem maskCount145 : (compactKeysOfMask (7101 : ActiveMask 4)
    (compactStabilizer (7101 : ActiveMask 4))).length = 196 := by
  let m : ActiveMask 4 := 7101
  change (compactKeysOfMask m (compactStabilizer m)).length = 196
  rw [actionsOK145, compactKeysOfMask_grouped]
  unfold groupedMaskKeys
  have connected : (graphFromMask ((4 : Fin 6).val + 2) m.val).Connected := by
    dsimp only [m]
    decide +kernel
  rw [ite_eq_left connected]
  let keys (p : Mark m) : List PatternKey :=
    (markList m).flatMap fun q =>
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      if a ≤ b ∧ actions145.all (markPrefixOK p q a b) then
        let ties := actions145.filter (markPrefixTie p q a b)
        (leafList 4).filterMap fun l =>
          if ties.all (leafSuffixOK l) then
            some ⟨6, m.val, a, b, Array.ofFn (fun i => (l.val i).val)⟩
          else none
      else []
  change ((markList m).flatMap keys).length = 196
  have firstCount : (((markList m).take 3).flatMap keys).length = 142 := by
    dsimp only [keys, m]
    decide +kernel
  have secondCount : ((((markList m).drop 3).take 3).flatMap keys).length = 32 := by
    dsimp only [keys, m]
    decide +kernel
  have lastCount : (((markList m).drop 6).flatMap keys).length = 22 := by
    dsimp only [keys, m]
    decide +kernel
  have allMarks : (markList m).take 3 ++ ((markList m).drop 3).take 3 ++
      (markList m).drop 6 = markList m := by
    dsimp only [m]
    decide +kernel
  rw [← allMarks]
  simp only [List.flatMap_append, List.length_append, firstCount, secondCount, lastCount]

end EN.Certificate.ReplayCompact.Counts6
