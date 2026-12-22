/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayAdjacencyProgram
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeSorted

/-! The old graph, marks and leaf counts are shared by all active extensions
of a single degree row. Only the edges at the new active position vary. -/

@[expose] public section

namespace EN.Certificate

/-- The adjacency instruction for one pair in an active extension pattern. -/
def extensionBit {a : ℕ} (adj : Fin a → Fin a → Bool) :
    Fin (a + 1) → Fin (a + 1) → AdjacencyBit a :=
  Fin.snoc (fun i => Fin.snoc (fun j => .fixed (adj i j)) (.choice i))
    (Fin.snoc AdjacencyBit.choice (.fixed false))

theorem extensionBit_read {a : ℕ} (adj : Fin a → Fin a → Bool) (sig : Fin a → Bool)
    (i j : Fin (a + 1)) : (extensionBit adj i j).read sig = extendAdj adj sig i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [extensionBit, extendAdj, AdjacencyBit.read]

/-- Generate degree identity input labels using the checked adjacency program. -/
def programDegreeInputs (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    List (Fin 6 × ReplayLabel) :=
  let a := extendedActiveSize K h
  let program := adjacencyProgram a (extensionBit K.data.adjacent)
  let marks (p : K.Active × K.Active) := (p.1.val, p.2.val)
  let l := Fin.snoc (α := fun _ => Fin 6) K.data.leaves 0
  let leaves := Array.ofFn fun j => (l j).val
  (K.val.1, ReplayLabel.ofLabel (leafExtensionData K h i)) ::
    (extensionSignatures K i).map fun sig =>
      (a, ⟨runAdjacencyProgram program sig.val, marks K.data.firstMark, marks K.data.secondMark,
        leaves⟩)

theorem programDegreeInputs_eq (K : Pattern) (h : size K ≤ 6) (i : K.Active) :
    programDegreeInputs K h i = replayDegreeInputs K h i := by
  simp only [programDegreeInputs, replayDegreeInputs, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro sig _
  have hm := runAdjacencyProgram_eq (extendedActiveSize K h) (extensionBit K.data.adjacent) sig.val
  simp only [extensionBit_read] at hm
  simp only [hm]
  rfl

/-- Check a degree row using adjacency instructions and relabeling witnesses. -/
def degreeRowProgramWitnessOK (targets : Array PatternKey)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow) : Bool :=
  (replayGluingWithWitnesses targets (programDegreeInputs K h i) witnesses).any fun keys =>
    decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k =>
      (k, -1)) =
      replayCollect replayPatternDescending row.terms.toList)

theorem degreeRowWitnessOK_of_program (targets : Array PatternKey)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow)
    (hc : degreeRowProgramWitnessOK targets K h i witnesses row = true) :
    degreeRowWitnessOK targets K h i witnesses row = true := by
  apply degreeRowWitnessOK_of_sorted
  simpa only [degreeRowProgramWitnessOK, degreeRowSortedWitnessOK, programDegreeInputs_eq] using hc

end EN.Certificate
