/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.PatternEncoding

/-! Each pair of vertices contributes either a fixed adjacency bit or one
entry of a signature. Compute the pair indices before traversing the signatures. -/

@[expose] public section

namespace EN.Certificate

/-- A finite instruction for reading or supplying one bit of an adjacency mask. -/
inductive AdjacencyBit (k : ℕ) where
  | fixed (value : Bool)
  | choice (index : Fin k)

/-- Evaluate an adjacency instruction against the supplied mask data. -/
def AdjacencyBit.read {k : ℕ} (sig : Fin k → Bool) : AdjacencyBit k → Bool
  | .fixed b => b
  | .choice i => sig i

/-- Choose the instruction encoding the given graph adjacency position. -/
def adjacencyProgramBit {k : ℕ} (n : Fin 6)
    (a : Fin (n.val + 2) → Fin (n.val + 2) → AdjacencyBit k)
    (i : Fin ((n.val + 2).choose 2)) : AdjacencyBit k :=
  match (pairsAt n)[i.val]? with
  | some (p, q) =>
    if hp : p < n.val + 2 then
      if hq : q < n.val + 2 then a ⟨p, hp⟩ ⟨q, hq⟩ else .fixed false
    else .fixed false
  | none => .fixed false

theorem adjacencyProgramBit_read {k : ℕ} (n : Fin 6)
    (a : Fin (n.val + 2) → Fin (n.val + 2) → AdjacencyBit k)
    (i : Fin ((n.val + 2).choose 2)) (sig : Fin k → Bool) :
    (adjacencyProgramBit n a i).read sig = lookupBit n (fun x y => (a x y).read sig) i := by
  cases h : (pairsAt n)[i.val]? with
  | none => simp [adjacencyProgramBit, lookupBit, h, AdjacencyBit.read]
  | some pq =>
    obtain ⟨p, q⟩ := pq
    by_cases hp : p < n.val + 2 <;> by_cases hq : q < n.val + 2 <;>
      simp [adjacencyProgramBit, lookupBit, h, hp, hq, AdjacencyBit.read]

/-- Generate the instructions for the entire adjacency mask. -/
def adjacencyProgram {k : ℕ} (n : Fin 6)
    (a : Fin (n.val + 2) → Fin (n.val + 2) → AdjacencyBit k) : List (AdjacencyBit k) :=
  List.ofFn (adjacencyProgramBit n a)

/-- Evaluate the adjacency instructions as a single encoded mask. -/
def runAdjacencyProgram {k : ℕ} (program : List (AdjacencyBit k)) (sig : Fin k → Bool) : ℕ :=
  program.foldr (fun b acc => (b.read sig).toNat + 2 * acc) 0

private theorem foldBits_ofFn {k m : ℕ} (bits : Fin m → AdjacencyBit k) (sig : Fin k → Bool) :
    runAdjacencyProgram (List.ofFn bits) sig = Stability.packBits m (fun i => (bits i).read sig)
      := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.ofFn_succ, runAdjacencyProgram, List.foldr_cons, Stability.packBits]
    rw [← runAdjacencyProgram, ih]

theorem runAdjacencyProgram_eq {k : ℕ} (n : Fin 6)
    (a : Fin (n.val + 2) → Fin (n.val + 2) → AdjacencyBit k) (sig : Fin k → Bool) :
    runAdjacencyProgram (adjacencyProgram n a) sig =
      (encodeMaskFast n (fun x y => (a x y).read sig)).val := by
  simp only [adjacencyProgram, foldBits_ofFn, adjacencyProgramBit_read, encodeMaskFast]

end EN.Certificate
