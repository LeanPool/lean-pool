/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.EdgeSet

/-!
# Certificates for sets of outgoing edges

Each row lists a node and the bitmap of its successors. The cons rule checks the row against
the executable enumeration in EdgeSet.
-/

@[expose] public section

namespace MarkerExact.Bitmap

/-- An adjacency list with a natural number encoding each successor set. -/
abbrev Graph := List (Node × Nat)

/-- Every supplied adjacency row agrees with enumeration in base k. -/
def Correct (k : Nat) (g : Graph) := ∀ c ∈ g, outgoing k c.1 = c.2

theorem cons_ok {k : Nat} {v : Node} {mask : Nat} {g : Graph}
    (h : outgoing k v = mask) (t : Correct k g) : Correct k ((v, mask)::g) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|m
  · exact h
  exact t _ m

theorem nil_ok {k : Nat} : Correct k [] := by simp [Correct]

end MarkerExact.Bitmap
