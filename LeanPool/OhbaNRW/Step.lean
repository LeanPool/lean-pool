/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Final

/-!
# The minimal-counterexample step

`colourable_of_exact`: a complete multipartite graph with exactly `k` parts, at most `2k+1`
vertices and lists of size at least `k`, all of whose smaller vertex sets satisfy Ohba's
statement, is colourable. A counterexample gives a `MinCex`, which can be taken with maximal
lists (`MinCex.exists_maximal`), contradicting `MinCex.false_of_maximal`.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

omit [DecidableEq C] [DecidableEq V] in
/-- **The minimal-counterexample step.** -/
theorem colourable_of_exact [Nonempty C] (p : V → ℕ) (S : Finset V) (L : V → Finset C) (k : ℕ)
    (IH : OhbaBelow p #S C) (hk : numParts p S = k) (hS : #S ≤ 2 * k + 1)
    (hL : ∀ v ∈ S, k ≤ #(L v)) : Colourable p S L := by
  classical
  by_contra hcon
  have h : MinCex p S L k := ⟨IH, hk, hS, hL, hcon⟩
  obtain ⟨L', hL', -, hmax⟩ := h.exists_maximal
  exact hL'.false_of_maximal hmax

end OhbaNRW
