/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalRate

/-! # Fidelity of all contiguous physical triple generators across patch boundaries -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
/-- The original contiguous signed 2,-1,2 generator starting at site j of the full array. -/
def triple (N j : ℕ) (k : Fin N) : ℤ :=
  trip (delta k.val) j
/-- Appending zero coordinates preserves a triple wholly inside the first segment. -/
private theorem triple_left (A B j : ℕ) (h : j + 2 < A) :
    Fin.append (triple A j) (0 : Fin B → ℤ) = triple (A + B) j :=
  by
  funext i; apply Fin.addCases (motive := fun i => _ = _) _ _ i
  · intro k; simp [triple, trip, delta]
  · intro k; simp [triple, trip, delta]; split_ifs <;> omega
/-- Every original triple of the tail is the full-register triple at its shifted start. -/
private theorem triple_right (A B j : ℕ) :
    Fin.append (0 : Fin A → ℤ) (triple B j) = triple (A + B) (A + j) :=
  by
  funext i; apply Fin.addCases (motive := fun i => _ = _) _ _ i
  · intro k; simp [triple, trip, delta]; split_ifs <;> omega
  · intro k; simp [triple, trip, delta, Nat.add_assoc]

private theorem crossing_lift (n : ℕ) (ns : List ℕ) (x : Crossing ns) :
    ∃ y : Crossing (n :: ns),
      crossingCol (n :: ns) y = Fin.append (0 : Fin (n + 3) → ℤ) (crossingCol ns x) :=
  by
  rcases x with ⟨j, b⟩
  let jj : Fin ((n :: ns).length - 1) := ⟨j.val + 1, by have := j.isLt; simp; omega⟩
  refine ⟨(jj, b), ?_⟩
  have tailTwo : 2 ≤ lengthSum (ns.take (j.val + 1)) := by
    cases ns with
    | nil => have := j.isLt; simp at this
    | cons h t => simp [lengthSum]; omega
  change
    triple (n + 3 + lengthSum ns) (lengthSum ((n :: ns).take ((j.val + 1) + 1)) - 2 + b.val) =
      Fin.append (0 : Fin (n + 3) → ℤ)
        (triple (lengthSum ns) (lengthSum (ns.take (j.val + 1)) - 2 + b.val))
  rw [triple_right]
  congr 1
  simp only [List.take_succ_cons]
  change
    n + 3 + lengthSum (ns.take (j.val + 1)) - 2 + b.val =
      n + 3 + (lengthSum (ns.take (j.val + 1)) - 2 + b.val)
  omega

/-- Every native adjacent triple at every legal start occurs in the complete proposal bank,
including the two interface starts. This is actual vector equality on all raw sites, not
just equality of counts or of a quadratic comparison statistic. -/
theorem all_triples (ns : List ℕ) (j : ℕ) (hj : j + 2 < lengthSum ns) :
    ∃ i : Label ns ⊕ Crossing ns,
      Sum.elim (col ns) (crossingCol ns) i = triple (lengthSum ns) j :=
  by
  induction ns generalizing j with
  | nil => simp [lengthSum] at hj
  | cons n ns ih =>
    have h : j + 2 < n + 3 + lengthSum ns := hj
    by_cases le : j + 2 < n + 3
    · let c : Column n := Sum.inl ⟨j, by omega⟩
      refine ⟨.inl (.inl c), ?_⟩
      exact triple_left (n + 3) _ j le
    by_cases late : n + 3 ≤ j
    · obtain ⟨i, s⟩ := ih (j - (n + 3)) (by omega)
      have jo : n + 3 + (j - (n + 3)) = j := by omega
      cases i with
      | inl i =>
        change col ns i = _ at s
        refine ⟨.inl (.inr i), ?_⟩
        change Fin.append (0 : Fin (n + 3) → ℤ) (col ns i) = triple (n + 3 + lengthSum ns) j
        rw [s, triple_right, jo]
      | inr i =>
        change crossingCol ns i = _ at s
        obtain ⟨k, hk⟩ := crossing_lift n ns i
        refine ⟨.inr k, ?_⟩
        change crossingCol (n :: ns) k = triple (n + 3 + lengthSum ns) j
        rw [hk, s, triple_right, jo]
    · have nspos : 0 < ns.length := by
        cases ns with
        | nil => simp [lengthSum] at h; omega
        | cons => simp
      let k : Crossing (n :: ns) := (⟨0, by simp; omega⟩, ⟨j - (n + 1), by omega⟩)
      refine ⟨.inr k, ?_⟩
      change
        triple (n + 3 + lengthSum ns) (lengthSum ((n :: ns).take 1) - 2 + (j - (n + 1))) =
          triple _ j
      congr 1
      simp [lengthSum]; omega
end C200.Physical.Patch.Array
