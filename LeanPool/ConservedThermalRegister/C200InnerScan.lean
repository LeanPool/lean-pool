/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BookRuntime

/-! # Observable finite native hit, pair-rival and least-index scans -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k m : ℕ}

/-- Eager Boolean disjunction with one membership query at each visited entry.
Stores the flag as well as the executed unit-query count. -/
def anyScan {X : Type*} (p : X → Bool) : List X → Bool × ℕ
  | [] => (false, 0)
  | a :: xs =>
    let v := anyScan p xs
    (p a || v.1, v.2 + 1)

/-- The traversal costs exactly the input length and tests the full existential
condition, regardless of duplicated spatial shifts. -/
theorem anyScan_spec {X : Type*} (p : X → Bool) (l : List X) :
    ((anyScan p l).1 = true ↔ ∃ x ∈ l, p x = true) ∧ (anyScan p l).2 = l.length := by
  induction l with
  | nil => simp [anyScan]
  | cons x l ih => simp [anyScan, ih.1, ih.2, List.mem_cons, exists_or, or_and_right]

/-- One clear carry readout test; side and scalar retained-atom membership is
a precomputed Boolean table. The same operation is used in the rival test. -/
def flagged (keep : Side L k → G L → Bool) (v h : Bundle L k) (x : G L) :=
  keep (differences (v - h)) (v 0 - h 0 - x)

/-- Single-scan hard acceptance on a native ordered vector. -/
def one (keep : Side L k → G L → Bool) (allow : List (Bundle L k)) (v : Bundle L k)
    (x : G L) :=
  anyScan (fun h => flagged keep v h x) allow

/-- The concrete test agrees with the exact semantic acceptance set, including
all nonunique and out-of-radius inputs. -/
theorem one_spec (A : Side L k → Finset (G L)) (keep : Side L k → G L → Bool)
    (hk : ∀ s x, keep s x = true ↔ x ∈ A s) (allow : List (Bundle L k)) (v : Bundle L k)
    (x : G L) :
    ((one keep allow v x).1 = true ↔ x ∈ hits A allow.toFinset v) ∧
      (one keep allow v x).2 = allow.length :=
  by
  refine ⟨?_, (anyScan_spec _ _).2⟩
  rw [one, (anyScan_spec _ _).1, mem_hits]
  simp only [List.mem_toFinset, flagged, hk]

/-- Every ordered pair of possible raw carries, including their difference 0.
Duplicates may be retained: Boolean acceptance does not double-count an atom. -/
def pairs (allow : List (Bundle L k)) : List (Bundle L k) :=
  allow.flatMap fun a => allow.map fun b => b - a

/-- The exact same difference set as the proof, with no exponential search
over an infinite lattice. -/
theorem pairs_spec (allow : List (Bundle L k)) :
    (pairs allow).toFinset = carryDiff allow.toFinset ∧
      (pairs allow).length = allow.length ^ 2 :=
  by
  refine ⟨?_, ?_⟩
  · ext x; simp [pairs, carryDiff]
  · induction allow using List.reverseRecOn with
    | nil => simp [pairs]
    | append_singleton as a
      ih =>
      simp only [pairs, List.flatMap_append, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_nil, List.append_nil, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil]
      simp [List.length_flatMap, Nat.pow_two, Nat.mul_add, Nat.add_mul]

/-- Full scan in increasing index order. It uses only the observed packet
and the Boolean native fiber and carry tables, never the hidden raw rows. -/
def hardScan (c : Fin m → G L) (keep : Side L k → G L → Bool) (allow : List (Bundle L k))
    (v : Bundle L k) : Option (Fin m) :=
  (List.finRange m).find? fun i => (one keep allow v (c i)).1

/-- The executable order and the proof's exact minimum-index tie rule agree
on every original observation. -/
theorem hardScan_exact (c : Fin m → G L) (A : Side L k → Finset (G L))
    (keep : Side L k → G L → Bool) (hk : ∀ s x, keep s x = true ↔ x ∈ A s)
    (allow : List (Bundle L k)) (v : Bundle L k) :
    hardScan c keep allow v = hardIndex c A allow.toFinset v := by
  classical
  let S := univ.filter fun i : Fin m => c i ∈ hits A allow.toFinset v
  have br (i : Fin m) : (one keep allow v (c i)).1 = true ↔ i ∈ S := by
    simp [S, (one_spec A keep hk allow v (c i)).1]
  change (List.finRange m).find? _ = if h : S.Nonempty then some (S.min' h) else none
  split
  next h =>
    let a := S.min' h
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨(br a).mpr (min'_mem S h), a.val, by simp, by simp [a], ?_⟩
    intro j hj
    have jj : j < m := lt_trans hj a.isLt
    rw [Bool.not_eq_true']; apply Bool.eq_false_iff.mpr
    intro yes
    have inside : (⟨j, jj⟩ : Fin m) ∈ S := (br _).mp (by simpa using yes)
    have le := min'_le S _ inside
    exact (Nat.not_lt_of_ge (show a.val ≤ j from le)) hj
  next h =>
    apply List.find?_eq_none.mpr
    intro i _ yes; exact h ⟨i, (br i).mp yes⟩

end C200.Coding.InnerScan
