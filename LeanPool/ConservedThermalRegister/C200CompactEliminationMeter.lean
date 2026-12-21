/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactRowMeter

/-! # Complete dense elimination memory meter, independent of the field-operation meter -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- A complete padded record traversed by a pivot scan, then optionally copied. -/
def rowWidth (w n : Nat) := (n + 1) * (w + 2)

/-- Reference dot product in increasing column order. The field instantiation
of the outer decoder will identify this list sum with its native finite sum. -/
def dotReference (op : Ops A) (v x : Vector A n) : A :=
  (List.ofFn (fun i : Fin n => op.mul v[i] x[i])).foldr op.add op.zero

/-- Read both matrix operands by paid scans and materialize every product
before one contiguous sum pass over the fresh records. -/
def dotWords (w : Nat) (op : Ops A) (v x : Vector A n) : A × Nat :=
  let products := assemble w n fun i =>
    let a := read w v i op.zero
    let b := read w x i op.zero
    (op.mul a.1 b.1, a.2 + b.2)
  (products.1.toList.foldr op.add op.zero, products.2 + 2 * rowWidth w n)

/-- Explicit coefficient-bank work for the dot/back-substitution scan. -/
def dotCap (w n : Nat) : Nat :=
  n * (2 * readCap w n + w + 2) + 1 + n * (w + 2) + n * (n + 1) + 2 * rowWidth w n

theorem dotWords_ok (w : Nat) (op : Ops A) (v x : Vector A n) :
    (dotWords w op v x).1 = dotReference op v x ∧ (dotWords w op v x).2 ≤ dotCap w n := by
  have vr (i : Fin n) := read_ok w v i op.zero
  have xr (i : Fin n) := read_ok w x i op.zero
  constructor
  · simp only [dotWords, dotReference, assemble_data, (vr _).1, (xr _).1, Vector.toList_ofFn]
  · apply Nat.add_le_add_right
    apply assemble_cost
    intro i
    have a := (vr i).2
    have b := (xr i).2
    dsimp only
    omega

/-- Read every surviving coefficient to make the fixed tail bank. -/
def tailWords (w : Nat) (op : Ops A) (v : Vector A (n + 1)) : Vector A n × Nat :=
  assemble w n (fun i => read w v i.succ op.zero)

/-- Paid copying/assembly of a vector from any target-width bank. -/
def copyCap (w target source : Nat) : Nat :=
  target * (readCap w source + w + 2) + 1 + target * (w + 2) + target * (target + 1)

theorem tailWords_ok (w : Nat) (op : Ops A) (v : Vector A (n + 1)) :
    (tailWords w op v).1 = Vector.ofFn (fun i : Fin n => v[i.succ]) ∧
    (tailWords w op v).2 ≤ copyCap w n (n + 1) := by
  constructor
  · simp [tailWords, assemble_data, (read_ok _ _ _ _).1]
  · exact assemble_cost _ _ _ _ fun i => (read_ok w v i.succ op.zero).2

/-- Write the new leading word and then the actually scanned smaller answer. -/
def prependWords (w : Nat) (op : Ops A) (head : A) (v : Vector A n) : Vector A (n + 1) × Nat :=
  assemble w (n + 1) (Fin.cases (head, 0) fun i => read w v i op.zero)

theorem prependWords_ok (w : Nat) (op : Ops A) (x : A) (v : Vector A n) :
    (prependWords w op x v).1 = Vector.ofFn (Fin.cases x fun i => v[i]) ∧
    (prependWords w op x v).2 ≤ copyCap w (n + 1) n := by
  constructor
  · rw [prependWords, assemble_data]
    congr 1
    funext i
    revert i
    apply Fin.cases
    · rfl
    · intro i; exact (read_ok w v i op.zero).1
  · apply assemble_cost
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ i => exact (read_ok w v i op.zero).2

/-- Traverse every row until its paid first-column sample is nonzero.
The traversal is conservatively charged for the entire record at each step. -/
def findPivot (w : Nat) (op : Ops A) : List (Equation A (n + 1)) → Option (Equation A (n + 1)) × Nat
  | [] => (none, 1)
  | r :: rs =>
    let a := read w r.coeff 0 op.zero
    let tag := a.2 + rowWidth w (n + 1) + 1
    if op.nonzero a.1 then (some r, tag)
    else let old := findPivot w op rs; (old.1, old.2 + tag)

/-- Price scanning up to every row including its address and payload. -/
def pivotCap (w n rows : Nat) : Nat :=
  rows * (readCap w (n + 1) + rowWidth w (n + 1) + 1) + 1

theorem findPivot_ok (w : Nat) (op : Ops A) (rows : List (Equation A (n + 1))) :
    (findPivot w op rows).1 = rows.find? (fun r => op.nonzero r.coeff[0]) ∧
    (findPivot w op rows).2 ≤ pivotCap w n rows.length := by
  induction rows with
  | nil => simp [findPivot, pivotCap]
  | cons r rs ih =>
    obtain ⟨bits, cost⟩ := read_ok w r.coeff (0 : Fin (n + 1)) op.zero
    have q := ih.2
    dsimp only [pivotCap] at q
    cases nz : op.nonzero r.coeff[0]
    all_goals simp [findPivot, bits, nz, ih.1, pivotCap, Nat.add_mul]
    all_goals omega

/-- Copy all reduced rows (or all dropped rows), charging the full region
that will represent the next matrix. -/
def nextRows (w : Nat) (op : Ops A) (pivot : Option (Equation A (n + 1)))
    (rows : List (Equation A (n + 1))) : List (Equation A n) × Nat :=
  store (rowWidth w n) (rows.map fun r => match pivot with
    | some p => reduceWords w op p r
    | none => dropWords w op r)

/-- Reference data of the row sweep, independent of layout/index expenses. -/
def nextReference (op : Ops A) (pivot : Option (Equation A (n + 1)))
    (rows : List (Equation A (n + 1))) : List (Equation A n) :=
  rows.map fun r => match pivot with
    | some p => reduceReference op p r
    | none => ⟨Vector.ofFn (fun i : Fin n => r.coeff[i.succ]), r.rhs⟩

/-- All reads, writes and word widths in a sweep. -/
def sweepCap (w n rows : Nat) : Nat :=
  rows * (rowReductionCap w n + rowWidth w n + 2) + 1

theorem nextRows_ok (w : Nat) (op : Ops A) (pivot : Option (Equation A (n + 1)))
    (rows : List (Equation A (n + 1))) :
    (nextRows w op pivot rows).1 = nextReference op pivot rows ∧
    (nextRows w op pivot rows).2 ≤ sweepCap w n rows.length := by
  constructor
  · cases pivot <;> simp [nextRows, store_data, nextReference, (reduceWords_ok ..).1,
    (dropWords_ok ..).1]
  · unfold nextRows sweepCap
    have eq := store_budget (rowWidth w n) (rowReductionCap w n)
      (rows.map fun r => match pivot with
        | some p => reduceWords w op p r
        | none => dropWords w op r) (fun x h => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
      cases pivot
      · exact (dropWords_ok w op r).2
      · exact (reduceWords_ok w op _ r).2)
    simpa only [List.length_map] using eq

/-- Compute the first recovered coordinate, with a paid copy of the pivot
tail, a fully charged dot scan, a lead read, and bounded scalar-register work. -/
def backWords (w : Nat) (op : Ops A) (p : Equation A (n + 1)) (x : Vector A n) : A × Nat :=
  let tail := tailWords w op p.coeff
  let d := dotWords w op tail.1 x
  let lead := read w p.coeff 0 op.zero
  (op.div (op.sub p.rhs d.1) lead.1, tail.2 + d.2 + lead.2 + 4 * (w + 2))

/-- Explicit memory cap for back substitution. Field ops charged separately. -/
def backCap (w n : Nat) : Nat :=
  copyCap w n (n + 1) + dotCap w n + readCap w (n + 1) + 4 * (w + 2)

theorem backWords_ok (w : Nat) (op : Ops A) (p : Equation A (n + 1)) (x : Vector A n) :
    (backWords w op p x).1 = op.div (op.sub p.rhs
      (dotReference op (Vector.ofFn fun i : Fin n => p.coeff[i.succ]) x)) p.coeff[0] ∧
    (backWords w op p x).2 ≤ backCap w n := by
  have t := tailWords_ok w op p.coeff
  have d := dotWords_ok w op (tailWords w op p.coeff).1 x
  have h := read_ok w p.coeff 0 op.zero
  constructor
  · unfold backWords; dsimp only; rw [d.1, t.1, h.1]; rfl
  · dsimp only [backWords, backCap]
    have qb := t.2
    have qd := d.2
    have qh := h.2
    omega

end C200.Protected.ArrayCore
end
