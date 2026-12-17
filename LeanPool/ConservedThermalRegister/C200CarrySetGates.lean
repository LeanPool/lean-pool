/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CarryGates

/-! # Construct the complete physical carry set by bounded Boolean trials -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Conjoin the native coordinate-wise physical conditions with one actual
AND per coordinate of the report tuple. -/
def allGate {X : Type*} (p : X → Bool × ℕ) : List X → Bool × ℕ
  | [] => (true, 0)
  | a :: as =>
    let x := p a;
    let t := allGate p as;
    (x.1 && t.1, x.2 + t.2 + 1)

theorem allGate_spec {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (B : ℕ)
    (spec : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ B) (xs : List X) :
    (allGate p xs).1 = xs.all q ∧ (allGate p xs).2 ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [allGate]
  | cons x xs ih =>
    simp only [allGate, (spec x).1, ih.1, List.all_cons, true_and, List.length_cons,
      Nat.add_mul, one_mul];
    have h := (spec x).2; omega

/-- Test and, on a hit, copy one whole tuple of the candidate array. The
budget includes copying L(k+1) bits even on the rejecting branch. -/
def wireCarries {L : ℕ} (k J : ℕ) (g h : G L) : List (Bundle L k) × ℕ :=
  let xs := (List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label
  filterMeter
    (fun v : Bundle L k =>
      let o := allGate (fun i => scalarGate J g h (v i)) (List.finRange (k + 1))
      (o.1, o.2 + 2 * ((k + 1) * L) + 1))
    xs

/-- Filtering with a nonconstant, bounded Boolean circuit per candidate. -/
theorem wireFilter_spec {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (B : ℕ)
    (spec : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ B) (xs : List X) :
    (filterMeter p xs).1 = xs.filter q ∧ (filterMeter p xs).2 ≤ xs.length * B := by
  induction xs with
  | nil => simp [filterMeter]
  | cons x xs ih =>
    have h := (spec x).2
    simp [filterMeter, (spec x).1, ih.1, List.filter_cons, Nat.add_mul]
    omega

/-- No implicit membership oracle: enumerate precisely the original carry
list in the same order, with all affine modular arithmetic fully charged. -/
theorem wireCarries_spec {L k : ℕ} (J : ℕ) (g h : G L) :
    (wireCarries k J g h).1 = carryList k J g h ∧
      (wireCarries k J g h).2 ≤
        (nativeAlphabet L k).size *
          ((k + 1) * ((2 * J + 1) * ((2 * J + 1) * (trialPrice L + 1) + 1) + 1) +
              2 * ((k + 1) * L) +
            1) :=
  by
  let B := (2 * J + 1) * ((2 * J + 1) * (trialPrice L + 1) + 1)
  have coord (v : Bundle L k) :=
    allGate_spec (fun i => scalarGate J g h (v i)) (fun i => scalarAllowed J g h (v i)) B
      (fun i => scalarGate_spec J g h (v i)) (List.finRange (k + 1))
  let p := fun v : Bundle L k =>
    let o := allGate (fun i => scalarGate J g h (v i)) (List.finRange (k + 1))
    (o.1, o.2 + 2 * ((k + 1) * L) + 1)
  have s :=
    wireFilter_spec p _ _
      (fun v =>
        ⟨(coord v).1,
          Nat.add_le_add_right (Nat.add_le_add_right (coord v).2 (2 * ((k + 1) * L))) 1⟩)
      ((List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label)
  simpa [B, wireCarries, carryList, p] using s
end C200.Coding.InnerBits
