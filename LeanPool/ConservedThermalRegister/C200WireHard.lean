/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireLookup

/-! # Native hard decision with exact gate-circuit membership and bounded scans -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 InnerScan C200.Coding Finset

/-- Evaluate a variable-cost test on every stored item, using an OR gate
per item. Retains duplicate and failed candidates in the cost accounting. -/
def anyWire {X : Type*} (p : X → Bool × ℕ) : List X → Bool × ℕ
  | [] => (false, 0)
  | x :: xs =>
    let r := anyWire p xs;
    let z := p x;
    (z.1 || r.1, z.2 + r.2 + 1)

/-- Extensional behavior and aggregate cost of serial disjunction. -/
theorem anyWire_spec {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (B : ℕ)
    (spec : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ B) (xs : List X) :
    (anyWire p xs).1 = (anyScan q xs).1 ∧ (anyWire p xs).2 ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [anyWire, anyScan]
  | cons x xs
    ih =>
    simp only [anyWire, anyScan, (spec x).1, ih.1, true_and, List.length_cons, Nat.add_mul,
      one_mul]
    have l := (spec x).2; omega

/-- Observe a true block and test the full physical carry list for one
proposed native center, with no planted codeword or error information. -/
def candidateWire {L k : ℕ} (b : Vector Bool (nativeAlphabet L k).size)
    (hs : List (Bundle L k)) (v : Bundle L k) (c : G L) : Bool × ℕ :=
  anyWire (fun h => flagW b v h c) hs

/-- The exact candidate test, including the original tie policy once used
below, costs at most the explicit table cost at every carry. -/
theorem candidateWire_spec {L k : ℕ} (b : Vector Bool (nativeAlphabet L k).size)
    (hs : List (Bundle L k)) (v : Bundle L k) (c : G L) :
    (candidateWire b hs v c).1 = (one (lookup b) hs v c).1 ∧
      (candidateWire b hs v c).2 ≤
        hs.length * (4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) + 1) :=
  anyWire_spec _ _ _ (fun h => flagW_spec b v h c) hs

/-- Return the first accepted address and its actual gate cost. The branch
that finds a hit does not execute the remaining candidate tests. -/
def firstWire {X : Type*} (p : X → Bool × ℕ) : List X → Option X × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let z := p x;
    if z.1 then (some x, z.2 + 1)
    else
      let r := firstWire p xs;
      (r.1, z.2 + 1 + r.2)

/-- Cost follows actual short-circuiting; at worst all positions are tried. -/
theorem firstWire_spec {X : Type*} (p : X → Bool × ℕ) (q : X → Bool) (B : ℕ)
    (spec : ∀ x, (p x).1 = q x ∧ (p x).2 ≤ B) (xs : List X) :
    (firstWire p xs).1 = xs.find? q ∧ (firstWire p xs).2 ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp [firstWire]
  | cons x xs ih =>
    have ec := (spec x).2
    cases ex : q x <;> simp [firstWire, (spec x).1, ex, ih.1, Nat.add_mul] <;> omega

/-- Hard decision on the exact verified inner table. Memory indexing is
replaced by bounded Boolean multiplexers, even for inputs outside the code. -/
def hardWire {L k m : ℕ} (t : Tables L k m) (v : Bundle L k) :=
  firstWire (fun i : Fin (2 * m) => candidateWire t.fibers t.carry v t.centers[i])
    (List.finRange (2 * m))

/-- Equality with the frozen block decoder on *all* received bit patterns,
together with a polynomial bound under its verified native carry geometry. -/
theorem hardWire_spec {L k m : ℕ} (t : Tables L k m) (v : Bundle L k) :
    (hardWire t v).1 = decideBlock t v ∧
      (hardWire t v).2 ≤
        (2 * m) *
          (t.carry.length * (4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) + 1) +
            1) :=
  by
  simpa only [hardWire, decideBlock, hardScan, List.length_finRange] using
    firstWire_spec _ _ _
      (fun i : Fin (2 * m) => candidateWire_spec t.fibers t.carry v t.centers[i])
      (List.finRange (2 * m))

end C200.Coding.InnerBits
