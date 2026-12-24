/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProtectedDPModel
public import LeanPool.ConservedThermalRegister.C200GateTransport
public import LeanPool.ConservedThermalRegister.C200DPRoutedStep

/-! # The standalone circuit reproduces the actual routed carry DP bit costs -/

@[expose] public section

namespace C200.Protected.Gates

open U3 C200.Coding C200.Coding.InnerBits Resource InnerScan Finset

theorem mux_exact (s a b : Bool) : mux s a b = (chooseBit s a b, 4) := by cases s <;> rfl

theorem branch_exact {h : Nat} (i : Fin (2 ^ h)) (b : Bool) : branch i b = branchIndex i b :=
  Fin.ext rfl

/-- Every point of the finite ROM circuit reproduces the old selector's full
    output and actual charge, including malformed/overlong addresses. -/
theorem readPin_exact (a : Nat) (t : Fin (2 ^ a) → Bool) (b : List Bool) :
    readPin a t b = wireRead a t b := by
  induction a generalizing b with
  | zero => simp [readPin, wireRead]
  | succ a ih => simp only [readPin, wireRead, ih, mux_exact, branch_exact, lowBit]

theorem readTag_exact (a : Nat) (t : Fin (2 ^ a) → List Bool) (b : List Bool) (j : Nat) :
    readTag a t b j = tagRead a t b j := by simp only [readTag, tagRead, readPin_exact]

/-- The same variable-length word is returned with the same actual bit count;
    validity wires and post-read routing are retained, not free data padding. -/
theorem readBank_exact (a W : Nat) (t : Fin (2 ^ a) → List Bool) (b : List Bool) :
    readBank a W t b = exactROM a W t b := by simp only [readBank, exactROM, readTag_exact]

theorem cappedMAC_exact (W : Nat) (a b s : List Bool) : cappedMAC W a b s = mac W a b s := by
  simp only [cappedMAC, mac, multiply_exact, ripple_exact]

theorem boundedDot_exact (W : Nat) {X : Type u} (a b : X → List Bool) (xs : List X) :
    boundedDot W a b xs = dotBits W a b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [boundedDot, dotBits, cappedMAC_exact, ih]

/-- Keep the genuine mixed-radix predecessor addressing and route its wires
    through the independent validity-preserving ROM. The ROM sees the actual
    materialized bank, not a guessed value for the desired predecessor. -/
def paidFetch {R k p : Nat} (L H i : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (x : Sites p) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (s : Fin (nativeAlphabet L k).size) : List Bool × Nat :=
  let shift := offsetWire L i blank read j x
  let diff := diffW shift.1 ((nativeAlphabet L k).label s)
  let addr := flatten L (k + 1) diff.1
  let tape := fun h : Fin (2 ^ ((k + 1) * L)) =>
    v[h.val]'(by simpa [nativeAlphabet, pow_mul, Nat.mul_comm] using h.isLt)
  let q := readBank ((k + 1) * L) H tape addr
  (q.1, shift.2 + diff.2 + 4 * ((k + 1) * L) + 1 + q.2)

theorem paidFetch_exact {R k p : Nat} (L H i : Nat) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (x : Sites p)
    (v : Vector (List Bool) (nativeAlphabet L k).size) (s : Fin (nativeAlphabet L k).size) :
    paidFetch L H i blank read j x v s = routedFetch L H i blank read j x v s := by
  simp only [paidFetch, routedFetch, readBank_exact]

/-- One cell of the original circular multirow convolution. Both arithmetic
    and full predecessor data access use the separately specified gates.
    The original physical-address calculations and per-digit routing stay paid. -/
def paidCell {R k p : Nat} (L H i : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (a : Sites p → List Bool) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (s : Fin (nativeAlphabet L k).size) : List Bool × Nat :=
  let bank := SiteArray.build (fun x : Sites p => paidFetch L H i blank read j x v s)
  let q := boundedDot H a (fun x => (bank.get x).1) (digitList p)
  (q.1, q.2 + ((digitList p).map (fun x => (bank.get x).2 + 2 * H + 1)).sum + H + 1)

/-- Dense equality on the full pair, so preparation of the next DP row can use
    the same exact bits *and* the same metered total without a new bound. -/
theorem paidCell_exact {R k p : Nat} (L H i : Nat) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (a : Sites p → List Bool)
    (v : Vector (List Bool) (nativeAlphabet L k).size) (s : Fin (nativeAlphabet L k).size) :
    paidCell L H i blank read j a v s = routeCell L H i blank read j a v s := by
  simp only [paidCell, routeCell, paidFetch_exact, boundedDot_exact]

end C200.Protected.Gates
