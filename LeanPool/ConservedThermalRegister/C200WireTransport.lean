/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProtectedWireModel
public import LeanPool.ConservedThermalRegister.C200GateTransport
public import LeanPool.ConservedThermalRegister.C200WireNativeIO

/-! # Native binary address wiring agrees in data and cost with the protected program -/

@[expose] public section

namespace C200.Protected.Gates
open U3 C200.Coding C200.Coding.InnerBits C200.Entropy.Pulse Finset

theorem clip_exact (W : Nat) (x : List Bool) : clip W x = pad W x :=
  rfl
theorem wireShift_exact (W j : Nat) (x : List Bool) : wireShift W j x = shiftMod W j x :=
  rfl

private theorem invGate (b : Bool) : (runGate .xor b true).1 = !b := by cases b <;> rfl

theorem wireAdd_exact (W : Nat) (x y : List Bool) : wireAdd W x y = plusMod W x y := by
  simp only [wireAdd, plusMod, ripple_exact, clip_exact]

theorem wireSubtract_exact (W : Nat) (x y : List Bool) :
    wireSubtract W x y = minusMod W x y := by
  simp only [wireSubtract, minusMod, invGate, ripple_exact, clip_exact]

theorem weightPair_exact (W j : Nat) : weightPair W j = weightWires W j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [weightPair, weightWires, ih, wireShift_exact, wireSubtract_exact]

/-- Both native packing data and charged primitive operations agree on every
    bit string, including malformed raw receiver inputs elsewhere in the code. -/
theorem pack_exact (W d : Nat) (bits : Fin d → Bool) : pack W d bits = packWires W d bits :=
  by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [pack, packWires, ih, weightPair_exact, wireAdd_exact, wireShift_exact]

/-- All native descending address inversions have exactly the same returned
    word and arithmetic charge, without access to a hidden charge representative. -/
theorem invert_exact (d : Nat) (bits : List Bool) : invert d bits = inverseWires d bits := by
  induction d generalizing bits with
  | zero => rfl
  | succ n ih =>
    simp only [invert, inverseWires, clip_exact, lowBit, weightPair_exact, wireSubtract_exact,
      ih];
    rfl

/-- One paid inverse for each raw observed export, shared by all block reads. -/
def openExports (d : Nat) {k : Nat} (rawY : Fin (k + 1) → List Bool) :
    Vector (Vector Bool d) (k + 1) × Nat :=
  let b := Vector.ofFn fun j : Fin (k + 1) => invert d (rawY j)
  (b.map Prod.fst, ∑ j : Fin (k + 1), b[j].2)

/-- Exact recipient bit matrix and all charged work, for *every* raw word vector. -/
theorem openExports_exact (d : Nat) {k : Nat} (rawY : Fin (k + 1) → List Bool) :
    openExports d rawY = openW d rawY := by simp only [openExports, openW, invert_exact]

/-- A true laid-out native window, no second blank or observed hidden state. -/
def pickWindow {d k : Nat} (ys : Vector (Vector Bool d) (k + 1)) (a L : Nat)
    (fits : a + L ≤ d) : Bundle L k × Nat :=
  let r := Vector.ofFn fun j : Fin (k + 1) => pack L L (fun i => ys[j][segment d a L fits i])
  (fun j => residue L r[j].1, ∑ j : Fin (k + 1), r[j].2)

theorem pickWindow_exact {d k : Nat} (ys : Vector (Vector Bool d) (k + 1)) (a L : Nat)
    (fits : a + L ≤ d) : pickWindow ys a L fits = localW ys a L fits := by
  simp only [pickWindow, localW, pack_exact]

end C200.Protected.Gates
