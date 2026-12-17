/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ProtectedReader
public import LeanPool.ConservedThermalRegister.C200WirePhysicalRate
public import LeanPool.ConservedThermalRegister.C200P6CompactPrimitiveReadback

/-! # storage and readout Routing Readback -/

@[expose] public section

namespace C200.P6.Implementation
open C200.Coding.InnerBits (word)
open C200.Protected.Gates
open C200.P6.Public

private theorem bits_eq (h n : ℕ) : Routing.bitsOf h n = word h n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => simp only [Routing.bitsOf, word, ih]

private theorem value_eq (bits : List Bool) :
    Routing.value bits = C200.Coding.InnerBits.value bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [Routing.value, C200.Coding.InnerBits.value, ih]

private theorem add_eq (xs ys : List Bool) (c : Bool) :
    Routing.add xs ys c = ripple xs ys c :=
  by
  rw [Denotation.variant_add_exact]
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => simp only [C200.Coding.InnerBits.plus, ripple]
    | cons y ys
      ih =>
      simp only [C200.Coding.InnerBits.plus, ripple, addColumn, runGate, ih]
      rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp only [C200.Coding.InnerBits.plus, ripple, addColumn, runGate, ih]; rfl
    | cons y ys => simp only [C200.Coding.InnerBits.plus, ripple, addColumn, runGate, ih]; rfl

private theorem plusMod_eq (w : ℕ) (xs ys : List Bool) :
    Routing.plusMod w xs ys = wireAdd w xs ys :=
  by
  unfold Routing.plusMod wireAdd
  rw [add_eq]
  rfl

private theorem minusMod_eq (w : ℕ) (xs ys : List Bool) :
    Routing.minusMod w xs ys = wireSubtract w xs ys :=
  by
  have inv (x : Bool) : (!x) = (runGate .xor x true).1 := by cases x <;> rfl
  have map_eq : ys.map not = ys.map (fun x => (runGate .xor x true).1) := by rw [funext inv]
  unfold Routing.minusMod wireSubtract
  rw [map_eq, add_eq]
  rfl

private theorem weights_eq (w j : ℕ) : Routing.weights w j = weightPair w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Routing.weights, weightPair, ih, minusMod_eq]
    rfl

private theorem pack_eq (w d : ℕ) (bits : Fin d → Bool) :
    Routing.pack w d bits = pack w d bits := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Routing.pack, pack, ih, weights_eq, plusMod_eq]
    rfl

/-- One global cyclic-export inversion returns exactly the original raw bits
and work, even for malformed raw words. -/
theorem invert_exact (d : ℕ) (bits : List Bool) : Routing.invert d bits = invert d bits := by
  induction d generalizing bits with
  | zero => rfl
  | succ d ih =>
    simp only [Routing.invert, invert, ih, weights_eq, minusMod_eq]
    rfl

/-- The physical report conversion emits the original least-significant-first
bit words, keeping every report and only those reports. -/
theorem reportBits_exact {k d : ℕ} (reports : Routing.Reports d k) :
    (fun j => Routing.bitsOf d (reports j).val) =
      C200.Physical.Patch.Array.readBits reports :=
  by
  funext j
  exact bits_eq _ _

/-- The receiver inverts each raw export once, with the exact original bill. -/
theorem openExports_exact (d : ℕ) {k : ℕ} (raw : Fin (k + 1) → List Bool) :
    Routing.openExports d raw = C200.Protected.Gates.openExports d raw :=
  by
  simp only [Routing.openExports, C200.Protected.Gates.openExports, invert_exact]
  rfl

/-- Every routed window and its gate fee agree with the actual native reader's
window, including the same offsets and sum over all report coordinates. -/
theorem window_exact {d k : ℕ} (ys : Vector (Vector Bool d) (k + 1)) (a L : ℕ)
    (fit : a + L ≤ d) : Routing.window ys a L fit = pickWindow ys a L fit :=
  by
  simp only [Routing.window, pickWindow, C200.Coding.InnerBits.residue, pack_eq, value_eq]
  rfl

/-- The writer's physical bit command and charged placement, including the
literal zero remainder, are exactly those of the native writer. -/
theorem place_exact (b : ℕ) {n L : ℕ} (centers : Fin n → Routing.Cyclic L) :
    Routing.place b centers = placeExports b centers :=
  by
  simp only [Routing.place, placeExports, bits_eq, invert_exact]
  rfl

end C200.P6.Implementation
