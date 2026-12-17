/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200ProtectedGateModel
public import Mathlib.Data.Fin.Basic

/-! # Compact Boolean reader for the native dyadic address registers -/
@[expose] public section
namespace C200.Protected.Gates

/-- Expose exactly W bits, clipping excess high bits and wiring zero padding. -/
def clip (W : Nat) (bits : List Bool) : List Bool :=
  (bits.take W) ++ List.replicate (W - (bits.take W).length) false

/-- Shift a native modular word by adding only fixed low zero wires. -/
def wireShift (W j : Nat) (bits : List Bool) : List Bool :=
  clip W (List.replicate j false ++ bits)

/-- Fixed-width addition followed by the original charged copy. -/
def wireAdd (W : Nat) (x y : List Bool) : List Bool × Nat :=
  let r := ripple x y false
  (clip W r.1, r.2 + 2 * W + 1)

/-- Modular subtraction on W-bit native words by one inversion per bit,
    ripple carry one, and the same paid write to the width-W output bank. -/
def wireSubtract (W : Nat) (x y : List Bool) : List Bool × Nat :=
  let inv := y.map fun t => (runGate .xor t true).1
  let r := ripple x inv true
  (clip W r.1, r.2 + 3 * W + 1)

/-- Native signed adjacent coefficients from modular rolling words, exact at
    width W: 0, 1, then F_{k+2}=F_{k+1}-4F_k. -/
def weightPair (W : Nat) : Nat → (List Bool × List Bool) × Nat
  | 0 => ((clip W [], clip W [true]), 4 * W + 2)
  | j + 1 =>
    let w := weightPair W j
    let r := wireSubtract W w.1.2 (wireShift W 2 w.1.1)
    ((w.1.2, r.1), w.2 + r.2 + 2 * W + 4)

/-- Paid forward encoding of the literal per-site binary command into a single
    native cyclic W-bit register. -/
def pack (W : Nat) : (d : Nat) → (Fin d → Bool) → List Bool × Nat
  | 0, _ => (clip W [], 2 * W + 1)
  | n + 1, bits =>
    let old := pack W n (fun i => bits i.castSucc)
    let w := weightPair W n
    let x := wireShift W 1 old.1
    let r := if bits (Fin.last n) then wireAdd W x w.1.2 else (x, 0)
    (r.1, old.2 + w.2 + r.2 + 2 * W + 4)

/-- Peel a single raw exported charge. Uses the deepest wire's parity,
    subtracts the true signed odd weight only if selected, then shortens.
    No microstates, fractional time, or thermal noise are additional inputs. -/
def invert : (d : Nat) → List Bool → Vector Bool d × Nat
  | 0, _ => (#v[], 0)
  | n + 1, bits =>
    let y := clip (n + 1) bits
    let deep := y.headD false
    let w := weightPair (n + 1) n
    let r := if deep then wireSubtract (n + 1) y w.1.2 else (y, 0)
    let head := invert n r.1.tail
    (head.1.push deep, head.2 + w.2 + r.2 + 3 * (n + 1) + 3)

end C200.Protected.Gates
end
