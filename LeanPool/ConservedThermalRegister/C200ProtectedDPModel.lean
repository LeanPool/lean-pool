/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200ProtectedGateModel
public import Mathlib.Data.Fin.Basic

/-! # Addressed Boolean tapes and paid multiply-add for the C200 protected model -/
@[expose] public section
namespace C200.Protected.Gates

/-- Select one of two bits with one inversion, two conjunctions and one disjunction. -/
def mux (s a b : Bool) : Bool × Nat :=
  let inv := runGate .xor s true
  let lo := runGate .and inv.1 a
  let hi := runGate .and s b
  let out := runGate .or lo.1 hi.1
  (out.1, inv.2 + lo.2 + hi.2 + out.2)

/-- Wire an even or an odd address, a fixed layout of a materialized bank. -/
def branch {h : Nat} (i : Fin (2 ^ h)) (b : Bool) : Fin (2 ^ (h + 1)) :=
  ⟨2 * i.val + b.toNat, by
    have s := i.isLt
    rw [Nat.pow_succ]
    cases b <;> simp <;> omega⟩

/-- Binary selection from a finite bank of built-in wires. Both child circuits
    run and their costs are added. The address does not index the bank as an oracle. -/
def readPin : (a : Nat) → (Fin (2 ^ a) → Bool) → List Bool → Bool × Nat
  | 0, t, _ => (t 0, 0)
  | a + 1, t, addr =>
    let lo := readPin a (fun i => t (branch i false)) addr.tail
    let hi := readPin a (fun i => t (branch i true)) addr.tail
    let bit := mux (addr.headD false) lo.1 hi.1
    (bit.1, lo.2 + hi.2 + bit.2)

/-- Read both validity and data for one position; missing bits are not
    silently added to short registers. -/
def readTag (a : Nat) (t : Fin (2 ^ a) → List Bool) (addr : List Bool) (j : Nat) :
    Option Bool × Nat :=
  let valid := readPin a (fun i => (t i)[j]?.isSome) addr
  let bit := readPin a (fun i => (t i)[j]?.getD false) addr
  (if valid.1 then some bit.1 else none, valid.2 + bit.2 + 2)

/-- Paid sequence of data/valid gates plus routing into the fresh word. -/
def readBank (a W : Nat) (t : Fin (2 ^ a) → List Bool) (addr : List Bool) : List Bool × Nat :=
  let wires := (List.range W).map fun j => readTag a t addr j
  (wires.filterMap Prod.fst, (wires.map Prod.snd).sum + 3 * W + 1)

/-- Actual finite-width multiply and ripple add, copying only the retained
    low result bits into the fresh backed register. -/
def cappedMAC (W : Nat) (a b s : List Bool) : List Bool × Nat :=
  let p := multiply a b
  let z := ripple p.1 s false
  (z.1.take W, p.2 + z.2 + W + 1)

/-- Apply the independently executed MAC at each materialized input digit. -/
def boundedDot (W : Nat) {X : Type u} (a b : X → List Bool) : List X → List Bool × Nat
  | [] => ([], 0)
  | x :: xs =>
    let rest := boundedDot W a b xs
    let out := cappedMAC W (a x) (b x) rest.1
    (out.1, rest.2 + out.2)

end C200.Protected.Gates
end
