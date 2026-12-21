/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactArrayCore

/-! # Paid dense elimination row: exact same affine operation, explicit banks -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Exact executable scalar operations; instantiation uses the already metered
binary-word field. No promise about scalar running time is added here. -/
structure Ops (A : Type u) where
  /-- The scalar zero, also supplied as the default for tape reads. -/
  zero : A
  /-- The multiplicative unit for the scalar words. -/
  one : A
  /-- The supplied scalar addition used to evaluate the back-substitution dot product. -/
  add : A → A → A
  /-- The supplied scalar subtraction used to remove pivot contributions. -/
  sub : A → A → A
  /-- The supplied scalar multiplication used to scale pivot rows and form dot products. -/
  mul : A → A → A
  /-- The supplied division used for pivot quotients and to recover a leading variable. -/
  div : A → A → A
  /-- The supplied nonzero test used to select a pivot from the leading column. -/
  nonzero : A → Bool

/-- A materialized affine equation in n unknown words. -/
structure Equation (A : Type u) (n : Nat) where
  /-- The stored coefficient of each unknown, in elimination-column order. -/
  coeff : Vector A n
  /-- The right-hand side, updated by the same affine row operation as the coefficients. -/
  rhs : A

/-- Reference row calculation: the exact arithmetic/order of the frozen
Welch–Berlekamp solver's affine reduction. -/
def reduceReference (op : Ops A) (p r : Equation A (n + 1)) : Equation A n :=
  let c := op.div r.coeff[0] p.coeff[0]
  ⟨Vector.ofFn (fun i : Fin n => op.sub r.coeff[i.succ] (op.mul c p.coeff[i.succ])),
    op.sub r.rhs (op.mul c p.rhs)⟩

/-- Replace every accessed coefficient with a paid tape scan. The leading
quotient is computed once; the fresh row is written cell by cell. -/
def reduceWords (w : Nat) (op : Ops A) (p r : Equation A (n + 1)) : Equation A n × Nat :=
  let rp := read w r.coeff 0 op.zero
  let pp := read w p.coeff 0 op.zero
  let c := op.div rp.1 pp.1
  let out := assemble w n fun i =>
    let x := read w r.coeff i.succ op.zero
    let y := read w p.coeff i.succ op.zero
    (op.sub x.1 (op.mul c y.1), x.2 + y.2)
  (⟨out.1, op.sub r.rhs (op.mul c p.rhs)⟩, out.2 + rp.2 + pp.2 + 4 * (w + 2))

/-- Explicit polynomial for the container work of one affine row reduction.
The separate scalar arithmetic count remains the one already proved natively. -/
def rowReductionCap (w n : Nat) : Nat :=
  let c := readCap w (n + 1)
  n * (2 * c + w + 2) + 1 + n * (w + 2) + n * (n + 1) + 2 * c + 4 * (w + 2)

/-- Both exact output and independently metered bounded memory at every
input, even when no downstream correctability hypothesis is assumed. -/
theorem reduceWords_ok (w : Nat) (op : Ops A) (p r : Equation A (n + 1)) :
    (reduceWords w op p r).1 = reduceReference op p r ∧
    (reduceWords w op p r).2 ≤ rowReductionCap w n := by
  have t (i : Fin (n + 1)) := read_ok w r.coeff i op.zero
  have s (i : Fin (n + 1)) := read_ok w p.coeff i op.zero
  let c := op.div (read w r.coeff 0 op.zero).1 (read w p.coeff 0 op.zero).1
  let f (i : Fin n) : A × Nat :=
    let x := read w r.coeff i.succ op.zero
    let y := read w p.coeff i.succ op.zero
    (op.sub x.1 (op.mul c y.1), x.2 + y.2)
  constructor
  · unfold reduceWords reduceReference
    simp only [assemble_data, (t _).1, (s _).1]; rfl
  · have q := assemble_cost w n f (2 * readCap w (n + 1)) (fun i => by
      dsimp [f]
      have j := (t i.succ).2
      have k := (s i.succ).2
      omega)
    have a := (t 0).2
    have b := (s 0).2
    change (assemble w n f).2 + (read w r.coeff 0 op.zero).2 + (read w p.coeff 0 op.zero).2 + 4 *
      (w + 2)
      ≤ rowReductionCap w n
    dsimp only [rowReductionCap]
    omega

/-- Degenerate elimination with no pivot: pay the reads and writes when
dropping the first column, even though there are no scalar operations. -/
def dropWords (w : Nat) (op : Ops A) (r : Equation A (n + 1)) : Equation A n × Nat :=
  let out := assemble w n fun i => read w r.coeff i.succ op.zero
  (⟨out.1, r.rhs⟩, out.2 + 2 * (w + 2))

theorem dropWords_ok (w : Nat) (op : Ops A) (r : Equation A (n + 1)) :
    (dropWords w op r).1 = ⟨Vector.ofFn (fun i : Fin n => r.coeff[i.succ]), r.rhs⟩ ∧
    (dropWords w op r).2 ≤ rowReductionCap w n := by
  let f (i : Fin n) := read w r.coeff i.succ op.zero
  have each (i : Fin n) := read_ok w r.coeff i.succ op.zero
  constructor
  · simp only [dropWords, assemble_data, (each _).1]
  · have h := assemble_cost w n f (2 * readCap w (n + 1)) (fun i => by
      have j := (each i).2
      exact Nat.le_trans j (by omega))
    change (assemble w n f).2 + 2 * (w + 2) ≤ _
    dsimp only [rowReductionCap]
    omega

end C200.Protected.ArrayCore
end
