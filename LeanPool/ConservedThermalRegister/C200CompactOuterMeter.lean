/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactMatrixMeter

/-! # Native order Welch–Berlekamp decoding and full explicit container overhead -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Source decisions/output consist of one native affine solve followed by
one native monic quotient, including the original fallback of zero free variables. -/
def outerReference (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Vector A k :=
  let rows := List.ofFn fun i : Fin n => makeReference op (k + t) t nodes[i] samples[i]
  let a := solveReference op rows
  quotientReference op (Vector.ofFn fun j : Fin t => a[j.natAdd (k + t)]) k
    (Vector.ofFn fun i : Fin (k + t) => a[i.castAdd t])

/-- Run the whole independently addressed RS decoder. Each field primitive
is the original backend operation; the *additional* meter bills both input
arrays, every matrix and quotient read/write, and extraction of both coefficient banks. -/
def outerWords (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) : Vector A k × Nat :=
  let rows := makeAllWords w k t op nodes samples
  let a := solveWords w op rows.1
  let e := assemble w t (fun j => read w a.1 (j.natAdd (k + t)) op.zero)
  let v := assemble w (k + t) (fun i => read w a.1 (i.castAdd t) op.zero)
  let ans := quotientWords w op e.1 k v.1
  (ans.1, rows.2 + a.2 + e.2 + v.2 + ans.2 + 2 * rowWidth w n)

/-- A displayed polynomial for the exact complete extra memory/access charge,
not merely the algebraic field-operation count. -/
def outerCap (w k t n : Nat) : Nat :=
  let dim := (k + t) + t
  matrixCap w k t n + dim * stageCap w dim n + copyCap w t dim +
    copyCap w (k + t) dim + k * quotStageCap w k t + 2 * rowWidth w n

/-- Added memory operations do not change a single answer, even outside the
correctable radius. This single polynomial caps their total word/bit access
cost; add the independent existing field-operation count for arithmetic. -/
theorem outerWords_ok (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) :
    (outerWords w op k t nodes samples).1 = outerReference op k t nodes samples ∧
    (outerWords w op k t nodes samples).2 ≤ outerCap w k t n := by
  let rows := makeAllWords w k t op nodes samples
  let a := solveWords w op rows.1
  let e := assemble w t (fun j => read w a.1 (j.natAdd (k + t)) op.zero)
  let v := assemble w (k + t) (fun i => read w a.1 (i.castAdd t) op.zero)
  have rowsOk := makeAllWords_ok w k t op nodes samples
  have rowsEq : rows.1 = _ := rowsOk.1
  have rowsLen : rows.1.length = n := by rw [rowsEq, List.length_ofFn]
  have aOk := dense_memory_paid w op rows.1
  have aEq : a.1 = solveReference op rows.1 := aOk.1
  have eEq : e.1 = Vector.ofFn (fun j : Fin t => a.1[j.natAdd (k + t)]) := by
    simp only [e, assemble_data, (read_ok ..).1]
  have vEq : v.1 = Vector.ofFn (fun i : Fin (k + t) => a.1[i.castAdd t]) := by
    simp only [v, assemble_data, (read_ok ..).1]
  have out := monic_memory_paid w op e.1 k v.1
  constructor
  · change (quotientWords w op e.1 k v.1).1 = _
    rw [out.1, eEq, vEq, aEq, rowsEq]
    rfl
  · have rm : rows.2 ≤ matrixCap w k t n := rowsOk.2
    have am : a.2 ≤ ((k + t) + t) * stageCap w ((k + t) + t) n := by
      rw [←rowsLen]
      exact aOk.2
    have em : e.2 ≤ copyCap w t ((k + t) + t) :=
      assemble_cost _ _ _ _ (fun j => (read_ok w a.1 (j.natAdd (k + t)) op.zero).2)
    have vm : v.2 ≤ copyCap w (k + t) ((k + t) + t) :=
      assemble_cost _ _ _ _ (fun i => (read_ok w a.1 (i.castAdd t) op.zero).2)
    have last := out.2
    change rows.2 + a.2 + e.2 + v.2 + (quotientWords w op e.1 k v.1).2 + 2 * rowWidth w n ≤ _
    unfold outerCap
    dsimp only
    omega

end C200.Protected.ArrayCore
end
