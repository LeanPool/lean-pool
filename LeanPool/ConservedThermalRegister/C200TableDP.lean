/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TableCert

/-! # Exact rational dynamic programming for the native signed joint table -/

@[expose] public section

namespace C200.Coding
open Finset U3

section Finite
variable {G X : Type*} [AddCommGroup G] [DecidableEq G] [Fintype X]

/-- One transfer of the finite raw-column law. The incoming table is indexed by
the whole joint residue; correlations from a shared blank are retained. -/
def shiftStep (p : X → ℚ) (w : X → G) (h : G → ℚ) (g : G) :=
  ∑ z, p z * h (g - w z)

/-- Exact finite DP semantics; the separate materialized implementation stores
the most recent row, not recursively expanded paths through all raw columns. -/
def tableDP (p : ℕ → X → ℚ) (w : ℕ → X → G) : ℕ → G → ℚ
  | 0, g => if g = 0 then 1 else 0
  | n + 1, g => shiftStep (p n) (w n) (tableDP p w n) g

/-- A direct finite pushforward identity verifies the DP for all depths. The
right side is the meaning, not the implementation. -/
theorem dp_exact (p : ℕ → X → ℚ) (w : ℕ → X → G) (n : ℕ) (g : G) :
    tableDP p w n g =
      ∑ x : Fin n → X,
        if (∑ i : Fin n, w i.val (x i)) = g then ∏ i : Fin n, p i.val (x i) else 0 :=
  by
  induction n generalizing p w g with
  | zero => simp [tableDP, eq_comm]
  | succ n ih =>
    rw [tableDP, ← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, Fin.sum_univ_castSucc,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last]
    unfold shiftStep
    simp_rw [ih, Finset.mul_sum]
    apply sum_congr rfl; intro z _
    apply sum_congr rfl; intro x _
    by_cases e : (∑ i : Fin n, w i (x i)) = g - w n z
    · simp [e, mul_comm]
    · simp [e,
        show ¬(∑ i : Fin n, w i (x i)) + w n z = g from fun h => e (eq_sub_iff_add_eq.mpr h)]

/-- An explicit finite state list, with its inverse lookup representation. -/
structure Alphabet (G : Type*) where
  /-- The number of tabulated states. -/
  size : ℕ
  /-- Decode a table index to its state. -/
  label : Fin size → G
  /-- Encode a state as its lookup index. -/
  index : G → Fin size
  inverse : ∀ g, label (index g) = g

/-- Tabulation on a finite, explicitly enumerated alphabet. -/
def tableRow (A : Alphabet G) (h : G → ℚ) : Vector ℚ A.size :=
  Vector.ofFn (fun i => h (A.label i))

/-- Read one address in constant vector-index operations. -/
def rowAt (A : Alphabet G) (row : Vector ℚ A.size) (g : G) :=
  row[A.index g]

/-- The polynomial-state implementation: exactly one new stored row for each
column. Within the fold only the previous row is looked up, never recomputed. -/
def storedDP (A : Alphabet G) (p : ℕ → X → ℚ) (w : ℕ → X → G) : ℕ → Vector ℚ A.size
  | 0 => tableRow A (fun g => if g = 0 then 1 else 0)
  | n + 1 =>
    let prev := storedDP A p w n
    tableRow A (shiftStep (p n) (w n) (rowAt A prev))

/-- Reading any address of the actually tabulated DP is the precise rational
pushforward recurrence, independently of address order. -/
theorem stored_exact (A : Alphabet G) (p : ℕ → X → ℚ) (w : ℕ → X → G) (n : ℕ) :
    rowAt A (storedDP A p w n) = tableDP p w n := by
  induction n with
  | zero => funext g; simp [storedDP, rowAt, tableRow, tableDP, A.inverse]
  | succ n ih =>
    funext g; unfold storedDP
    change rowAt _ (tableRow _ (shiftStep _ _ (rowAt A (storedDP A p w n)))) _ = _
    rw [ih]; simp [rowAt, tableRow, tableDP, A.inverse]

end Finite

/-- One true native signed bundle column, already weighted at the correct
global depth. Arbitrary finite integer raw alphabets can be embedded in a row. -/
def column {X : Type*} (k d : ℕ) (digit : Fin (k + 1) → X → ℤ) (i : ℕ) (x : X) : Bundle d k :=
  fun j => ((W d i * digit j x : ℤ) : G d)

/-- The native joint output of a digit sequence is the group sum of the DP
columns. In particular the physical difference coordinates may share a blank. -/
theorem native_columns {X : Type*} (k d : ℕ) (digit : Fin (k + 1) → X → ℤ) (x : Fin d → X) :
    (∑ i : Fin d, column k d digit i.val (x i)) = fun j => Q (digit j ∘ x) :=
  by
  funext j
  simp [column, Q, raw_weighted]

end C200.Coding
