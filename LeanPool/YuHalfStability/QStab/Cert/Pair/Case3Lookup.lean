/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Case3Evaluator

@[expose] public section

namespace QStab.Cert.Pair.Case3Cache

/-- A stored interval and its checked left-node computations. -/
structure Entry where
  /-- The exact lower endpoint of the first-axis interval, in dyadic units. -/
  lower : Nat
  /-- The exact half-width of the first-axis interval, in dyadic units. -/
  halfWidth : Nat
  /-- The stored jet and centre evaluations for the interval. -/
  value : AxisValues
  exactValue : value = axisValues lower halfWidth

/-- A search tree with generated literal keys. -/
inductive Index where
  | empty
  | node (key : Nat) (entry : Entry) (lower upper : Index)

/-- Pack the interval for ordering. The lookup checks both coordinates before using a row. -/
def keyOf (lower halfWidth : Nat) : Nat := Nat.add (Nat.shiftLeft lower 64) halfWidth

/-- Read a matching interval entry, evaluating the original expression on a miss. -/
def readIndex (key lower halfWidth : Nat) : Index → AxisValues
  | .empty => axisValues lower halfWidth
  | .node rowKey entry below above =>
    match compare key rowKey with
    | .lt => readIndex key lower halfWidth below
    | .gt => readIndex key lower halfWidth above
    | .eq =>
      bsel (band (Nat.beq lower entry.lower) (Nat.beq halfWidth entry.halfWidth))
        entry.value (axisValues lower halfWidth)

private theorem band_true (x y : Bool) : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem readIndex_eq (key lower halfWidth : Nat) (index : Index) :
    readIndex key lower halfWidth index = axisValues lower halfWidth := by
  induction index with
  | empty => rfl
  | node rowKey entry below above ihBelow ihAbove =>
    cases order : compare key rowKey with
    | lt => simpa only [readIndex, order] using ihBelow
    | gt => simpa only [readIndex, order] using ihAbove
    | eq =>
      cases hit : band (Nat.beq lower entry.lower) (Nat.beq halfWidth entry.halfWidth)
      · simp only [readIndex, order, hit, bsel]
      · have ⟨hLower, hWidth⟩ := (band_true _ _).mp hit
        calc
          readIndex key lower halfWidth (.node rowKey entry below above) = entry.value := by
            simp only [readIndex, order, hit, bsel]
          _ = axisValues lower halfWidth := by
            simpa only [Nat.eq_of_beq_eq_true hLower, Nat.eq_of_beq_eq_true hWidth]
              using entry.exactValue

/-- Look up a first-axis interval by its packed key and verify its exact coordinates. -/
def readBalanced (index : Index) (lower halfWidth : Nat) : AxisValues :=
  readIndex (keyOf lower halfWidth) lower halfWidth index

theorem readBalanced_eq (index : Index) (lower halfWidth : Nat) :
    readBalanced index lower halfWidth = axisValues lower halfWidth :=
  readIndex_eq _ _ _ _


deriving instance DecidableEq for B
deriving instance DecidableEq for J
deriving instance DecidableEq for AxisValues

end QStab.Cert.Pair.Case3Cache
