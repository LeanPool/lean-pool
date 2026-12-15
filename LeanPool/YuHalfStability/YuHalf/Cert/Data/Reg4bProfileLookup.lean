/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.YuHalf.Cert.KernelEval

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert.KernelEval

/-- Cached value and derivative enclosures for exact dyadic intervals. -/
inductive IntervalTable where
  | empty
  | node (low high : Nat) (value derivative : B) (left right : IntervalTable)

/-- Every entry contains the result of checking the corresponding interval. -/
def IntervalTable.Checked : IntervalTable → Prop
  | .empty => True
  | .node low high value derivative left right =>
    GValEncl ⟨low, 0, true⟩ ⟨high, 0, true⟩ = value ∧
    GDerivSafe ⟨low, 0, true⟩ ⟨high, 0, true⟩ = derivative ∧ left.Checked ∧ right.Checked

/-- Search the interval endpoints in lexicographic order. -/
def IntervalTable.find (low high : Nat) : IntervalTable → Option (B × B)
  | .empty => none
  | .node keyLow keyHigh value derivative left right =>
    if (low == keyLow) && (high == keyHigh) then some (value, derivative)
    else if (Nat.blt low keyLow) || ((low == keyLow) && (Nat.blt high keyHigh)) then
      left.find low high
    else right.find low high

theorem IntervalTable.find_sound (table : IntervalTable) (checked : table.Checked)
    (low high : Nat) (entry : B × B) (found : table.find low high = some entry) :
    entry = (GValEncl ⟨low, 0, true⟩ ⟨high, 0, true⟩,
      GDerivSafe ⟨low, 0, true⟩ ⟨high, 0, true⟩) := by
  induction table with
  | empty => cases found
  | node keyLow keyHigh value derivative left right leftSound rightSound =>
    obtain ⟨validValue, validDerivative, leftChecked, rightChecked⟩ := checked
    unfold find at found
    split at found
    · rename_i sameKeys
      simp only [Bool.and_eq_true_iff, Nat.beq_eq_true_eq] at sameKeys
      obtain ⟨rfl, rfl⟩ := sameKeys
      injection found with pairs
      rw [← pairs, validValue, validDerivative]
    · split at found
      · exact leftSound leftChecked found
      · exact rightSound rightChecked found

/-- Read a cached interval result when available, using exact replay on every miss. -/
def IntervalTable.read (table : IntervalTable) : B → B → B × B
  | ⟨low, 0, true⟩, ⟨high, 0, true⟩ =>
    (table.find low high).getD (GValEncl ⟨low, 0, true⟩ ⟨high, 0, true⟩,
      GDerivSafe ⟨low, 0, true⟩ ⟨high, 0, true⟩)
  | low, high => (GValEncl low high, GDerivSafe low high)

theorem IntervalTable.read_eq (table : IntervalTable) (checked : table.Checked) (low high : B) :
    table.read low high = (GValEncl low high, GDerivSafe low high) := by
  cases low with
  | mk low radiusLow okLow =>
    cases high with
    | mk high radiusHigh okHigh =>
      cases radiusLow <;> cases radiusHigh <;> cases okLow <;> cases okHigh <;> try rfl
      cases found : table.find low high with
      | none => simp [read, found]
      | some entry => simpa [read, found] using table.find_sound checked low high entry found

end YuHalf.Cert.Data
