/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.LookupSamples

/-! # BankAccess

Part of the certified ternary Goldbach development. -/

@[expose] public section

open ExpLookup RadixExp

namespace ExpLookup

/-- A checked sample at zero used when a sample index is out of range. -/
def fallback : Sample := ⟨0, arithmeticScale, arithmeticScale + arithmeticScale / ticks + 2 ^ 25 +
  2⟩

theorem fallback_checked : fallback.check = true := by decide +kernel

/-- Read a sample from an array, supplying the checked zero sample out of range. -/
def sampleAt (samples : Array Sample) (i : Nat) := samples.getD i fallback

theorem sampleAt_checked (samples : Array Sample) (h : samples.all Sample.check = true) (i : Nat) :
    (sampleAt samples i).check = true := by
  by_cases hi : i < samples.size
  · simpa [sampleAt, Array.getD, hi] using (Array.all_eq_true.mp h) i hi
  · simpa [sampleAt, Array.getD, hi] using fallback_checked

/-- An indexed sample bank with array leaves and relative indices at branches. -/
inductive BankTree where
  | leaf (samples : Array Sample)
  | branch (splitAt : Nat) (left right : BankTree)

/-- Every leaf of a sample tree consists of checked samples. -/
def BankTree.checked : BankTree → Prop
  | .leaf arr => arr.all Sample.check = true
  | .branch _ left right => left.checked ∧ right.checked

/-- Read a sample by following the branch splits of the sample tree. -/
def BankTree.fetch : BankTree → Nat → Sample
  | .leaf arr, i => sampleAt arr i
  | .branch k l r, i => if i < k then l.fetch i else r.fetch (i - k)

theorem BankTree.fetch_checked (b : BankTree) (hb : b.checked) (i : Nat) : (b.fetch i).check =
  true := by
  induction b generalizing i with
  | leaf a => exact sampleAt_checked _ hb _
  | branch k l r il ir =>
    by_cases h : i < k
    · simpa only [fetch, ite_eq_left h] using il hb.1 i
    · simpa only [fetch, ite_eq_right h] using ir hb.2 (i - k)

end ExpLookup
