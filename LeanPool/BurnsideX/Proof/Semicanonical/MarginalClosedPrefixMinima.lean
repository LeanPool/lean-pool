/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalClosedPrefixPolicy

/-! # The attained minimum at a deleted marginal right neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem minimum_profiles_and_left_differences_eq_of_forced_original_right
    (cost otherCost : Bool → Bool → Bool → ℚ)
    (left right otherLeft otherRight : Bool → Prop)
    (minimum otherMinimum : Bool → Bool × Bool)
    (hMin : ∀ (own : Bool) (p : Bool × Bool), left p.1 ∧ right p.2 →
      cost (minimum own).1 own (minimum own).2 ≤ cost p.1 own p.2)
    (hOtherMin : ∀ (own : Bool) (p : Bool × Bool), otherLeft p.1 ∧ otherRight p.2 →
      otherCost (otherMinimum own).1 own (otherMinimum own).2 ≤ otherCost p.1 own p.2)
    (hAllowed : ∀ own, left (minimum own).1 ∧ right (minimum own).2)
    (hOtherAllowed : ∀ own, otherLeft (otherMinimum own).1 ∧ otherRight (otherMinimum own).2)
    (hLeft : ∀ bit, left bit ↔ otherLeft bit)
    (hForced : ∀ bit, right bit → bit = false)
    (hRows : ∀ l own, cost l own false = otherCost l own false)
    (hOtherFlat : ∀ l own q, otherCost l own q = otherCost l own false) :
    (∀ own, cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2) ∧
    ∀ own, otherCost (otherMinimum own).1 own false - otherCost false own false =
      cost (minimum own).1 own false - cost false own false := by
  have hMinimumFalse (own : Bool) : (minimum own).2 = false :=
    hForced _ (hAllowed own).2
  have hRightFalse : right false := by
    simpa only [hMinimumFalse false] using (hAllowed false).2
  have hValue (own : Bool) : cost (minimum own).1 own (minimum own).2 =
      otherCost (otherMinimum own).1 own (otherMinimum own).2 := by
    apply le_antisymm
    · calc
        _ ≤ cost (otherMinimum own).1 own false :=
          hMin own ((otherMinimum own).1, false)
            ⟨(hLeft _).mpr (hOtherAllowed own).1, hRightFalse⟩
        _ = otherCost (otherMinimum own).1 own false := hRows _ own
        _ = _ := (hOtherFlat _ own _).symm
    · calc
        _ ≤ otherCost (minimum own).1 own (otherMinimum own).2 :=
          hOtherMin own ((minimum own).1, (otherMinimum own).2)
            ⟨(hLeft _).mp (hAllowed own).1, (hOtherAllowed own).2⟩
        _ = otherCost (minimum own).1 own false := hOtherFlat _ own _
        _ = cost (minimum own).1 own false := (hRows _ own).symm
        _ = _ := by rw [hMinimumFalse own]
  refine ⟨hValue, ?_⟩
  intro own
  calc
    _ = otherCost (otherMinimum own).1 own (otherMinimum own).2 - otherCost false own false := by
      exact congrArg (fun value => value - otherCost false own false)
        (hOtherFlat (otherMinimum own).1 own (otherMinimum own).2).symm
    _ = cost (minimum own).1 own (minimum own).2 - cost false own false := by
      rw [← hValue own, ← hRows false own]
    _ = _ := by rw [hMinimumFalse own]

end BurnsideX.Proof
