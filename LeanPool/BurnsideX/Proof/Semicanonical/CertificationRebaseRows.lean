/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureTables

/-! # The initial comparison value survives a change of anchor orientation

The original-side tie rule may choose a different physical anchor after
rebasing. An additive rectangle still gives the same selected first-row
measure at every right-neighbour choice. Literal witness equality is not
asserted.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An initial choice made at one right-neighbour value is weakly minimal
at every right-neighbour value. The existing rectangle orientation theorem
includes the original-side tie convention. -/
theorem rational_rectangle_initial_choice_minimal
    (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (b sample : Bool)
    (hinitial : cost b sample ≤ cost (!b) sample ∧
      (cost b sample = cost (!b) sample → b = false)) :
    ∀ right, cost b right ≤ cost (!b) right := by
  obtain ⟨selected, hselected, _⟩ :=
    exists_unique_orientation_of_rational_rectangle cost hrectangle
  obtain ⟨_, _, hunique⟩ :=
    exists_unique_nondecreasing_toggle_choice (fun l => cost l sample)
  have hsame : b = selected :=
    (hunique b hinitial).trans (hunique selected (hselected sample)).symm
  intro right
  simpa only [hsame] using (hselected right).1

/-- Flip the meaning of the anchor bit and apply the tie-original rule
again. The selected first-row value is unchanged for every right bit,
although the selected physical anchor need not be the same in a tie. -/
theorem rational_rectangle_initial_values_eq_after_anchor_flip
    (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (b c sample otherSample : Bool)
    (hb : cost b sample ≤ cost (!b) sample ∧
      (cost b sample = cost (!b) sample → b = false))
    (hc : cost (!c) otherSample ≤ cost c otherSample ∧
      (cost (!c) otherSample = cost c otherSample → c = false)) :
    ∀ right, cost b right = cost (!c) right := by
  have hflipped : (fun l q => cost (!l) q) false false +
      (fun l q => cost (!l) q) true true =
      (fun l q => cost (!l) q) true false + (fun l q => cost (!l) q) false true := by
    simpa only [Bool.not_false, Bool.not_true] using hrectangle.symm
  have hbMin := rational_rectangle_initial_choice_minimal cost hrectangle b sample hb
  have hcMin := rational_rectangle_initial_choice_minimal (fun l q => cost (!l) q)
    hflipped c otherSample (by simpa only [Bool.not_not] using hc)
  intro right
  by_cases hsame : b = !c
  · rw [hsame]
  · have hsame' : b = c := by
      cases b <;> cases c
      · rfl
      · exact False.elim (hsame rfl)
      · exact False.elim (hsame rfl)
      · rfl
    subst b
    exact le_antisymm (hbMin right) (by simpa only [Bool.not_not] using hcMin right)

end BurnsideX.Proof
