/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Order.Basic

/-! # Deleting a uniformly short or high terminal side preserves its outcome

The predecessor crossing identifies the status after fixing a vanished
terminal label to its physical short orientation. Actual changes of the
eligible occurrence enumeration must separately identify that predecessor
row; this scalar lemma does not assume such an identification.
-/

@[expose] public section

namespace ART

/-- A terminal label with one uniformly low orientation and one uniformly
high orientation can be removed without changing status: use its short
orientation in the predecessor row. The original continuation crossing
determines the predecessor's status in both cases. -/
theorem threshold_scan_outcome_before_marginal_terminal {α : Type*} [LinearOrder α]
    (terminal predecessor : Bool → α) (terminalThreshold predecessorThreshold : α)
    (selected short : Bool)
    (hshort : terminal short ≤ terminalThreshold)
    (hlong : terminalThreshold < terminal (!short))
    (hcross : predecessor selected ≤ predecessorThreshold ∧
      predecessorThreshold < predecessor (!selected)) :
    terminal selected ≤ terminalThreshold ↔ predecessor short ≤ predecessorThreshold := by
  by_cases hsame : selected = short
  · subst selected
    exact ⟨fun _ => hcross.1, fun _ => hshort⟩
  · have hflip : selected = !short := by
      cases selected <;> cases short
      · exact False.elim (hsame rfl)
      · rfl
      · rfl
      · exact False.elim (hsame rfl)
    have hterminalHigh : terminalThreshold < terminal selected := by rw [hflip]; exact hlong
    have hpredecessorHigh : predecessorThreshold < predecessor short := by
      simpa only [hflip, Bool.not_not] using hcross.2
    exact ⟨fun h => False.elim ((not_le_of_gt hterminalHigh) h),
      fun h => False.elim ((not_le_of_gt hpredecessorHigh) h)⟩

end ART
