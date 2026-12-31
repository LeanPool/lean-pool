/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterParityCore

@[expose] public section
namespace TraceCounter.Five

theorem step1342 : ColourStep c1342 oddCycles := by decide +kernel
theorem step1423 : ColourStep c1423 oddCycles := by decide +kernel
theorem step2143 : ColourStep c2143 oddCycles := by decide +kernel
theorem step2314 : ColourStep c2314 oddCycles := by decide +kernel
theorem step3124 : ColourStep c3124 oddCycles := by decide +kernel

theorem evenClosed (Z : Graph 5) (hz : Z ∈ evenCycles) : ColourStep Z oddCycles := by
  simp only [evenCycles, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step1234
  · exact step1342
  · exact step1423
  · exact step2143
  · exact step2314
  · exact step3124

theorem evenSwitch {X Y : Graph 5} {a b c d : Fin 5}
    (h : Painted X evenCycles) (sw : Switch X Y a b c d) : Painted Y oddCycles := by
  obtain ⟨Z,hz,p⟩ := h
  exact ColourStep.transfer (evenClosed Z hz) p sw

end TraceCounter.Five
