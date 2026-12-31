/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterParityCore

@[expose] public section
namespace TraceCounter.Five

theorem step2413 : ColourStep H evenCycles := by decide +kernel
theorem step1243 : ColourStep c1243 evenCycles := by decide +kernel
theorem step1324 : ColourStep c1324 evenCycles := by decide +kernel
theorem step1432 : ColourStep c1432 evenCycles := by decide +kernel
theorem step2134 : ColourStep G' evenCycles := by decide +kernel
theorem step3214 : ColourStep c3214 evenCycles := by decide +kernel

theorem oddClosed (Z : Graph 5) (hz : Z ∈ oddCycles) : ColourStep Z evenCycles := by
  simp only [oddCycles, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step2413
  · exact step1243
  · exact step1324
  · exact step1432
  · exact step2134
  · exact step3214

theorem oddSwitch {X Y : Graph 5} {a b c d : Fin 5}
    (h : Painted X oddCycles) (sw : Switch X Y a b c d) : Painted Y evenCycles := by
  obtain ⟨Z,hz,p⟩ := h
  exact ColourStep.transfer (oddClosed Z hz) p sw

end TraceCounter.Five
