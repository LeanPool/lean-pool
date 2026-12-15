/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187TrapRawTransport

/-! The physical state is unchanged when the trap coordinate is erased. -/

@[expose] public section

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

theorem oscillatorHilbertEraseTrap_state (z : oscillatorHilbertGraph N M ωx ωy) :
    oscillatorHilbertState N M 0 0 (oscillatorHilbertEraseTrap N M ωx ωy z) =
      oscillatorHilbertState N M ωx ωy z := by
  simpa only [oscillatorHilbertState_apply] using oscillatorHilbertEraseTrap_rawState z

end C187.PassB
