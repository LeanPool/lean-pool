/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187TrapTupleReadback
public import LeanPool.C187.C187TrapGraphProjection

/-! Transport the raw state-coordinate equality to the physical graph. -/

@[expose] public section

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

theorem oscillatorHilbertEraseTrap_rawState (z : oscillatorHilbertGraph N M ωx ωy) :
    (oscillatorHilbertEraseTrap N M ωx ωy z).val.fst = z.val.fst := by
  change (eraseTrapTuple z.val).fst = z.val.fst
  exact eraseTrapTuple_fst z.val

end C187.PassB
