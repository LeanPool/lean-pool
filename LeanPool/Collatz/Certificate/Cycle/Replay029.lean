/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Defs

/-! # Kernel check on one finite interval -/

public section

namespace Collatz.Certificate

theorem cycle_174000_180000 : kallFrom (cycCheck2 7281311744) 174000 6000 = true := by decide +kernel

end Collatz.Certificate
