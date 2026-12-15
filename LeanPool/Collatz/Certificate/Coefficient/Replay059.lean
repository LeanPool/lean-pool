/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.CoeffStopDefs

/-! # Kernel check on one finite interval -/

public section

namespace Collatz.Certificate

theorem coefficient_120832_122880 : kallFrom (cstCheck 1000) 120832 2048 = true := by decide +kernel

end Collatz.Certificate
