/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPrimeTable.Checker

/-!
# Kernel checks of the bounded prime table
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem primeBlock0 : checkPrimeBlock 0 = true := by decide +kernel

theorem primeBlock1 : checkPrimeBlock 64 = true := by decide +kernel

theorem primeBlock2 : checkPrimeBlock 128 = true := by decide +kernel

theorem primeBlock3 : checkPrimeBlock 192 = true := by decide +kernel

theorem primeBlock4 : checkPrimeBlock 256 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallMu
