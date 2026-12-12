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

theorem primeBlock15 : checkPrimeBlock 960 = true := by decide +kernel

theorem primeBlock16 : checkPrimeBlock 1024 = true := by decide +kernel

theorem primeBlock17 : checkPrimeBlock 1088 = true := by decide +kernel

theorem primeBlock18 : checkPrimeBlock 1152 = true := by decide +kernel

theorem primeBlock19 : checkPrimeBlock 1216 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallMu
