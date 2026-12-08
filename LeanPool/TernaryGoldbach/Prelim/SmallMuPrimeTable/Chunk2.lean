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

theorem primeBlock10 : checkPrimeBlock 640 = true := by decide +kernel

theorem primeBlock11 : checkPrimeBlock 704 = true := by decide +kernel

theorem primeBlock12 : checkPrimeBlock 768 = true := by decide +kernel

theorem primeBlock13 : checkPrimeBlock 832 = true := by decide +kernel

theorem primeBlock14 : checkPrimeBlock 896 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallMu
