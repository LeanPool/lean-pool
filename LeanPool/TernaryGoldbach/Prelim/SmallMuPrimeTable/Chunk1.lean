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

theorem primeBlock5 : checkPrimeBlock 320 = true := by decide +kernel

theorem primeBlock6 : checkPrimeBlock 384 = true := by decide +kernel

theorem primeBlock7 : checkPrimeBlock 448 = true := by decide +kernel

theorem primeBlock8 : checkPrimeBlock 512 = true := by decide +kernel

theorem primeBlock9 : checkPrimeBlock 576 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallMu
