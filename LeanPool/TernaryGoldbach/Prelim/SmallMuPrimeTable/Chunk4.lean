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

theorem primeBlock20 : checkPrimeBlock 1280 = true := by decide +kernel

theorem primeBlock21 : checkPrimeBlock 1344 = true := by decide +kernel

theorem primeBlock22 : checkPrimeBlock 1408 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallMu
