/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `273558936` through `273969410`. -/
def gs1039 : List (ℕ × ℕ × ℕ) := [(12589, 19427073661, 19427073666), (11871, 0, 0), (11657, 0, 0),
  (12181, 0, 0), (11988, 0, 0), (12278, 0, 0), (12240, 0, 0), (12124, 0, 0), (12045, 0, 0), (11735,
  0, 0), (11988, 0, 0), (12026, 0, 0), (12492, 0, 0), (12785, 0, 0), (12473, 0, 0), (12531, 0, 0),
  (12551, 0, 0), (12474, 0, 0), (12823, 0, 0), (13212, 0, 0), (12765, 0, 0), (12512, 0, 0), (12998,
  0, 0), (12823, 0, 0), (12552, 0, 0), (12648, 0, 0), (12765, 0, 0), (12921, 0, 0), (12590, 0, 0),
  (12124, 0, 0), (12085, 0, 0), (12649, 0, 0), (12979, 0, 0)]

theorem chunk1039 : resEqT (outerT3 2 1 1 10 273558936 273538446376913348 273539900857592442
  19427027593 19427027694 gs1039)
    273969410 273949867986390500 273951323431081501 19428526963 19428527067 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
