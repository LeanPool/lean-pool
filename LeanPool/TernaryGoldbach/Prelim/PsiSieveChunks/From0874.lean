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

/-- Prime counts and logarithm checkpoints from `208106174` through `208509595`. -/
def gs874 : List (ℕ × ℕ × ℕ) := [(12087, 19153617036, 19153617041), (12144, 0, 0), (12279, 0, 0),
  (12642, 0, 0), (12489, 0, 0), (12834, 0, 0), (13236, 0, 0), (12681, 0, 0), (12719, 0, 0), (13198,
  0, 0), (13390, 0, 0), (13064, 0, 0), (13236, 0, 0), (12662, 0, 0), (12451, 0, 0), (12490, 0, 0),
  (12413, 0, 0), (12164, 0, 0), (11647, 0, 0), (10785, 0, 0), (10861, 0, 0), (10727, 0, 0), (10862,
  0, 0), (10747, 0, 0), (10765, 0, 0), (10785, 0, 0), (10920, 0, 0), (11244, 0, 0), (10920, 0, 0),
  (11149, 0, 0), (11149, 0, 0), (10996, 0, 0), (11015, 0, 0), (10670, 0, 0)]

theorem chunk874 : resEqT (outerT3 2 1 1 10 208106174 208089409877323834 208090684746044940
  19153558881 19153559036 gs874)
    208509595 208491673468594193 208492949542165410 19155495546 19155495692 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
