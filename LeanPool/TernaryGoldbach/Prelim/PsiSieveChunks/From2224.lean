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

/-- Prime counts and logarithm checkpoints from `757379100` through `757789212`. -/
def gs2224 : List (ℕ × ℕ × ℕ) := [(20139, 20445401066, 20445401071), (20017, 0, 0), (20119, 0, 0),
  (20139, 0, 0), (20712, 0, 0), (20876, 0, 0), (21305, 0, 0), (21141, 0, 0), (21183, 0, 0), (21305,
  0, 0), (21039, 0, 0), (20794, 0, 0), (21366, 0, 0), (21122, 0, 0), (20508, 0, 0), (20610, 0, 0),
  (19710, 0, 0), (19424, 0, 0), (19445, 0, 0), (19158, 0, 0)]

theorem chunk2224 : resEqT (outerT3 2 1 1 10 757379100 757344198482212126 757346567854274230
  20445374458 20445374496 gs2224)
    757789212 757753335994083738 757755705908807388 20445915801 20445915842 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
