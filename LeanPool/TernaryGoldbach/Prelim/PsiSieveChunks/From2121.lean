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

/-- Prime counts and logarithm checkpoints from `714887152` through `715304549`. -/
def gs2121 : List (ℕ × ℕ × ℕ) := [(25470, 20387670884, 20387670889), (24594, 0, 0), (25046, 0, 0),
  (24916, 0, 0), (25542, 0, 0), (25458, 0, 0), (25848, 0, 0), (26192, 0, 0), (27304, 0, 0), (26547,
  0, 0), (26546, 0, 0), (27093, 0, 0), (26754, 0, 0), (26852, 0, 0), (26668, 0, 0), (26567, 0, 0)]

theorem chunk2121 : resEqT (outerT3 2 1 1 10 714887152 714862181761416943 714864486130434345
  20387635239 20387635278 gs2121)
    715304549 715277972777011736 715280277891018392 20388218934 20388218972 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
