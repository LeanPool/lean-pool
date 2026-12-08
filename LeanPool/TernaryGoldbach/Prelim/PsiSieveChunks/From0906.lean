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

/-- Prime counts and logarithm checkpoints from `220717574` through `221001042`. -/
def gs906 : List (ℕ × ℕ × ℕ) := [(7992, 19212430703, 19212430708), (7878, 0, 0), (7244, 0, 0),
  (7493, 0, 0), (7455, 0, 0), (7052, 0, 0), (6878, 0, 0), (7225, 0, 0), (7378, 0, 0), (7455, 0, 0),
  (7186, 0, 0), (7147, 0, 0), (6533, 0, 0), (6687, 0, 0), (6148, 0, 0), (6514, 0, 0), (6705, 0, 0),
  (6822, 0, 0), (7013, 0, 0), (6936, 0, 0), (6821, 0, 0), (7129, 0, 0), (7167, 0, 0), (7205, 0, 0),
  (7167, 0, 0), (7167, 0, 0), (7301, 0, 0), (7340, 0, 0), (6975, 0, 0), (7071, 0, 0), (6783, 0, 0),
  (6994, 0, 0), (6937, 0, 0), (7263, 0, 0), (7378, 0, 0), (7302, 0, 0), (6936, 0, 0), (7168, 0, 0),
  (6744, 0, 0), (6879, 0, 0)]

theorem chunk906 : resEqT (outerT3 2 1 1 10 220717574 220695853863946831 220697163115909689
  19212394451 19212394544 gs906)
    221001042 220978170006618010 220979479731406813 19213677934 19213678016 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
