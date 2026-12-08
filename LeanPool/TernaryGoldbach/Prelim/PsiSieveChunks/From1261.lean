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

/-- Prime counts and logarithm checkpoints from `364133745` through `364535390`. -/
def gs1261 : List (ℕ × ℕ × ℕ) := [(13189, 19713068006, 19713068011), (13405, 0, 0), (13386, 0, 0),
  (13425, 0, 0), (13268, 0, 0), (13800, 0, 0), (14470, 0, 0), (13603, 0, 0), (13445, 0, 0), (12696,
  0, 0), (12539, 0, 0), (12242, 0, 0), (12578, 0, 0), (12263, 0, 0), (12321, 0, 0), (12282, 0, 0),
  (11967, 0, 0), (12282, 0, 0), (13091, 0, 0), (12538, 0, 0), (12559, 0, 0), (12479, 0, 0), (12243,
  0, 0), (12223, 0, 0), (11750, 0, 0), (11987, 0, 0), (11928, 0, 0), (11789, 0, 0), (11829, 0, 0),
  (11376, 0, 0), (11356, 0, 0), (11336, 0, 0)]

theorem chunk1261 : resEqT (outerT3 2 1 1 10 364133745 364108769460313077 364110442913394538
  19713031752 19713031827 gs1261)
    364535390 364508461987484991 364510136142226880 19714134158 19714134235 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
