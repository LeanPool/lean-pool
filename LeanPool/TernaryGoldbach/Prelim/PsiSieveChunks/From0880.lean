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

/-- Prime counts and logarithm checkpoints from `210531562` through `210939443`. -/
def gs880 : List (ℕ × ℕ × ℕ) := [(12017, 19165203213, 19165203218), (12075, 0, 0), (12113, 0, 0),
  (11826, 0, 0), (11519, 0, 0), (11519, 0, 0), (11788, 0, 0), (12113, 0, 0), (12229, 0, 0), (12496,
  0, 0), (12344, 0, 0), (12075, 0, 0), (11654, 0, 0), (12152, 0, 0), (11749, 0, 0), (11673, 0, 0),
  (11347, 0, 0), (11443, 0, 0), (11386, 0, 0), (11481, 0, 0), (11386, 0, 0), (11385, 0, 0), (11251,
  0, 0), (11309, 0, 0), (11520, 0, 0), (11328, 0, 0), (11233, 0, 0), (10906, 0, 0), (11309, 0, 0),
  (11463, 0, 0), (11712, 0, 0), (11673, 0, 0), (11405, 0, 0), (11520, 0, 0), (11482, 0, 0)]

theorem chunk880 : resEqT (outerT3 2 1 1 10 210531562 210514560114362500 210515842269083222
  19165146062 19165146211 gs880)
    210939443 210921916127733004 210923199460285680 19167081580 19167081723 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
