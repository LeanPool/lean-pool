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

/-- Prime counts and logarithm checkpoints from `937101962` through `937502543`. -/
def gs2661 : List (ℕ × ℕ × ℕ) := [(24439, 20658328728, 20658328733), (24109, 0, 0), (23779, 0, 0),
  (23345, 0, 0), (23324, 0, 0), (22745, 0, 0), (23035, 0, 0), (23366, 0, 0), (22497, 0, 0), (22622,
  0, 0), (23655, 0, 0), (23634, 0, 0), (24006, 0, 0), (23655, 0, 0), (24048, 0, 0), (24006, 0, 0),
  (24316, 0, 0)]

theorem chunk2661 : resEqT (outerT3 2 1 1 10 937101962 937065177524622530 937067785522396097
  20658302636 20658302668 gs2661)
    937502543 937465332756518568 937467941241766715 20658730010 20658730042 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
