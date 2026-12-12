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

/-- Prime counts and logarithm checkpoints from `228638652` through `229041164`. -/
def gs927 : List (ℕ × ℕ × ℕ) := [(10106, 19247697574, 19247697579), (10414, 0, 0), (9971, 0, 0),
  (10144, 0, 0), (10529, 0, 0), (11241, 0, 0), (10915, 0, 0), (10837, 0, 0), (10760, 0, 0), (11049,
  0, 0), (10838, 0, 0), (11030, 0, 0), (11145, 0, 0), (11261, 0, 0), (10895, 0, 0), (11069, 0, 0),
  (10934, 0, 0), (10645, 0, 0), (10337, 0, 0), (10414, 0, 0), (10241, 0, 0), (9894, 0, 0), (9933, 0,
  0), (9606, 0, 0), (9510, 0, 0), (9605, 0, 0), (10068, 0, 0), (10434, 0, 0), (10356, 0, 0), (10318,
  0, 0), (10145, 0, 0), (10318, 0, 0), (10646, 0, 0), (11030, 0, 0), (11185, 0, 0), (11280, 0, 0),
  (11840, 0, 0), (11569, 0, 0)]

theorem chunk927 : resEqT (outerT3 2 1 1 10 228638652 228618516798951578 228619845639516865
  19247653327 19247653429 gs927)
    229041164 229022408296770132 229023738112253471 19249412241 19249412363 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
