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

/-- Prime counts and logarithm checkpoints from `724429996` through `724831060`. -/
def gs2144 : List (ℕ × ℕ × ℕ) := [(22194, 20400926325, 20400926330), (22310, 0, 0), (22458, 0, 0),
  (22972, 0, 0), (23040, 0, 0), (22386, 0, 0), (22560, 0, 0), (22430, 0, 0), (22636, 0, 0), (22310,
  0, 0), (22744, 0, 0), (22374, 0, 0), (22176, 0, 0), (22506, 0, 0), (22334, 0, 0), (21730, 0, 0),
  (20700, 0, 0), (21204, 0, 0)]

theorem chunk2144 : resEqT (outerT3 2 1 1 10 724429996 724407146502297550 724409467425140596
  20400895671 20400895710 gs2144)
    724831060 724810212166106767 724812533697101729 20401449146 20401449184 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
