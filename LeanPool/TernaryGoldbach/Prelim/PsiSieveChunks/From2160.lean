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

/-- Prime counts and logarithm checkpoints from `731023331` through `731435652`. -/
def gs2160 : List (ℕ × ℕ × ℕ) := [(24472, 20409989407, 20409989412), (24534, 0, 0), (24452, 0, 0),
  (24799, 0, 0), (25023, 0, 0), (25432, 0, 0), (25167, 0, 0), (25779, 0, 0), (25697, 0, 0), (25983,
  0, 0), (27270, 0, 0), (27065, 0, 0), (26779, 0, 0), (27045, 0, 0), (26493, 0, 0), (26331, 0, 0)]

theorem chunk2160 : resEqT (outerT3 2 1 1 10 731023331 730993728547174249 730996060153741606
  20409955916 20409955956 gs2160)
    731435652 731408015186572299 731410347509760285 20410519787 20410519828 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
