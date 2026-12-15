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

/-- Prime counts and logarithm checkpoints from `884112211` through `884531091`. -/
def gs2532 : List (ℕ × ℕ × ℕ) := [(24021, 20600121715, 20600121720), (23794, 0, 0), (23526, 0, 0),
  (23567, 0, 0), (22517, 0, 0), (21755, 0, 0), (22022, 0, 0), (22661, 0, 0), (22311, 0, 0), (22537,
  0, 0), (22785, 0, 0), (22723, 0, 0), (23321, 0, 0), (23711, 0, 0), (24083, 0, 0), (24412, 0, 0),
  (24639, 0, 0), (24495, 0, 0)]

theorem chunk2532 : resEqT (outerT3 2 1 1 10 884112211 884076764417089527 884079311157282296
  20600094534 20600094565 gs2532)
    884531091 884496063315391810 884498610592234663 20600568207 20600568238 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
