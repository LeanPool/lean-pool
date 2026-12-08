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

/-- Prime counts and logarithm checkpoints from `884531091` through `884932284`. -/
def gs2533 : List (ℕ × ℕ × ℕ) := [(24454, 20600595865, 20600595870), (23485, 0, 0), (24681, 0, 0),
  (24330, 0, 0), (24021, 0, 0), (24289, 0, 0), (24145, 0, 0), (24351, 0, 0), (23238, 0, 0), (23671,
  0, 0), (23898, 0, 0), (23939, 0, 0), (23094, 0, 0), (22951, 0, 0), (22332, 0, 0), (22414, 0, 0),
  (21900, 0, 0)]

theorem chunk2533 : resEqT (outerT3 2 1 1 10 884531091 884496063315391810 884498610592234663
  20600568207 20600568238 gs2533)
    884932284 884894667830356208 884897215624157067 20601021670 20601021699 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
