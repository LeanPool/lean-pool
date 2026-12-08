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

/-- Prime counts and logarithm checkpoints from `222313277` through `222679834`. -/
def gs911 : List (ℕ × ℕ × ℕ) := [(9553, 19219641070, 19219641075), (9322, 0, 0), (9418, 0, 0),
  (9495, 0, 0), (9630, 0, 0), (9188, 0, 0), (8957, 0, 0), (9130, 0, 0), (8803, 0, 0), (8573, 0, 0),
  (8649, 0, 0), (8438, 0, 0), (8535, 0, 0), (8553, 0, 0), (8458, 0, 0), (8265, 0, 0), (8457, 0, 0),
  (8304, 0, 0), (8611, 0, 0), (8938, 0, 0), (9054, 0, 0), (8476, 0, 0), (8458, 0, 0), (8727, 0, 0),
  (8342, 0, 0), (8784, 0, 0), (8804, 0, 0), (9284, 0, 0), (9592, 0, 0), (9572, 0, 0), (9669, 0, 0),
  (9822, 0, 0), (9823, 0, 0), (10072, 0, 0), (10034, 0, 0), (9804, 0, 0), (9822, 0, 0), (9842, 0,
  0), (10572, 0, 0), (10727, 0, 0)]

theorem chunk911 : resEqT (outerT3 2 1 1 10 222313277 222293009695604929 222294321981165444
  19219598047 19219598157 gs911)
    222679834 222660715272012422 222662028350406419 19221245522 19221245632 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
