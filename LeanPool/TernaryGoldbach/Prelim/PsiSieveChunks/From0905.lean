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

/-- Prime counts and logarithm checkpoints from `220412261` through `220717574`. -/
def gs905 : List (ℕ × ℕ × ℕ) := [(7858, 19211045913, 19211045918), (7857, 0, 0), (7762, 0, 0),
  (8108, 0, 0), (7397, 0, 0), (7358, 0, 0), (7512, 0, 0), (7435, 0, 0), (7339, 0, 0), (7378, 0, 0),
  (7570, 0, 0), (7800, 0, 0), (7570, 0, 0), (7704, 0, 0), (7474, 0, 0), (7051, 0, 0), (7109, 0, 0),
  (7512, 0, 0), (7532, 0, 0), (7550, 0, 0), (7954, 0, 0), (7340, 0, 0), (7147, 0, 0), (7090, 0, 0),
  (7531, 0, 0), (7935, 0, 0), (7724, 0, 0), (7820, 0, 0), (7666, 0, 0), (7800, 0, 0), (7417, 0, 0),
  (7743, 0, 0), (8223, 0, 0), (8242, 0, 0), (8128, 0, 0), (7877, 0, 0), (7724, 0, 0), (7589, 0, 0),
  (7590, 0, 0), (7897, 0, 0)]

theorem chunk905 : resEqT (outerT3 2 1 1 10 220412261 220390426472501394 220391735173057770
  19211010215 19211010313 gs905)
    220717574 220695853863946831 220697163115909689 19212394451 19212394544 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
