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

/-- Prime counts and logarithm checkpoints from `517400288` through `517807559`. -/
def gs1639 : List (ℕ × ℕ × ℕ) := [(9932, 20064346578, 20064346583), (10073, 0, 0), (10334, 0, 0),
  (10414, 0, 0), (10674, 0, 0), (11116, 0, 0), (11719, 0, 0), (11698, 0, 0), (11076, 0, 0), (11016,
  0, 0), (10875, 0, 0), (10976, 0, 0), (10956, 0, 0), (10614, 0, 0), (10495, 0, 0), (10674, 0, 0),
  (10735, 0, 0), (10756, 0, 0), (10715, 0, 0), (10574, 0, 0), (10936, 0, 0), (11076, 0, 0), (10434,
  0, 0), (10154, 0, 0), (10674, 0, 0), (10495, 0, 0), (10374, 0, 0), (10554, 0, 0), (10756, 0, 0),
  (10474, 0, 0), (10394, 0, 0), (10675, 0, 0), (10816, 0, 0), (10574, 0, 0), (10736, 0, 0), (10474,
  0, 0), (11137, 0, 0), (11116, 0, 0)]

theorem chunk1639 : resEqT (outerT3 2 1 1 10 517400288 517364728095621542 517366711629966116
  20064327353 20064327414 gs1639)
    517807559 517773446244791924 517775430201909618 20065114198 20065114252 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
