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

/-- Prime counts and logarithm checkpoints from `738472421` through `738892238`. -/
def gs2178 : List (ℕ × ℕ × ℕ) := [(22667, 20420125006, 20420125011), (22055, 0, 0), (21585, 0, 0),
  (21646, 0, 0), (21279, 0, 0), (21380, 0, 0), (21687, 0, 0), (21279, 0, 0), (21626, 0, 0), (20911,
  0, 0), (21320, 0, 0), (21769, 0, 0), (21871, 0, 0), (22565, 0, 0), (23219, 0, 0), (23648, 0, 0),
  (23566, 0, 0), (23423, 0, 0), (22321, 0, 0)]

theorem chunk2178 : resEqT (outerT3 2 1 1 10 738472421 738440739213694155 738443082350778289
  20420094297 20420094334 gs2178)
    738892238 738860602324011445 738862946077270226 20420662629 20420662666 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
