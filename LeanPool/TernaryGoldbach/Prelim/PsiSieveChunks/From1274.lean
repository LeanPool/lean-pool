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

/-- Prime counts and logarithm checkpoints from `369408006` through `369817855`. -/
def gs1274 : List (ℕ × ℕ × ℕ) := [(11284, 19727442842, 19727442847), (11620, 0, 0), (12153, 0, 0),
  (11955, 0, 0), (11916, 0, 0), (11857, 0, 0), (12291, 0, 0), (12114, 0, 0), (12429, 0, 0), (12823,
  0, 0), (13002, 0, 0), (12863, 0, 0), (12764, 0, 0), (12449, 0, 0), (12627, 0, 0), (12626, 0, 0),
  (12489, 0, 0), (11738, 0, 0), (11621, 0, 0), (11285, 0, 0), (11087, 0, 0), (11068, 0, 0), (11128,
  0, 0), (11028, 0, 0), (10516, 0, 0), (10752, 0, 0), (10852, 0, 0), (11147, 0, 0), (11166, 0, 0),
  (11325, 0, 0), (10891, 0, 0), (10949, 0, 0), (11148, 0, 0), (11482, 0, 0), (11404, 0, 0)]

theorem chunk1274 : resEqT (outerT3 2 1 1 10 369408006 369380850742330899 369382534239389955
  19727412263 19727412339 gs1274)
    369817855 369791211837660948 369792895996705507 19728521121 19728521196 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
