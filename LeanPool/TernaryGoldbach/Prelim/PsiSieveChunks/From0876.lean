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

/-- Prime counts and logarithm checkpoints from `208912654` through `209313148`. -/
def gs876 : List (ℕ × ℕ × ℕ) := [(11170, 19157480263, 19157480268), (11514, 0, 0), (11648, 0, 0),
  (11458, 0, 0), (11552, 0, 0), (11055, 0, 0), (11189, 0, 0), (11380, 0, 0), (11170, 0, 0), (10998,
  0, 0), (10805, 0, 0), (10346, 0, 0), (10538, 0, 0), (10595, 0, 0), (10423, 0, 0), (10174, 0, 0),
  (10097, 0, 0), (10135, 0, 0), (10481, 0, 0), (10058, 0, 0), (10404, 0, 0), (10423, 0, 0), (10366,
  0, 0), (10384, 0, 0), (10461, 0, 0), (10002, 0, 0), (10595, 0, 0), (10653, 0, 0), (10213, 0, 0),
  (10155, 0, 0), (9944, 0, 0), (9963, 0, 0), (10136, 0, 0), (9829, 0, 0), (10270, 0, 0), (9849, 0,
  0), (9925, 0, 0), (10136, 0, 0)]

theorem chunk876 : resEqT (outerT3 2 1 1 10 208912654 208894916446387016 208896193622433968
  19157426731 19157426870 gs876)
    209313148 209294387410395369 209295665641070536 19159341936 19159342071 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
