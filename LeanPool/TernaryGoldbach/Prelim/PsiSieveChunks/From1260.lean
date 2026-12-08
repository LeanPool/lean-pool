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

/-- Prime counts and logarithm checkpoints from `363725716` through `364133745`. -/
def gs1260 : List (ℕ × ℕ × ℕ) := [(12380, 19711944648, 19711944653), (12912, 0, 0), (13444, 0, 0),
  (13385, 0, 0), (13286, 0, 0), (13267, 0, 0), (13248, 0, 0), (12971, 0, 0), (13050, 0, 0), (13168,
  0, 0), (12972, 0, 0), (13661, 0, 0), (13287, 0, 0), (13326, 0, 0), (13228, 0, 0), (12853, 0, 0),
  (12853, 0, 0), (12577, 0, 0), (12499, 0, 0), (12203, 0, 0), (12439, 0, 0), (12203, 0, 0), (12459,
  0, 0), (12025, 0, 0), (12006, 0, 0), (12617, 0, 0), (12597, 0, 0), (12045, 0, 0), (12045, 0, 0),
  (12065, 0, 0), (12282, 0, 0), (12676, 0, 0)]

theorem chunk1260 : resEqT (outerT3 2 1 1 10 363725716 363699952881938140 363701625606700981
  19711910577 19711910651 gs1260)
    364133745 364108769460313077 364110442913394538 19713031752 19713031827 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
