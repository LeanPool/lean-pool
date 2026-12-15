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

/-- Prime counts and logarithm checkpoints from `362517654` through `362918400`. -/
def gs1257 : List (ℕ × ℕ × ℕ) := [(11589, 19708615697, 19708615702), (11609, 0, 0), (12200, 0, 0),
  (12201, 0, 0), (12259, 0, 0), (11865, 0, 0), (11609, 0, 0), (11590, 0, 0), (11885, 0, 0), (11570,
  0, 0), (11490, 0, 0), (11393, 0, 0), (11727, 0, 0), (12023, 0, 0), (11610, 0, 0), (11392, 0, 0),
  (11846, 0, 0), (11510, 0, 0), (11492, 0, 0), (11451, 0, 0), (11472, 0, 0), (10899, 0, 0), (10880,
  0, 0), (10782, 0, 0), (10703, 0, 0), (10013, 0, 0), (10367, 0, 0), (10959, 0, 0), (11018, 0, 0),
  (11630, 0, 0), (11865, 0, 0), (11649, 0, 0), (11492, 0, 0), (11589, 0, 0), (11117, 0, 0)]

theorem chunk1257 : resEqT (outerT3 2 1 1 10 362517654 362491163880869776 362492834527857856
  19708583693 19708583768 gs1257)
    362918400 362891495530925961 362893166820888710 19709688538 19709688614 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
