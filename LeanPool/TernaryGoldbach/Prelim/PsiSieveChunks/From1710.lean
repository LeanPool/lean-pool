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

/-- Prime counts and logarithm checkpoints from `546218671` through `546626197`. -/
def gs1710 : List (ℕ × ℕ × ℕ) := [(10905, 20118549912, 20118549917), (10583, 0, 0), (10824, 0, 0),
  (10764, 0, 0), (11207, 0, 0), (11045, 0, 0), (11307, 0, 0), (11428, 0, 0), (11106, 0, 0), (10965,
  0, 0), (11147, 0, 0), (11367, 0, 0), (11207, 0, 0), (11126, 0, 0), (11126, 0, 0), (11207, 0, 0),
  (11730, 0, 0), (11367, 0, 0), (11770, 0, 0), (11750, 0, 0), (11750, 0, 0), (11951, 0, 0), (11589,
  0, 0), (11267, 0, 0), (10724, 0, 0), (10161, 0, 0), (10221, 0, 0), (10764, 0, 0), (10845, 0, 0),
  (10321, 0, 0), (10342, 0, 0), (10060, 0, 0), (10241, 0, 0), (10784, 0, 0), (10764, 0, 0), (10724,
  0, 0), (11087, 0, 0)]

theorem chunk1710 : resEqT (outerT3 2 1 1 10 546218671 546182833997067311 546184854239685507
  20118529921 20118529976 gs1710)
    546626197 546590462881283638 546592483533556165 20119275729 20119275787 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
