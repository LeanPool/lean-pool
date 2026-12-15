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

/-- Prime counts and logarithm checkpoints from `764729712` through `765135150`. -/
def gs2242 : List (ℕ × ℕ × ℕ) := [(13358, 20455050477, 20455050482), (13296, 0, 0), (12764, 0, 0),
  (12356, 0, 0), (12089, 0, 0), (12212, 0, 0), (12499, 0, 0), (12621, 0, 0), (12437, 0, 0), (12478,
  0, 0), (12683, 0, 0), (12908, 0, 0), (13398, 0, 0), (13501, 0, 0), (13317, 0, 0), (13787, 0, 0),
  (13767, 0, 0), (13563, 0, 0), (13030, 0, 0), (13010, 0, 0), (12704, 0, 0), (12866, 0, 0), (12704,
  0, 0), (12212, 0, 0), (11783, 0, 0), (12273, 0, 0), (12458, 0, 0), (12090, 0, 0), (11824, 0, 0),
  (12048, 0, 0), (11517, 0, 0), (11885, 0, 0)]

theorem chunk2242 : resEqT (outerT3 2 1 1 10 764729712 764687762718081710 764690140256250701
  20455032991 20455033033 gs2242)
    765135150 765091816056242017 765094193922735268 20455563020 20455563066 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
