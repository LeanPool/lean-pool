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

/-- Prime counts and logarithm checkpoints from `776736496` through `777139786`. -/
def gs2272 : List (ℕ × ℕ × ℕ) := [(11833, 20470626952, 20470626957), (11484, 0, 0), (11137, 0, 0),
  (10747, 0, 0), (10809, 0, 0), (10932, 0, 0), (10809, 0, 0), (11198, 0, 0), (11177, 0, 0), (11628,
  0, 0), (11239, 0, 0), (11361, 0, 0), (12181, 0, 0), (12221, 0, 0), (12283, 0, 0), (12488, 0, 0),
  (12590, 0, 0), (12406, 0, 0), (12794, 0, 0), (12693, 0, 0), (13061, 0, 0), (13368, 0, 0), (12938,
  0, 0), (13020, 0, 0), (13122, 0, 0), (13000, 0, 0), (12651, 0, 0), (12775, 0, 0), (12487, 0, 0),
  (12898, 0, 0), (12938, 0, 0), (13388, 0, 0), (13634, 0, 0)]

theorem chunk2272 : resEqT (outerT3 2 1 1 10 776736496 776692589310892570 776694977501700944
  20470611697 20470611746 gs2272)
    777139786 777097584881527460 777099973385506734 20471130773 20471130820 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
