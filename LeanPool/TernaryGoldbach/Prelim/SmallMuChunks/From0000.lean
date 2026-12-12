/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w0 : walk 0 0 0 0 0 0 2000 = some (610, 605, 2833569655106860, 2830250099665002) := by
  decide +kernel

theorem w1 : walk 0 2000 610 605 2833569655106860 2830250099665002 2000 = some (1212, 1221,
  3042257381565918, 3043908474194229) := by
  decide +kernel

theorem w2 : walk 0 4000 1212 1221 3042257381565918 3043908474194229 2000 = some (1823, 1823,
  3166296637587466, 3165823717157419) := by
  decide +kernel

theorem w3 : walk 0 6000 1823 1823 3166296637587466 3165823717157419 2000 = some (2432, 2433,
  3253761339754362, 3253732896719472) := by
  decide +kernel

theorem w4 : walk 0 8000 2432 2433 3253761339754362 3253732896719472 2000 = some (3030, 3053,
  3320665232046871, 3322747931814341) := by
  decide +kernel

theorem w5 : walk 0 10000 3030 3053 3320665232046871 3322747931814341 1814 = some (3609, 3572,
  3373768579484950, 3370538573676951) := by
  decide +kernel

theorem w6 : walk 9533510237885 11814 3609 3572 3373768579484950 3370538573676951 2000 = some (4197,
  4199, 3419671197153883, 3419639846948872) := by
  decide +kernel

theorem c6 : Small.chkStep 9533510237885 1000000000000 1 (11814 + 2000 + 1) = true := by
  decide +kernel

theorem w7 : walk 9668714136276 13814 4197 4199 3419671197153883 3419639846948872 2000 = some (4793,
  4825, 3460033918726809, 3461878648791534) := by
  decide +kernel

theorem c7 : Small.chkStep 9668714136276 1000000000000 1 (13814 + 2000 + 1) = true := by
  decide +kernel

theorem w8 : walk 9787796078625 15814 4793 4825 3460033918726809 3461878648791534 2000 = some (5415,
  5418, 3497049451772152, 3497198753237161) := by
  decide +kernel

theorem c8 : Small.chkStep 9787796078625 1000000000000 1 (15814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
