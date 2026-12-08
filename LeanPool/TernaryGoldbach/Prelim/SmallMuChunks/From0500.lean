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

theorem w500 : walk 13817323913691 999814 304014 303803 4721403368947304 4721203765663205 2000 =
  some (304627, 304403, 4722015864226246, 4721803278336313) := by
  decide +kernel

theorem c500 : Small.chkStep 13817323913691 1000000000000 1 (999814 + 2000 + 1) = true := by
  decide +kernel

theorem w501 : walk 13819318300158 1001814 304627 304403 4722015864226246 4721803278336313 2000 =
  some (305217, 305029, 4722604217603215, 4722427516663342) := by
  decide +kernel

theorem c501 : Small.chkStep 13819318300158 1000000000000 1 (1001814 + 2000 + 1) = true := by
  decide +kernel

theorem w502 : walk 13821308716964 1003814 305217 305029 4722604217603215 4722427516663342 2000 =
  some (305817, 305645, 4723201340927082, 4723040569022507) := by
  decide +kernel

theorem c502 : Small.chkStep 13821308716964 1000000000000 1 (1003814 + 2000 + 1) = true := by
  decide +kernel

theorem w503 : walk 13823295179879 1005814 305817 305645 4723201340927082 4723040569022507 2000 =
  some (306411, 306268, 4723791312451857, 4723659360838360) := by
  decide +kernel

theorem c503 : Small.chkStep 13823295179879 1000000000000 1 (1005814 + 2000 + 1) = true := by
  decide +kernel

theorem w504 : walk 13825277704582 1007814 306411 306268 4723791312451857 4723659360838360 2000 =
  some (307013, 306881, 4724388048252713, 4724267010761551) := by
  decide +kernel

theorem c504 : Small.chkStep 13825277704582 1000000000000 1 (1007814 + 2000 + 1) = true := by
  decide +kernel

theorem w505 : walk 13827256306656 1009814 307013 306881 4724388048252713 4724267010761551 2000 =
  some (307650, 307460, 4725018249324029, 4724839799540618) := by
  decide +kernel

theorem c505 : Small.chkStep 13827256306656 1000000000000 1 (1009814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
