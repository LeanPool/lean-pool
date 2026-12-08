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

theorem w524 : walk 13864124517059 1047814 318628 318369 4735678341577704 4735435381337467 2000 =
  some (319244, 318974, 4736265668960983, 4736012223741968) := by
  decide +kernel

theorem c524 : Small.chkStep 13864124517059 1000000000000 1 (1047814 + 2000 + 1) = true := by
  decide +kernel

theorem w525 : walk 13866027802231 1049814 319244 318974 4736265668960983 4736012223741968 2000 =
  some (319888, 319548, 4736878524716509, 4736558465806108) := by
  decide +kernel

theorem c525 : Small.chkStep 13866027802231 1000000000000 1 (1049814 + 2000 + 1) = true := by
  decide +kernel

theorem w526 : walk 13867927471789 1051814 319888 319548 4736878524716509 4736558465806108 2000 =
  some (320505, 320145, 4737464571725525, 4737125521243756) := by
  decide +kernel

theorem c526 : Small.chkStep 13867927471789 1000000000000 1 (1051814 + 2000 + 1) = true := by
  decide +kernel

theorem w527 : walk 13869823539444 1053814 320505 320145 4737464571725525 4737125521243756 2000 =
  some (321119, 320748, 4738046669709101, 4737697178582853) := by
  decide +kernel

theorem c527 : Small.chkStep 13869823539444 1000000000000 1 (1053814 + 2000 + 1) = true := by
  decide +kernel

theorem w528 : walk 13871716018829 1055814 321119 320748 4738046669709101 4737697178582853 2000 =
  some (321721, 321366, 4738616299113920, 4738281964428381) := by
  decide +kernel

theorem c528 : Small.chkStep 13871716018829 1000000000000 1 (1055814 + 2000 + 1) = true := by
  decide +kernel

theorem w529 : walk 13873604923500 1057814 321721 321366 4738616299113920 4738281964428381 2000 =
  some (322324, 321976, 4739185797881086, 4738858084368177) := by
  decide +kernel

theorem c529 : Small.chkStep 13873604923500 1000000000000 1 (1057814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
