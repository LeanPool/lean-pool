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

theorem w21 : walk 10687731504088 41814 12697 12720 3756105824149511 3756623266704558 2000 = some
  (13305, 13334, 3770295851289685, 3770981188587238) := by
  decide +kernel

theorem c21 : Small.chkStep 10687731504088 1000000000000 1 (41814 + 2000 + 1) = true := by
  decide +kernel

theorem w22 : walk 10732366828010 43814 13305 13334 3770295851289685 3770981188587238 2000 = some
  (13938, 13921, 3784424066349866, 3784079984011851) := by
  decide +kernel

theorem c22 : Small.chkStep 10732366828010 1000000000000 1 (43814 + 2000 + 1) = true := by
  decide +kernel

theorem w23 : walk 10775094677417 45814 13938 13921 3784424066349866 3784079984011851 2000 = some
  (14571, 14508, 3797948581809897, 3796619067235832) := by
  decide +kernel

theorem c23 : Small.chkStep 10775094677417 1000000000000 1 (45814 + 2000 + 1) = true := by
  decide +kernel

theorem w24 : walk 10816071423150 47814 14571 14508 3797948581809897 3796619067235832 2000 = some
  (15162, 15127, 3810064902331565, 3809292307550243) := by
  decide +kernel

theorem c24 : Small.chkStep 10816071423150 1000000000000 1 (47814 + 2000 + 1) = true := by
  decide +kernel

theorem w25 : walk 10855434962350 49814 15162 15127 3810064902331565 3809292307550243 2000 = some
  (15759, 15748, 3821813725412674, 3821516020475618) := by
  decide +kernel

theorem c25 : Small.chkStep 10855434962350 1000000000000 1 (49814 + 2000 + 1) = true := by
  decide +kernel

theorem w26 : walk 10893307518521 51814 15759 15748 3821813725412674 3821516020475618 2000 = some
  (16370, 16350, 3833382465930534, 3832916558594599) := by
  decide +kernel

theorem c26 : Small.chkStep 10893307518521 1000000000000 1 (51814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
