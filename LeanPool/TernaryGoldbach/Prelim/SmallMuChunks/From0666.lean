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

theorem w666 : walk 14103553816001 1331814 404822 404820 4808457136244526 4808453256773133 2000 =
  some (405410, 405443, 4808898308452183, 4808920688320532) := by
  decide +kernel

theorem c666 : Small.chkStep 14103553816001 1000000000000 1 (1331814 + 2000 + 1) = true := by
  decide +kernel

theorem w667 : walk 14105052151256 1333814 405410 405443 4808898308452183 4808920688320532 2000 =
  some (406035, 406039, 4809366534687923, 4809367196435410) := by
  decide +kernel

theorem c667 : Small.chkStep 14105052151256 1000000000000 1 (1333814 + 2000 + 1) = true := by
  decide +kernel

theorem w668 : walk 14106548244862 1335814 406035 406039 4809366534687923 4809367196435410 2000 =
  some (406622, 406665, 4809805633154040, 4809835477858521) := by
  decide +kernel

theorem c668 : Small.chkStep 14106548244862 1000000000000 1 (1335814 + 2000 + 1) = true := by
  decide +kernel

theorem w669 : walk 14108042103514 1337814 406622 406665 4809805633154040 4809835477858521 2000 =
  some (407232, 407271, 4810261267142232, 4810288110153832) := by
  decide +kernel

theorem c669 : Small.chkStep 14108042103514 1000000000000 1 (1337814 + 2000 + 1) = true := by
  decide +kernel

theorem w670 : walk 14109533733881 1339814 407232 407271 4810261267142232 4810288110153832 2000 =
  some (407820, 407903, 4810699796876941, 4810759474680054) := by
  decide +kernel

theorem c670 : Small.chkStep 14109533733881 1000000000000 1 (1339814 + 2000 + 1) = true := by
  decide +kernel

theorem w671 : walk 14111023142601 1341814 407820 407903 4810699796876941 4810759474680054 2000 =
  some (408400, 408537, 4811131724129437, 4811231617138666) := by
  decide +kernel

theorem c671 : Small.chkStep 14111023142601 1000000000000 1 (1341814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
