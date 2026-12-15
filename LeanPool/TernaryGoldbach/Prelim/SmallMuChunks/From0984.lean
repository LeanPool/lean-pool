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

theorem w984 : walk 14493450188495 1967814 598009 598291 4927056142680176 4927187714235123 2000 =
  some (598634, 598888, 4927373593245303, 4927490942450905) := by
  decide +kernel

theorem c984 : Small.chkStep 14493450188495 1000000000000 1 (1967814 + 2000 + 1) = true := by
  decide +kernel

theorem w985 : walk 14494464997176 1969814 598634 598888 4927373593245303 4927490942450905 2000 =
  some (599261, 599475, 4927691736216098, 4927788788353848) := by
  decide +kernel

theorem c985 : Small.chkStep 14494464997176 1000000000000 1 (1969814 + 2000 + 1) = true := by
  decide +kernel

theorem w986 : walk 14495478777065 1971814 599261 599475 4927691736216098 4927788788353848 2000 =
  some (599876, 600073, 4928003472987543, 4928091909536708) := by
  decide +kernel

theorem c986 : Small.chkStep 14495478777065 1000000000000 1 (1971814 + 2000 + 1) = true := by
  decide +kernel

theorem w987 : walk 14496491530245 1973814 599876 600073 4928003472987543 4928091909536708 2000 =
  some (600490, 600673, 4928314391200194, 4928395731645156) := by
  decide +kernel

theorem c987 : Small.chkStep 14496491530245 1000000000000 1 (1973814 + 2000 + 1) = true := by
  decide +kernel

theorem w988 : walk 14497503258794 1975814 600490 600673 4928314391200194 4928395731645156 2000 =
  some (601103, 601276, 4928624488224205, 4928700766145284) := by
  decide +kernel

theorem c988 : Small.chkStep 14497503258794 1000000000000 1 (1975814 + 2000 + 1) = true := by
  decide +kernel

theorem w989 : walk 14498513964782 1977814 601103 601276 4928624488224205 4928700766145284 2000 =
  some (601704, 601894, 4928928205169877, 4929013074797425) := by
  decide +kernel

theorem c989 : Small.chkStep 14498513964782 1000000000000 1 (1977814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
