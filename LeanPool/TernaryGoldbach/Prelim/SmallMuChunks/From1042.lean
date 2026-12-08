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

theorem w1042 : walk 14550670224949 2083814 633239 633577 4944451843203181 4944610497904684 2000 =
  some (633853, 634182, 4944746351676218, 4944900693256776) := by
  decide +kernel

theorem c1042 : Small.chkStep 14550670224949 1000000000000 1 (2083814 + 2000 + 1) = true := by
  decide +kernel

theorem w1043 : walk 14551628623347 2085814 633853 634182 4944746351676218 4944900693256776 2000 =
  some (634464, 634788, 4945039141385572, 4945191089257552) := by
  decide +kernel

theorem c1043 : Small.chkStep 14551628623347 1000000000000 1 (2085814 + 2000 + 1) = true := by
  decide +kernel

theorem w1044 : walk 14552586104097 2087814 634464 634788 4945039141385572 4945191089257552 2000 =
  some (635067, 635401, 4945327817833341, 4945484561060211) := by
  decide +kernel

theorem c1044 : Small.chkStep 14552586104097 1000000000000 1 (2087814 + 2000 + 1) = true := by
  decide +kernel

theorem w1045 : walk 14553542668955 2089814 635067 635401 4945327817833341 4945484561060211 2000 =
  some (635682, 636000, 4945621961921392, 4945771052540027) := by
  decide +kernel

theorem c1045 : Small.chkStep 14553542668955 1000000000000 1 (2089814 + 2000 + 1) = true := by
  decide +kernel

theorem w1046 : walk 14554498319670 2091814 635682 636000 4945621961921392 4945771052540027 2000 =
  some (636259, 636635, 4945897665795128, 4946074472806504) := by
  decide +kernel

theorem c1046 : Small.chkStep 14554498319670 1000000000000 1 (2091814 + 2000 + 1) = true := by
  decide +kernel

theorem w1047 : walk 14555453057990 2093814 636259 636635 4945897665795128 4946074472806504 2000 =
  some (636874, 637233, 4946191248316541, 4946359938916379) := by
  decide +kernel

theorem c1047 : Small.chkStep 14555453057990 1000000000000 1 (2093814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
