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

theorem w554 : walk 13919703893820 1107814 336809 336659 4752553440976376 4752407199356277 2000 =
  some (337391, 337297, 4753078321688762, 4752982592903813) := by
  decide +kernel

theorem c554 : Small.chkStep 13919703893820 1000000000000 1 (1107814 + 2000 + 1) = true := by
  decide +kernel

theorem w555 : walk 13921504374142 1109814 337391 337297 4753078321688762 4752982592903813 2000 =
  some (337980, 337923, 4753608569795048, 4753546137386377) := by
  decide +kernel

theorem c555 : Small.chkStep 13921504374142 1000000000000 1 (1109814 + 2000 + 1) = true := by
  decide +kernel

theorem w556 : walk 13923301618559 1111814 337980 337923 4753608569795048 4753546137386377 2000 =
  some (338569, 338547, 4754137848966230, 4754106889028551) := by
  decide +kernel

theorem c556 : Small.chkStep 13923301618559 1000000000000 1 (1111814 + 2000 + 1) = true := by
  decide +kernel

theorem w557 : walk 13925095638684 1113814 338569 338547 4754137848966230 4754106889028551 2000 =
  some (339143, 339189, 4754652733567935, 4754682768850539) := by
  decide +kernel

theorem c557 : Small.chkStep 13925095638684 1000000000000 1 (1113814 + 2000 + 1) = true := by
  decide +kernel

theorem w558 : walk 13926886446063 1115814 339143 339189 4754652733567935 4754682768850539 2000 =
  some (339761, 339781, 4755206107520937, 4755212835934335) := by
  decide +kernel

theorem c558 : Small.chkStep 13926886446063 1000000000000 1 (1115814 + 2000 + 1) = true := by
  decide +kernel

theorem w559 : walk 13928674052183 1117814 339761 339781 4755206107520937 4755212835934335 2000 =
  some (340405, 340358, 4755781712008249, 4755728564248202) := by
  decide +kernel

theorem c559 : Small.chkStep 13928674052183 1000000000000 1 (1117814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
