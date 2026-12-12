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

theorem w112 : walk 12327471359663 223814 67989 68072 4266161204115860 4266513438974701 2000 = some
  (68598, 68684, 4268870350880417, 4269235502626897) := by
  decide +kernel

theorem c112 : Small.chkStep 12327471359663 1000000000000 1 (223814 + 2000 + 1) = true := by
  decide +kernel

theorem w113 : walk 12336289175764 225814 68598 68684 4268870350880417 4269235502626897 2000 = some
  (69218, 69277, 4271604059565678, 4271849790831397) := by
  decide +kernel

theorem c113 : Small.chkStep 12336289175764 1000000000000 1 (225814 + 2000 + 1) = true := by
  decide +kernel

theorem w114 : walk 12345029917121 227814 69218 69277 4271604059565678 4271849790831397 2000 = some
  (69794, 69914, 4274121749329288, 4274633434755144) := by
  decide +kernel

theorem c114 : Small.chkStep 12345029917121 1000000000000 1 (227814 + 2000 + 1) = true := by
  decide +kernel

theorem w115 : walk 12353694919454 229814 69794 69914 4274121749329288 4274633434755144 2000 = some
  (70409, 70515, 4276785826664118, 4277237693898129) := by
  decide +kernel

theorem c115 : Small.chkStep 12353694919454 1000000000000 1 (229814 + 2000 + 1) = true := by
  decide +kernel

theorem w116 : walk 12362285484064 231814 70409 70515 4276785826664118 4277237693898129 2000 = some
  (71033, 71108, 4279465977269079, 4279784934815726) := by
  decide +kernel

theorem c116 : Small.chkStep 12362285484064 1000000000000 1 (231814 + 2000 + 1) = true := by
  decide +kernel

theorem w117 : walk 12370802878996 233814 71033 71108 4279465977269079 4279784934815726 2000 = some
  (71659, 71704, 4282131835692813, 4282323187210400) := by
  decide +kernel

theorem c117 : Small.chkStep 12370802878996 1000000000000 1 (233814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
