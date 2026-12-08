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

theorem w136 : walk 12520207975553 271814 82598 82640 4325308717068410 4325475607236861 2000 = some
  (83223, 83234, 4327599517443545, 4327653054786076) := by
  decide +kernel

theorem c136 : Small.chkStep 12520207975553 1000000000000 1 (271814 + 2000 + 1) = true := by
  decide +kernel

theorem w137 : walk 12527485630803 273814 83223 83234 4327599517443545 4327653054786076 2000 = some
  (83830, 83841, 4329808469912320, 4329861619437445) := by
  decide +kernel

theorem c137 : Small.chkStep 12527485630803 1000000000000 1 (273814 + 2000 + 1) = true := by
  decide +kernel

theorem w138 : walk 12534710704228 275814 83830 83841 4329808469912320 4329861619437445 2000 = some
  (84440, 84450, 4332012142232121, 4332061646656422) := by
  decide +kernel

theorem c138 : Small.chkStep 12534710704228 1000000000000 1 (275814 + 2000 + 1) = true := by
  decide +kernel

theorem w139 : walk 12541883950201 277814 84440 84450 4332012142232121 4332061646656422 2000 = some
  (85072, 85036, 4334278811494311, 4334163463485249) := by
  decide +kernel

theorem c139 : Small.chkStep 12541883950201 1000000000000 1 (277814 + 2000 + 1) = true := by
  decide +kernel

theorem w140 : walk 12549006106974 279814 85072 85036 4334278811494311 4334163463485249 2000 = some
  (85684, 85644, 4336458210554821, 4336328555574134) := by
  decide +kernel

theorem c140 : Small.chkStep 12549006106974 1000000000000 1 (279814 + 2000 + 1) = true := by
  decide +kernel

theorem w141 : walk 12556077897138 281814 85684 85644 4336458210554821 4336328555574134 2000 = some
  (86321, 86224, 4338710433852075, 4338379508112338) := by
  decide +kernel

theorem c141 : Small.chkStep 12556077897138 1000000000000 1 (281814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
