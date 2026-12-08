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

theorem w130 : walk 12475393427165 259814 78974 78975 4311671617868407 4311686502677817 2000 = some
  (79586, 79573, 4314018219827711, 4313979279720740) := by
  decide +kernel

theorem c130 : Small.chkStep 12475393427165 1000000000000 1 (259814 + 2000 + 1) = true := by
  decide +kernel

theorem w131 : walk 12483003379610 261814 79586 79573 4314018219827711 4313979279720740 2000 = some
  (80205, 80177, 4316373554163429, 4316277422932718) := by
  decide +kernel

theorem c131 : Small.chkStep 12483003379610 1000000000000 1 (261814 + 2000 + 1) = true := by
  decide +kernel

theorem w132 : walk 12490555857780 263814 80205 80177 4316373554163429 4316277422932718 2000 = some
  (80800, 80795, 4318620293360635, 4318611181724157) := by
  decide +kernel

theorem c132 : Small.chkStep 12490555857780 1000000000000 1 (263814 + 2000 + 1) = true := by
  decide +kernel

theorem w133 : walk 12498051723323 265814 80800 80795 4318620293360635 4318611181724157 2000 = some
  (81382, 81430, 4320801903524208, 4320990807003042) := by
  decide +kernel

theorem c133 : Small.chkStep 12498051723323 1000000000000 1 (265814 + 2000 + 1) = true := by
  decide +kernel

theorem w134 : walk 12505491818652 267814 81382 81430 4320801903524208 4320990807003042 2000 = some
  (81982, 82047, 4323034093137839, 4323285887923047) := by
  decide +kernel

theorem c134 : Small.chkStep 12505491818652 1000000000000 1 (267814 + 2000 + 1) = true := by
  decide +kernel

theorem w135 : walk 12512876967517 269814 81982 82047 4323034093137839 4323285887923047 2000 = some
  (82598, 82640, 4325308717068410, 4325475607236861) := by
  decide +kernel

theorem c135 : Small.chkStep 12512876967517 1000000000000 1 (269814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
