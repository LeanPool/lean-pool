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

theorem w15 : walk 10367693156252 29814 9079 9052 3654155992021040 3653233391493254 2000 = some
  (9698, 9643, 3674241787455005, 3672428009297230) := by
  decide +kernel

theorem c15 : Small.chkStep 10367693156252 1000000000000 1 (29814 + 2000 + 1) = true := by
  decide +kernel

theorem w16 : walk 10428659770595 31814 9698 9643 3674241787455005 3672428009297230 2000 = some
  (10267, 10290, 3691591365198242, 3692141741938852) := by
  decide +kernel

theorem c16 : Small.chkStep 10428659770595 1000000000000 1 (31814 + 2000 + 1) = true := by
  decide +kernel

theorem w17 : walk 10486122079634 33814 10267 10290 3691591365198242 3692141741938852 2000 = some
  (10877, 10894, 3709114576598937, 3709498328716767) := by
  decide +kernel

theorem c17 : Small.chkStep 10486122079634 1000000000000 1 (33814 + 2000 + 1) = true := by
  decide +kernel

theorem w18 : walk 10540461128877 35814 10877 10894 3709114576598937 3709498328716767 2000 = some
  (11474, 11510, 3725345393884358, 3726227492322521) := by
  decide +kernel

theorem c18 : Small.chkStep 10540461128877 1000000000000 1 (35814 + 2000 + 1) = true := by
  decide +kernel

theorem w19 : walk 10591999005279 37814 11474 11510 3725345393884358 3726227492322521 2000 = some
  (12097, 12099, 3741399883486042, 3741407259211915) := by
  decide +kernel

theorem c19 : Small.chkStep 10591999005279 1000000000000 1 (37814 + 2000 + 1) = true := by
  decide +kernel

theorem w20 : walk 10641010406407 39814 12097 12099 3741399883486042 3741407259211915 2000 = some
  (12697, 12720, 3756105824149511, 3756623266704558) := by
  decide +kernel

theorem c20 : Small.chkStep 10641010406407 1000000000000 1 (39814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
