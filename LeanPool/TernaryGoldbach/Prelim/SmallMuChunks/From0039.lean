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

theorem w39 : walk 11287466736343 77814 23644 23656 3945115338323880 3945223503323372 2000 = some
  (24261, 24254, 3952945868420302, 3952810057133430) := by
  decide +kernel

theorem c39 : Small.chkStep 11287466736343 1000000000000 1 (77814 + 2000 + 1) = true := by
  decide +kernel

theorem w40 : walk 11312215880507 79814 24261 24254 3952945868420302 3952810057133430 2000 = some
  (24851, 24879, 3960247829659135, 3960543015852689) := by
  decide +kernel

theorem c40 : Small.chkStep 11312215880507 1000000000000 1 (79814 + 2000 + 1) = true := by
  decide +kernel

theorem w41 : walk 11336367268709 81814 24851 24879 3960247829659135 3960543015852689 2000 = some
  (25468, 25481, 3967695691363589, 3967815592018306) := by
  decide +kernel

theorem c41 : Small.chkStep 11336367268709 1000000000000 1 (81814 + 2000 + 1) = true := by
  decide +kernel

theorem w42 : walk 11359949096015 83814 25468 25481 3967695691363589 3967815592018306 2000 = some
  (26106, 26057, 3975217924369546, 3974607986694313) := by
  decide +kernel

theorem c42 : Small.chkStep 11359949096015 1000000000000 1 (83814 + 2000 + 1) = true := by
  decide +kernel

theorem w43 : walk 11382987608500 85814 26106 26057 3975217924369546 3974607986694313 2000 = some
  (26700, 26681, 3982061129034400, 3981795096825313) := by
  decide +kernel

theorem c43 : Small.chkStep 11382987608500 1000000000000 1 (85814 + 2000 + 1) = true := by
  decide +kernel

theorem w44 : walk 11405507278847 87814 26700 26681 3982061129034400 3981795096825313 2000 = some
  (27304, 27299, 3988864261463227, 3988751632992760) := by
  decide +kernel

theorem c44 : Small.chkStep 11405507278847 1000000000000 1 (87814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
