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

theorem w360 : walk 13489524153116 719814 218880 218728 4621546869824348 4621325277207602 2000 =
  some (219444, 219377, 4622329322635383, 4622225647430106) := by
  decide +kernel

theorem c360 : Small.chkStep 13489524153116 1000000000000 1 (719814 + 2000 + 1) = true := by
  decide +kernel

theorem w361 : walk 13492291114615 721814 219444 219377 4622329322635383 4622225647430106 2000 =
  some (220059, 219976, 4623180179263241, 4623054336508294) := by
  decide +kernel

theorem c361 : Small.chkStep 13492291114615 1000000000000 1 (721814 + 2000 + 1) = true := by
  decide +kernel

theorem w362 : walk 13495050441159 723814 220059 219976 4623180179263241 4623054336508294 2000 =
  some (220640, 220607, 4623981768092279, 4623924902243113) := by
  decide +kernel

theorem c362 : Small.chkStep 13495050441159 1000000000000 1 (723814 + 2000 + 1) = true := by
  decide +kernel

theorem w363 : walk 13497802174767 725814 220640 220607 4623981768092279 4623924902243113 2000 =
  some (221253, 221211, 4624825182017043, 4624755925051638) := by
  decide +kernel

theorem c363 : Small.chkStep 13497802174767 1000000000000 1 (725814 + 2000 + 1) = true := by
  decide +kernel

theorem w364 : walk 13500546357111 727814 221253 221211 4624825182017043 4624755925051638 2000 =
  some (221849, 221832, 4625642984925460, 4625607953384925) := by
  decide +kernel

theorem c364 : Small.chkStep 13500546357111 1000000000000 1 (727814 + 2000 + 1) = true := by
  decide +kernel

theorem w365 : walk 13503283029522 729814 221849 221832 4625642984925460 4625607953384925 2000 =
  some (222464, 222431, 4626484552337696, 4626427549053703) := by
  decide +kernel

theorem c365 : Small.chkStep 13503283029522 1000000000000 1 (729814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
