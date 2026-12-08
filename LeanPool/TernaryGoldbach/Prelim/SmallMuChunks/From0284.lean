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

theorem w284 : walk 13253067026487 567814 172603 172590 4549343596939488 4549314005115075 2000 =
  some (173227, 173184, 4550440571190248, 4550358310055279) := by
  decide +kernel

theorem c284 : Small.chkStep 13253067026487 1000000000000 1 (567814 + 2000 + 1) = true := by
  decide +kernel

theorem w285 : walk 13256570792236 569814 173227 173184 4550440571190248 4550358310055279 2000 =
  some (173813, 173811, 4551467118280066, 4551456785562875) := by
  decide +kernel

theorem c285 : Small.chkStep 13256570792236 1000000000000 1 (569814 + 2000 + 1) = true := by
  decide +kernel

theorem w286 : walk 13260062324462 571814 173813 173811 4551467118280066 4551456785562875 2000 =
  some (174399, 174438, 4552490106565050, 4552551415001105) := by
  decide +kernel

theorem c286 : Small.chkStep 13260062324462 1000000000000 1 (571814 + 2000 + 1) = true := by
  decide +kernel

theorem w287 : walk 13263541708294 573814 174399 174438 4552490106565050 4552551415001105 2000 =
  some (175000, 175056, 4553535671089908, 4553626531945754) := by
  decide +kernel

theorem c287 : Small.chkStep 13263541708294 1000000000000 1 (573814 + 2000 + 1) = true := by
  decide +kernel

theorem w288 : walk 13267009027978 575814 175000 175056 4553535671089908 4553626531945754 2000 =
  some (175592, 175682, 4554562002943603, 4554711802734050) := by
  decide +kernel

theorem c288 : Small.chkStep 13267009027978 1000000000000 1 (575814 + 2000 + 1) = true := by
  decide +kernel

theorem w289 : walk 13270464366886 577814 175592 175682 4554562002943603 4554711802734050 2000 =
  some (176212, 176274, 4555633166097111, 4555734574605073) := by
  decide +kernel

theorem c289 : Small.chkStep 13270464366886 1000000000000 1 (577814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
