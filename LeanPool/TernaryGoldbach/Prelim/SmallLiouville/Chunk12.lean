/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Checker

/-!
# Kernel replay of a segment of the Liouville certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim.Small (chkStep)

theorem w_72 : walk 11142949 68074 5853983479599 5851590124485 1000 = some (5861682598316,
  5858473943857) := by decide +kernel

theorem u_72 : chkStep 11142949 (10 ^ 6) 1 69075 = true := by decide +kernel

theorem w_73 : walk 11157322 69074 5861682598316 5858473943857 1000 = some (5868769148942,
  5865760722274) := by decide +kernel

theorem u_73 : chkStep 11157322 (10 ^ 6) 1 70075 = true := by decide +kernel

theorem w_74 : walk 11171492 70074 5868769148942 5865760722274 1000 = some (5875896313568,
  5872803218018) := by decide +kernel

theorem u_74 : chkStep 11171492 (10 ^ 6) 1 71075 = true := by decide +kernel

theorem w_75 : walk 11185464 71074 5875896313568 5872803218018 1000 = some (5882727623294,
  5879943591401) := by decide +kernel

theorem u_75 : chkStep 11185464 (10 ^ 6) 1 72075 = true := by decide +kernel

theorem w_76 : walk 11199243 72074 5882727623294 5879943591401 1000 = some (5889329542111,
  5887120834489) := by decide +kernel

theorem u_76 : chkStep 11199243 (10 ^ 6) 1 73075 = true := by decide +kernel

theorem w_77 : walk 11212834 73074 5889329542111 5887120834489 1000 = some (5896615747444,
  5893426503484) := by decide +kernel

theorem u_77 : chkStep 11212834 (10 ^ 6) 1 74075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
