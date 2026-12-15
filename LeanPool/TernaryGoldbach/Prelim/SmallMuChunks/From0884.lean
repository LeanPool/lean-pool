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

theorem w884 : walk 14386385580133 1767814 537570 537130 4894665004433431 4894413414884679 2000 =
  some (538181, 537736, 4895010432621146, 4894756017819989) := by
  decide +kernel

theorem c884 : Small.chkStep 14386385580133 1000000000000 1 (1767814 + 2000 + 1) = true := by
  decide +kernel

theorem w885 : walk 14387515003711 1769814 538181 537736 4895010432621146 4894756017819989 2000 =
  some (538794, 538336, 4895356600213174, 4895094846514360) := by
  decide +kernel

theorem c885 : Small.chkStep 14387515003711 1000000000000 1 (1769814 + 2000 + 1) = true := by
  decide +kernel

theorem w886 : walk 14388643153130 1771814 538794 538336 4895356600213174 4895094846514360 2000 =
  some (539405, 538946, 4895701253729833, 4895438928705357) := by
  decide +kernel

theorem c886 : Small.chkStep 14388643153130 1000000000000 1 (1771814 + 2000 + 1) = true := by
  decide +kernel

theorem w887 : walk 14389770031262 1773814 539405 538946 4895701253729833 4895438928705357 2000 =
  some (540010, 539554, 4896042131381584, 4895781502023038) := by
  decide +kernel

theorem c887 : Small.chkStep 14389770031262 1000000000000 1 (1773814 + 2000 + 1) = true := by
  decide +kernel

theorem w888 : walk 14390895640968 1775814 540010 539554 4896042131381584 4895781502023038 2000 =
  some (540630, 540157, 4896391066807051, 4896120876556885) := by
  decide +kernel

theorem c888 : Small.chkStep 14390895640968 1000000000000 1 (1775814 + 2000 + 1) = true := by
  decide +kernel

theorem w889 : walk 14392019985102 1777814 540630 540157 4896391066807051 4896120876556885 2000 =
  some (541238, 540762, 4896732863544952, 4896460993158989) := by
  decide +kernel

theorem c889 : Small.chkStep 14392019985102 1000000000000 1 (1777814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
