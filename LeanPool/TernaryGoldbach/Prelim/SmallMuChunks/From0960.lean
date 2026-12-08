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

theorem w960 : walk 14468780610797 1919814 583481 583635 4919581848505584 4919647416851931 2000 =
  some (584077, 584258, 4919892136758325, 4919971755270142) := by
  decide +kernel

theorem c960 : Small.chkStep 14468780610797 1000000000000 1 (1919814 + 2000 + 1) = true := by
  decide +kernel

theorem w961 : walk 14469820752558 1921814 584077 584258 4919892136758325 4919971755270142 2000 =
  some (584701, 584857, 4920216664106214, 4920283275283910) := by
  decide +kernel

theorem c961 : Small.chkStep 14469820752558 1000000000000 1 (1921814 + 2000 + 1) = true := by
  decide +kernel

theorem w962 : walk 14470859813549 1923814 584701 584857 4920216664106214 4920283275283910 2000 =
  some (585315, 585453, 4920535656124273, 4920592915125517) := by
  decide +kernel

theorem c962 : Small.chkStep 14470859813549 1000000000000 1 (1923814 + 2000 + 1) = true := by
  decide +kernel

theorem w963 : walk 14471897796012 1925814 585315 585453 4920535656124273 4920592915125517 2000 =
  some (585897, 586089, 4920837708936256, 4920922993375942) := by
  decide +kernel

theorem c963 : Small.chkStep 14471897796012 1000000000000 1 (1925814 + 2000 + 1) = true := by
  decide +kernel

theorem w964 : walk 14472934702184 1927814 585897 586089 4920837708936256 4920922993375942 2000 =
  some (586495, 586705, 4921147738020454, 4921242366452741) := by
  decide +kernel

theorem c964 : Small.chkStep 14472934702184 1000000000000 1 (1927814 + 2000 + 1) = true := by
  decide +kernel

theorem w965 : walk 14473970534296 1929814 586495 586705 4921147738020454 4921242366452741 2000 =
  some (587072, 587343, 4921446577934285, 4921572796046313) := by
  decide +kernel

theorem c965 : Small.chkStep 14473970534296 1000000000000 1 (1929814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
