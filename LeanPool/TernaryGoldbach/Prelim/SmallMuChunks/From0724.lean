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

theorem w724 : walk 14186946520870 1447814 440062 440107 4833826436885312 4833858784505329 2000 =
  some (440701, 440687, 4834267483458841, 4834259113612279) := by
  decide +kernel

theorem c724 : Small.chkStep 14186946520870 1000000000000 1 (1447814 + 2000 + 1) = true := by
  decide +kernel

theorem w725 : walk 14188325056601 1449814 440701 440687 4834267483458841 4834259113612279 2000 =
  some (441287, 441315, 4834671390536769, 4834691975686983) := by
  decide +kernel

theorem c725 : Small.chkStep 14188325056601 1000000000000 1 (1449814 + 2000 + 1) = true := by
  decide +kernel

theorem w726 : walk 14189701694587 1451814 441287 441315 4834671390536769 4834691975686983 2000 =
  some (441896, 441922, 4835090579609702, 4835109783753810) := by
  decide +kernel

theorem c726 : Small.chkStep 14189701694587 1000000000000 1 (1451814 + 2000 + 1) = true := by
  decide +kernel

theorem w727 : walk 14191076440046 1453814 441896 441922 4835090579609702 4835109783753810 2000 =
  some (442470, 442555, 4835485133789386, 4835544889776618) := by
  decide +kernel

theorem c727 : Small.chkStep 14191076440046 1000000000000 1 (1453814 + 2000 + 1) = true := by
  decide +kernel

theorem w728 : walk 14192449298174 1455814 442470 442555 4835485133789386 4835544889776618 2000 =
  some (443077, 443171, 4835901782414835, 4835967743437376) := by
  decide +kernel

theorem c728 : Small.chkStep 14192449298174 1000000000000 1 (1455814 + 2000 + 1) = true := by
  decide +kernel

theorem w729 : walk 14193820274147 1457814 443077 443171 4835901782414835 4835967743437376 2000 =
  some (443703, 443762, 4836330893123584, 4836372870707094) := by
  decide +kernel

theorem c729 : Small.chkStep 14193820274147 1000000000000 1 (1457814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
