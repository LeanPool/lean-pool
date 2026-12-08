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

theorem w742 : walk 14211474002040 1483814 450964 451090 4841264495259819 4841351738935532 2000 =
  some (451563, 451705, 4841667916351623, 4841765928035054) := by
  decide +kernel

theorem c742 : Small.chkStep 14211474002040 1000000000000 1 (1483814 + 2000 + 1) = true := by
  decide +kernel

theorem w743 : walk 14212819159508 1485814 451563 451705 4841667916351623 4841765928035054 2000 =
  some (452169, 452312, 4842075508478076, 4842174174528738) := by
  decide +kernel

theorem c743 : Small.chkStep 14212819159508 1000000000000 1 (1485814 + 2000 + 1) = true := by
  decide +kernel

theorem w744 : walk 14214162509959 1487814 452169 452312 4842075508478076 4842174174528738 2000 =
  some (452724, 452972, 4842448292074741, 4842617476874300) := by
  decide +kernel

theorem c744 : Small.chkStep 14214162509959 1000000000000 1 (1487814 + 2000 + 1) = true := by
  decide +kernel

theorem w745 : walk 14215504058239 1489814 452724 452972 4842448292074741 4842617476874300 2000 =
  some (453315, 453603, 4842844720907058, 4843040733405466) := by
  decide +kernel

theorem c745 : Small.chkStep 14215504058239 1000000000000 1 (1489814 + 2000 + 1) = true := by
  decide +kernel

theorem w746 : walk 14216843809179 1491814 453315 453603 4842844720907058 4843040733405466 2000 =
  some (453923, 454213, 4843252014014610, 4843449347508978) := by
  decide +kernel

theorem c746 : Small.chkStep 14216843809179 1000000000000 1 (1491814 + 2000 + 1) = true := by
  decide +kernel

theorem w747 : walk 14218181767588 1493814 453923 454213 4843252014014610 4843449347508978 2000 =
  some (454505, 454847, 4843641352751327, 4843873486281607) := by
  decide +kernel

theorem c747 : Small.chkStep 14218181767588 1000000000000 1 (1493814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
