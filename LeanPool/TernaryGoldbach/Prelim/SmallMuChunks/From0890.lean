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

theorem w890 : walk 14393143066506 1779814 541238 540762 4896732863544952 4896460993158989 2000 =
  some (541819, 541399, 4897059118521400, 4896818693876325) := by
  decide +kernel

theorem c890 : Small.chkStep 14393143066506 1000000000000 1 (1779814 + 2000 + 1) = true := by
  decide +kernel

theorem w891 : walk 14394264888013 1781814 541819 541399 4897059118521400 4896818693876325 2000 =
  some (542430, 542001, 4897401833354823, 4897156363896913) := by
  decide +kernel

theorem c891 : Small.chkStep 14394264888013 1000000000000 1 (1781814 + 2000 + 1) = true := by
  decide +kernel

theorem w892 : walk 14395385452446 1783814 542430 542001 4897401833354823 4897156363896913 2000 =
  some (543066, 542583, 4897758172049885, 4897482449661763) := by
  decide +kernel

theorem c892 : Small.chkStep 14395385452446 1000000000000 1 (1783814 + 2000 + 1) = true := by
  decide +kernel

theorem w893 : walk 14396504762621 1785814 543066 542583 4897758172049885 4897482449661763 2000 =
  some (543662, 543208, 4898091732721605, 4897832228036137) := by
  decide +kernel

theorem c893 : Small.chkStep 14396504762621 1000000000000 1 (1785814 + 2000 + 1) = true := by
  decide +kernel

theorem w894 : walk 14397622821340 1787814 543662 543208 4898091732721605 4897832228036137 2000 =
  some (544304, 543782, 4898450633301064, 4898153107309818) := by
  decide +kernel

theorem c894 : Small.chkStep 14397622821340 1000000000000 1 (1787814 + 2000 + 1) = true := by
  decide +kernel

theorem w895 : walk 14398739631400 1789814 544304 543782 4898450633301064 4898153107309818 2000 =
  some (544916, 544385, 4898792373717159, 4898489829191146) := by
  decide +kernel

theorem c895 : Small.chkStep 14398739631400 1000000000000 1 (1789814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
