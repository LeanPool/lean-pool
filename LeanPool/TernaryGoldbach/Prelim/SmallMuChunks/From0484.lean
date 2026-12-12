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

theorem w484 : walk 13784860611457 967814 294217 294148 4711444332117158 4711389105568043 2000 =
  some (294816, 294764, 4712062623598802, 4712024923909528) := by
  decide +kernel

theorem c484 : Small.chkStep 13784860611457 1000000000000 1 (967814 + 2000 + 1) = true := by
  decide +kernel

theorem w485 : walk 13786920736928 969814 294816 294764 4712062623598802 4712024923909528 2000 =
  some (295386, 295410, 4712649760130658, 4712690341222966) := by
  decide +kernel

theorem c485 : Small.chkStep 13786920736928 1000000000000 1 (969814 + 2000 + 1) = true := by
  decide +kernel

theorem w486 : walk 13788976627006 971814 295386 295410 4712649760130658 4712690341222966 2000 =
  some (296010, 296004, 4713291167372458, 4713300969667018) := by
  decide +kernel

theorem c486 : Small.chkStep 13788976627006 1000000000000 1 (971814 + 2000 + 1) = true := by
  decide +kernel

theorem w487 : walk 13791028299070 973814 296010 296004 4713291167372458 4713300969667018 2000 =
  some (296643, 296582, 4713940519112055, 4713893902671309) := by
  decide +kernel

theorem c487 : Small.chkStep 13791028299070 1000000000000 1 (973814 + 2000 + 1) = true := by
  decide +kernel

theorem w488 : walk 13793075770393 975814 296643 296582 4713940519112055 4713893902671309 2000 =
  some (297260, 297188, 4714572142939015, 4714514308748984) := by
  decide +kernel

theorem c488 : Small.chkStep 13793075770393 1000000000000 1 (975814 + 2000 + 1) = true := by
  decide +kernel

theorem w489 : walk 13795119058141 977814 297260 297188 4714572142939015 4714514308748984 2000 =
  some (297879, 297779, 4715204533333485, 4715118108172502) := by
  decide +kernel

theorem c489 : Small.chkStep 13795119058141 1000000000000 1 (977814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
