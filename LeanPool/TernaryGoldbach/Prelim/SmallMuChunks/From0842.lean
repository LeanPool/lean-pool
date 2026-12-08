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

theorem w842 : walk 14337759685178 1683814 511902 511743 4879790058710070 4879699349695085 2000 =
  some (512498, 512363, 4880143811721594, 4880067337388923) := by
  decide +kernel

theorem c842 : Small.chkStep 14337759685178 1000000000000 1 (1683814 + 2000 + 1) = true := by
  decide +kernel

theorem w843 : walk 14338945351795 1685814 512498 512363 4880143811721594 4880067337388923 2000 =
  some (513127, 512949, 4880516705057191, 4880414736187887) := by
  decide +kernel

theorem c843 : Small.chkStep 14338945351795 1000000000000 1 (1685814 + 2000 + 1) = true := by
  decide +kernel

theorem w844 : walk 14340129614271 1687814 513127 512949 4880516705057191 4880414736187887 2000 =
  some (513760, 513529, 4880891523296066, 4880758173604339) := by
  decide +kernel

theorem c844 : Small.chkStep 14340129614271 1000000000000 1 (1687814 + 2000 + 1) = true := by
  decide +kernel

theorem w845 : walk 14341312475929 1689814 513760 513529 4880891523296066 4880758173604339 2000 =
  some (514361, 514143, 4881246971284212, 4881121314483772) := by
  decide +kernel

theorem c845 : Small.chkStep 14341312475929 1000000000000 1 (1689814 + 2000 + 1) = true := by
  decide +kernel

theorem w846 : walk 14342493940077 1691814 514361 514143 4881246971284212 4881121314483772 2000 =
  some (514957, 514759, 4881599049380580, 4881485203277932) := by
  decide +kernel

theorem c846 : Small.chkStep 14342493940077 1000000000000 1 (1691814 + 2000 + 1) = true := by
  decide +kernel

theorem w847 : walk 14343674010015 1693814 514957 514759 4881599049380580 4881485203277932 2000 =
  some (515559, 515372, 4881954250531875, 4881846894331072) := by
  decide +kernel

theorem c847 : Small.chkStep 14343674010015 1000000000000 1 (1693814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
