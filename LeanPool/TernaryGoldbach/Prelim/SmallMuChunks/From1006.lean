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

theorem w1006 : walk 14515541491861 2011814 611363 611700 4933767946207530 4933926438918779 2000 =
  some (611975, 612305, 4934072000413260, 4934227010581651) := by
  decide +kernel

theorem c1006 : Small.chkStep 14515541491861 1000000000000 1 (2011814 + 2000 + 1) = true := by
  decide +kernel

theorem w1007 : walk 14516534138910 2013814 611975 612305 4934072000413260 4934227010581651 2000 =
  some (612558, 612939, 4934361354812697, 4934541682018785) := by
  decide +kernel

theorem c1007 : Small.chkStep 14516534138910 1000000000000 1 (2013814 + 2000 + 1) = true := by
  decide +kernel

theorem w1008 : walk 14517525801588 2015814 612558 612939 4934361354812697 4934541682018785 2000 =
  some (613181, 613528, 4934670261092508, 4934833722934314) := by
  decide +kernel

theorem c1008 : Small.chkStep 14517525801588 1000000000000 1 (2015814 + 2000 + 1) = true := by
  decide +kernel

theorem w1009 : walk 14518516481845 2017814 613181 613528 4934670261092508 4934833722934314 2000 =
  some (613805, 614118, 4934979356800440, 4935125970981081) := by
  decide +kernel

theorem c1009 : Small.chkStep 14518516481845 1000000000000 1 (2017814 + 2000 + 1) = true := by
  decide +kernel

theorem w1010 : walk 14519506181626 2019814 613805 614118 4934979356800440 4935125970981081 2000 =
  some (614390, 614747, 4935268843208660, 4935437231773029) := by
  decide +kernel

theorem c1010 : Small.chkStep 14519506181626 1000000000000 1 (2019814 + 2000 + 1) = true := by
  decide +kernel

theorem w1011 : walk 14520494902870 2021814 614390 614747 4935268843208660 4935437231773029 2000 =
  some (614994, 615362, 4935567437868565, 4935741262074311) := by
  decide +kernel

theorem c1011 : Small.chkStep 14520494902870 1000000000000 1 (2021814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
