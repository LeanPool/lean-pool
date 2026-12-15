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

theorem w696 : walk 14147555150694 1391814 423011 423099 4821815662843771 4821878053878838 2000 =
  some (423622, 423706, 4822254342462061, 4822313863186786) := by
  decide +kernel

theorem c696 : Small.chkStep 14147555150694 1000000000000 1 (1391814 + 2000 + 1) = true := by
  decide +kernel

theorem w697 : walk 14148989032852 1393814 423622 423706 4822254342462061 4822313863186786 2000 =
  some (424228, 424319, 4822688808281713, 4822753349585195) := by
  decide +kernel

theorem c697 : Small.chkStep 14148989032852 1000000000000 1 (1393814 + 2000 + 1) = true := by
  decide +kernel

theorem w698 : walk 14150420861936 1395814 424228 424319 4822688808281713 4822753349585195 2000 =
  some (424793, 424969, 4823093301024728, 4823218691011536) := by
  decide +kernel

theorem c698 : Small.chkStep 14150420861936 1000000000000 1 (1395814 + 2000 + 1) = true := by
  decide +kernel

theorem w699 : walk 14151850643816 1397814 424793 424969 4823093301024728 4823218691011536 2000 =
  some (425370, 425610, 4823505796847941, 4823676931027882) := by
  decide +kernel

theorem c699 : Small.chkStep 14151850643816 1000000000000 1 (1397814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
