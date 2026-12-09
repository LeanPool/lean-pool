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

theorem w954 : walk 14462516937513 1907814 579934 579890 4917728499257725 4917690567912691 2000 =
  some (580530, 580509, 4918040733474579, 4918014853156186) := by
  decide +kernel

theorem c954 : Small.chkStep 14462516937513 1000000000000 1 (1907814 + 2000 + 1) = true := by
  decide +kernel

theorem w955 : walk 14463563611410 1909814 580530 580509 4918040733474579 4918014853156186 2000 =
  some (581114, 581140, 4918346361277289, 4918345079124395) := by
  decide +kernel

theorem c955 : Small.chkStep 14463563611410 1000000000000 1 (1909814 + 2000 + 1) = true := by
  decide +kernel

theorem w956 : walk 14464609190926 1911814 581114 581140 4918346361277289 4918345079124395 2000 =
  some (581718, 581750, 4918662123211638, 4918663982951939) := by
  decide +kernel

theorem c956 : Small.chkStep 14464609190926 1000000000000 1 (1911814 + 2000 + 1) = true := by
  decide +kernel

theorem w957 : walk 14465653678347 1913814 581718 581750 4918662123211638 4918663982951939 2000 =
  some (582285, 582399, 4918958233936398, 4919002921489394) := by
  decide +kernel

theorem c957 : Small.chkStep 14465653678347 1000000000000 1 (1913814 + 2000 + 1) = true := by
  decide +kernel

theorem w958 : walk 14466697075953 1915814 582285 582399 4918958233936398 4919002921489394 2000 =
  some (582864, 583036, 4919260296221767, 4919335243919972) := by
  decide +kernel

theorem c958 : Small.chkStep 14466697075953 1000000000000 1 (1915814 + 2000 + 1) = true := by
  decide +kernel

theorem w959 : walk 14467739386015 1917814 582864 583036 4919260296221767 4919335243919972 2000 =
  some (583481, 583635, 4919581848505584, 4919647416851931) := by
  decide +kernel

theorem c959 : Small.chkStep 14467739386015 1000000000000 1 (1917814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
