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

theorem w254 : walk 13141803194556 507814 154316 154396 4515307476383182 4515447661331858 2000 =
  some (154931, 154994, 4516516192718813, 4516622921560707) := by
  decide +kernel

theorem c254 : Small.chkStep 13141803194556 1000000000000 1 (507814 + 2000 + 1) = true := by
  decide +kernel

theorem w255 : walk 13145718511363 509814 154931 154994 4516516192718813 4516622921560707 2000 =
  some (155575, 155567, 4517776955018642, 4517744634018886) := by
  decide +kernel

theorem c255 : Small.chkStep 13145718511363 1000000000000 1 (509814 + 2000 + 1) = true := by
  decide +kernel

theorem w256 : walk 13149618558232 511814 155575 155567 4517776955018642 4517744634018886 2000 =
  some (156169, 156193, 4518935292661478, 4518965318871291) := by
  decide +kernel

theorem c256 : Small.chkStep 13149618558232 1000000000000 1 (511814 + 2000 + 1) = true := by
  decide +kernel

theorem w257 : walk 13153503453807 513814 156169 156193 4518935292661478 4518965318871291 2000 =
  some (156782, 156797, 4520125981497612, 4520138566653943) := by
  decide +kernel

theorem c257 : Small.chkStep 13153503453807 1000000000000 1 (513814 + 2000 + 1) = true := by
  decide +kernel

theorem w258 : walk 13157373315355 515814 156782 156797 4520125981497612 4520138566653943 2000 =
  some (157350, 157441, 4521225009777623, 4521384670068686) := by
  decide +kernel

theorem c258 : Small.chkStep 13157373315355 1000000000000 1 (515814 + 2000 + 1) = true := by
  decide +kernel

theorem w259 : walk 13161228258787 517814 157350 157441 4521225009777623 4521384670068686 2000 =
  some (157929, 158075, 4522341012875444, 4522606692031418) := by
  decide +kernel

theorem c259 : Small.chkStep 13161228258787 1000000000000 1 (517814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
