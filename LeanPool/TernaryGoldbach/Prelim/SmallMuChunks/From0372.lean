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

theorem w372 : walk 13522232859917 743814 226100 226083 4631412959699877 4631377178263520 2000 =
  some (226760, 226639, 4632299090927463, 4632123667814083) := by
  decide +kernel

theorem c372 : Small.chkStep 13522232859917 1000000000000 1 (743814 + 2000 + 1) = true := by
  decide +kernel

theorem w373 : walk 13524910900925 745814 226760 226639 4632299090927463 4632123667814083 2000 =
  some (227378, 227238, 4633126593098045, 4632925748496581) := by
  decide +kernel

theorem c373 : Small.chkStep 13524910900925 1000000000000 1 (745814 + 2000 + 1) = true := by
  decide +kernel

theorem w374 : walk 13527581789180 747814 227378 227238 4633126593098045 4632925748496581 2000 =
  some (227984, 227846, 4633935853953550, 4633737715043887) := by
  decide +kernel

theorem c374 : Small.chkStep 13527581789180 1000000000000 1 (747814 + 2000 + 1) = true := by
  decide +kernel

theorem w375 : walk 13530245562790 749814 227984 227846 4633935853953550 4633737715043887 2000 =
  some (228581, 228465, 4634731015141088, 4634562130249164) := by
  decide +kernel

theorem c375 : Small.chkStep 13530245562790 1000000000000 1 (749814 + 2000 + 1) = true := by
  decide +kernel

theorem w376 : walk 13532902259556 751814 228581 228465 4634731015141088 4634562130249164 2000 =
  some (229183, 229083, 4635530667243026, 4635383060846291) := by
  decide +kernel

theorem c376 : Small.chkStep 13532902259556 1000000000000 1 (751814 + 2000 + 1) = true := by
  decide +kernel

theorem w377 : walk 13535551916983 753814 229183 229083 4635530667243026 4635383060846291 2000 =
  some (229769, 229706, 4636307023140899, 4636208423276740) := by
  decide +kernel

theorem c377 : Small.chkStep 13535551916983 1000000000000 1 (753814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
