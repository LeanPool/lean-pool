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

theorem w930 : walk 14437062377171 1859814 565413 565237 4910019889984988 4909911700425438 2000 =
  some (566021, 565846, 4910346629001626, 4910238975430843) := by
  decide +kernel

theorem c930 : Small.chkStep 14437062377171 1000000000000 1 (1859814 + 2000 + 1) = true := by
  decide +kernel

theorem w931 : walk 14438136021195 1861814 566021 565846 4910346629001626 4910238975430843 2000 =
  some (566631, 566448, 4910674091624247, 4910562140417294) := by
  decide +kernel

theorem c931 : Small.chkStep 14438136021195 1000000000000 1 (1861814 + 2000 + 1) = true := by
  decide +kernel

theorem w932 : walk 14439208513743 1863814 566631 566448 4910674091624247 4910562140417294 2000 =
  some (567235, 567062, 4910997983972004, 4910891395847276) := by
  decide +kernel

theorem c932 : Small.chkStep 14439208513743 1000000000000 1 (1863814 + 2000 + 1) = true := by
  decide +kernel

theorem w933 : walk 14440279857284 1865814 567235 567062 4910997983972004 4910891395847276 2000 =
  some (567815, 567694, 4911308671889144, 4911229941313124) := by
  decide +kernel

theorem c933 : Small.chkStep 14440279857284 1000000000000 1 (1865814 + 2000 + 1) = true := by
  decide +kernel

theorem w934 : walk 14441350054275 1867814 567815 567694 4911308671889144 4911229941313124 2000 =
  some (568424, 568298, 4911634546497457, 4911553140525659) := by
  decide +kernel

theorem c934 : Small.chkStep 14441350054275 1000000000000 1 (1867814 + 2000 + 1) = true := by
  decide +kernel

theorem w935 : walk 14442419107170 1869814 568424 568298 4911634546497457 4911553140525659 2000 =
  some (569036, 568904, 4911961678144683, 4911877060969385) := by
  decide +kernel

theorem c935 : Small.chkStep 14442419107170 1000000000000 1 (1869814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
