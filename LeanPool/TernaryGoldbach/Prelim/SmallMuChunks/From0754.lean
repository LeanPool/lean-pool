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

theorem w754 : walk 14227497685549 1507814 458166 458478 4846079092905635 4846291215751467 2000 =
  some (458757, 459098, 4846470791881582, 4846702131614003) := by
  decide +kernel

theorem c754 : Small.chkStep 14227497685549 1000000000000 1 (1507814 + 2000 + 1) = true := by
  decide +kernel

theorem w755 : walk 14228821474558 1509814 458757 459098 4846470791881582 4846702131614003 2000 =
  some (459384, 459686, 4846885791827359, 4847091332686665) := by
  decide +kernel

theorem c755 : Small.chkStep 14228821474558 1000000000000 1 (1509814 + 2000 + 1) = true := by
  decide +kernel

theorem w756 : walk 14230143513466 1511814 459384 459686 4846885791827359 4847091332686665 2000 =
  some (459978, 460309, 4847278438586970, 4847503147114725) := by
  decide +kernel

theorem c756 : Small.chkStep 14230143513466 1000000000000 1 (1511814 + 2000 + 1) = true := by
  decide +kernel

theorem w757 : walk 14231463806895 1513814 459978 460309 4847278438586970 4847503147114725 2000 =
  some (460596, 460908, 4847686410364682, 4847898574068468) := by
  decide +kernel

theorem c757 : Small.chkStep 14231463806895 1000000000000 1 (1513814 + 2000 + 1) = true := by
  decide +kernel

theorem w758 : walk 14232782359448 1515814 460596 460908 4847686410364682 4847898574068468 2000 =
  some (461195, 461528, 4848081314516506, 4848307327948173) := by
  decide +kernel

theorem c758 : Small.chkStep 14232782359448 1000000000000 1 (1515814 + 2000 + 1) = true := by
  decide +kernel

theorem w759 : walk 14234099175708 1517814 461195 461528 4848081314516506 4848307327948173 2000 =
  some (461823, 462116, 4848494794514653, 4848694472827535) := by
  decide +kernel

theorem c759 : Small.chkStep 14234099175708 1000000000000 1 (1517814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
