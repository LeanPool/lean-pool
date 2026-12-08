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

theorem w75 : walk 11930417954308 149814 45518 45560 4144193933847502 4144468694778837 2000 = some
  (46121, 46177, 4148192529592152, 4148559676824716) := by
  decide +kernel

theorem c75 : Small.chkStep 11930417954308 1000000000000 1 (149814 + 2000 + 1) = true := by
  decide +kernel

theorem w76 : walk 11943505861637 151814 46121 46177 4148192529592152 4148559676824716 2000 = some
  (46705, 46805, 4152013841011046, 4152669522554477) := by
  decide +kernel

theorem c76 : Small.chkStep 11943505861637 1000000000000 1 (151814 + 2000 + 1) = true := by
  decide +kernel

theorem w77 : walk 11956424686214 153814 46705 46805 4152013841011046 4152669522554477 2000 = some
  (47333, 47396, 4156070273146041, 4156487067930025) := by
  decide +kernel

theorem c77 : Small.chkStep 11956424686214 1000000000000 1 (153814 + 2000 + 1) = true := by
  decide +kernel

theorem w78 : walk 11969178741142 155814 47333 47396 4156070273146041 4156487067930025 2000 = some
  (47940, 48000, 4159941253279415, 4160338676669612) := by
  decide +kernel

theorem c78 : Small.chkStep 11969178741142 1000000000000 1 (155814 + 2000 + 1) = true := by
  decide +kernel

theorem w79 : walk 11981772176565 157814 47940 48000 4159941253279415 4160338676669612 2000 = some
  (48543, 48615, 4163738184453744, 4164211141352062) := by
  decide +kernel

theorem c79 : Small.chkStep 11981772176565 1000000000000 1 (157814 + 2000 + 1) = true := by
  decide +kernel

theorem w80 : walk 11994208987779 159814 48543 48615 4163738184453744 4164211141352062 2000 = some
  (49162, 49205, 4167587437406123, 4167879694232762) := by
  decide +kernel

theorem c80 : Small.chkStep 11994208987779 1000000000000 1 (159814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
