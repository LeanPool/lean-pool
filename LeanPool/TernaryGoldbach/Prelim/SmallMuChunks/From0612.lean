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

theorem w612 : walk 14019116487685 1223814 371966 372020 4782731400151194 4782767014882387 2000 =
  some (372559, 372644, 4783215569714913, 4783276464833256) := by
  decide +kernel

theorem c612 : Small.chkStep 14019116487685 1000000000000 1 (1223814 + 2000 + 1) = true := by
  decide +kernel

theorem w613 : walk 14020746725694 1225814 372559 372644 4783215569714913 4783276464833256 2000 =
  some (373176, 373240, 4783718489369714, 4783762285838455) := by
  decide +kernel

theorem c613 : Small.chkStep 14020746725694 1000000000000 1 (1225814 + 2000 + 1) = true := by
  decide +kernel

theorem w614 : walk 14022374310352 1227814 373176 373240 4783718489369714 4783762285838455 2000 =
  some (373780, 373850, 4784210029955140, 4784258692929955) := by
  decide +kernel

theorem c614 : Small.chkStep 14022374310352 1000000000000 1 (1227814 + 2000 + 1) = true := by
  decide +kernel

theorem w615 : walk 14023999250282 1229814 373780 373850 4784210029955140 4784258692929955 2000 =
  some (374384, 374466, 4784700763586383, 4784759171239245) := by
  decide +kernel

theorem c615 : Small.chkStep 14023999250282 1000000000000 1 (1229814 + 2000 + 1) = true := by
  decide +kernel

theorem w616 : walk 14025621554065 1231814 374384 374466 4784700763586383 4784759171239245 2000 =
  some (375018, 375047, 4785215020899071, 4785230461229971) := by
  decide +kernel

theorem c616 : Small.chkStep 14025621554065 1000000000000 1 (1231814 + 2000 + 1) = true := by
  decide +kernel

theorem w617 : walk 14027241230241 1233814 375018 375047 4785215020899071 4785230461229971 2000 =
  some (375671, 375611, 4785743852055406, 4785687202163697) := by
  decide +kernel

theorem c617 : Small.chkStep 14027241230241 1000000000000 1 (1233814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
