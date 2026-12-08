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

theorem w69 : walk 11848075399940 137814 41854 41931 4118704844344776 4119216224648124 2000 = some
  (42452, 42546, 4123012388327577, 4123647079908267) := by
  decide +kernel

theorem c69 : Small.chkStep 11848075399940 1000000000000 1 (137814 + 2000 + 1) = true := by
  decide +kernel

theorem w70 : walk 11862278671082 139814 42452 42546 4123012388327577 4123647079908267 2000 = some
  (43045, 43174, 4127224531326705, 4128105994763243) := by
  decide +kernel

theorem c70 : Small.chkStep 11862278671082 1000000000000 1 (139814 + 2000 + 1) = true := by
  decide +kernel

theorem w71 : walk 11876283031208 141814 43045 43174 4127224531326705 4128105994763243 2000 = some
  (43694, 43742, 4131769143451920, 4132083108241175) := by
  decide +kernel

theorem c71 : Small.chkStep 11876283031208 1000000000000 1 (141814 + 2000 + 1) = true := by
  decide +kernel

theorem w72 : walk 11890093974795 143814 43694 43742 4131769143451920 4132083108241175 2000 = some
  (44299, 44351, 4135946956742676, 4136288464082243) := by
  decide +kernel

theorem c72 : Small.chkStep 11890093974795 1000000000000 1 (143814 + 2000 + 1) = true := by
  decide +kernel

theorem w73 : walk 11903716771758 145814 44299 44351 4135946956742676 4136288464082243 2000 = some
  (44900, 44967, 4140041035294558, 4140483698499361) := by
  decide +kernel

theorem c73 : Small.chkStep 11903716771758 1000000000000 1 (145814 + 2000 + 1) = true := by
  decide +kernel

theorem w74 : walk 11917156479526 147814 44900 44967 4140041035294558 4140483698499361 2000 = some
  (45518, 45560, 4144193933847502, 4144468694778837) := by
  decide +kernel

theorem c74 : Small.chkStep 11917156479526 1000000000000 1 (147814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
