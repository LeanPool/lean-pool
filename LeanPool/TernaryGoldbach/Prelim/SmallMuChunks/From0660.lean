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

theorem w660 : walk 14094516350935 1319814 401121 401222 4805665774382796 4805739297580781 2000 =
  some (401732, 401825, 4806128373970651, 4806195826537109) := by
  decide +kernel

theorem c660 : Small.chkStep 14094516350935 1000000000000 1 (1319814 + 2000 + 1) = true := by
  decide +kernel

theorem w661 : walk 14096028278439 1321814 401732 401825 4806128373970651 4806195826537109 2000 =
  some (402304, 402472, 4806560791594255, 4806684929749101) := by
  decide +kernel

theorem c661 : Small.chkStep 14096028278439 1000000000000 1 (1321814 + 2000 + 1) = true := by
  decide +kernel

theorem w662 : walk 14097537923469 1323814 402304 402472 4806560791594255 4806684929749101 2000 =
  some (402923, 403070, 4807028036582483, 4807136303375560) := by
  decide +kernel

theorem c662 : Small.chkStep 14097537923469 1000000000000 1 (1323814 + 2000 + 1) = true := by
  decide +kernel

theorem w663 : walk 14099045292905 1325814 402923 403070 4807028036582483 4807136303375560 2000 =
  some (403558, 403649, 4807506623729765, 4807572689555779) := by
  decide +kernel

theorem c663 : Small.chkStep 14099045292905 1000000000000 1 (1325814 + 2000 + 1) = true := by
  decide +kernel

theorem w664 : walk 14100550393598 1327814 403558 403649 4807506623729765 4807572689555779 2000 =
  some (404190, 404232, 4807982234151753, 4808011428560478) := by
  decide +kernel

theorem c664 : Small.chkStep 14100550393598 1000000000000 1 (1327814 + 2000 + 1) = true := by
  decide +kernel

theorem w665 : walk 14102053232367 1329814 404190 404232 4807982234151753 4808011428560478 2000 =
  some (404822, 404820, 4808457136244526, 4808453256773133) := by
  decide +kernel

theorem c665 : Small.chkStep 14102053232367 1000000000000 1 (1329814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
