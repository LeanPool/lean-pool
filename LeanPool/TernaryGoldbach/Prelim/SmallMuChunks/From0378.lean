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

theorem w378 : walk 13538194572274 755814 229769 229706 4636307023140899 4636208423276740 2000 =
  some (230393, 230303, 4637131528345503, 4636997259893208) := by
  decide +kernel

theorem c378 : Small.chkStep 13538194572274 1000000000000 1 (755814 + 2000 + 1) = true := by
  decide +kernel

theorem w379 : walk 13540830262340 757814 230393 230303 4637131528345503 4636997259893208 2000 =
  some (231004, 230904, 4637936751906004, 4637789262398991) := by
  decide +kernel

theorem c379 : Small.chkStep 13540830262340 1000000000000 1 (757814 + 2000 + 1) = true := by
  decide +kernel

theorem w380 : walk 13543459023802 759814 231004 230904 4637936751906004 4637789262398991 2000 =
  some (231594, 231527, 4638712245205134, 4638608119156522) := by
  decide +kernel

theorem c380 : Small.chkStep 13543459023802 1000000000000 1 (759814 + 2000 + 1) = true := by
  decide +kernel

theorem w381 : walk 13546080892992 761814 231594 231527 4638712245205134 4638608119156522 2000 =
  some (232208, 232129, 4639517178569560, 4639397279619499) := by
  decide +kernel

theorem c381 : Small.chkStep 13546080892992 1000000000000 1 (761814 + 2000 + 1) = true := by
  decide +kernel

theorem w382 : walk 13548695905955 763814 232208 232129 4639517178569560 4639397279619499 2000 =
  some (232809, 232749, 4640302963500452, 4640207954836822) := by
  decide +kernel

theorem c382 : Small.chkStep 13548695905955 1000000000000 1 (763814 + 2000 + 1) = true := by
  decide +kernel

theorem w383 : walk 13551304098458 765814 232809 232749 4640302963500452 4640207954836822 2000 =
  some (233426, 233346, 4641107568115757, 4640986518006482) := by
  decide +kernel

theorem c383 : Small.chkStep 13551304098458 1000000000000 1 (765814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
