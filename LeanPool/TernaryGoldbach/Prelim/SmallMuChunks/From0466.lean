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

theorem w466 : walk 13747033625580 931814 283126 283358 4699767031220869 4700026602864122 2000 =
  some (283718, 283979, 4700401651791084, 4700692345274040) := by
  decide +kernel

theorem c466 : Small.chkStep 13747033625580 1000000000000 1 (931814 + 2000 + 1) = true := by
  decide +kernel

theorem w467 : walk 13749173087146 933814 283718 283979 4700401651791084 4700692345274040 2000 =
  some (284312, 284602, 4701037059830241, 4701358800461598) := by
  decide +kernel

theorem c467 : Small.chkStep 13749173087146 1000000000000 1 (933814 + 2000 + 1) = true := by
  decide +kernel

theorem w468 : walk 13751307981186 935814 284312 284602 4701037059830241 4701358800461598 2000 =
  some (284950, 285178, 4701718096054317, 4701973643104557) := by
  decide +kernel

theorem c468 : Small.chkStep 13751307981186 1000000000000 1 (935814 + 2000 + 1) = true := by
  decide +kernel

theorem w469 : walk 13753438327162 937814 284950 285178 4701718096054317 4701973643104557 2000 =
  some (285567, 285783, 4702375302760614, 4702618078292960) := by
  decide +kernel

theorem c469 : Small.chkStep 13753438327162 1000000000000 1 (937814 + 2000 + 1) = true := by
  decide +kernel

theorem w470 : walk 13755564144410 939814 285567 285783 4702375302760614 4702618078292960 2000 =
  some (286177, 286390, 4703023676428369, 4703263263009253) := by
  decide +kernel

theorem c470 : Small.chkStep 13755564144410 1000000000000 1 (939814 + 2000 + 1) = true := by
  decide +kernel

theorem w471 : walk 13757685452144 941814 286177 286390 4703023676428369 4703263263009253 2000 =
  some (286767, 287010, 4703649481179705, 4703920852858648) := by
  decide +kernel

theorem c471 : Small.chkStep 13757685452144 1000000000000 1 (941814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
