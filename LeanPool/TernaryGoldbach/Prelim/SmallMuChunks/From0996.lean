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

theorem w996 : walk 14505560447685 1991814 605316 605578 4930747073939945 4930868275336888 2000 =
  some (605943, 606165, 4931061704670094, 4931162832811443) := by
  decide +kernel

theorem c996 : Small.chkStep 14505560447685 1000000000000 1 (1991814 + 2000 + 1) = true := by
  decide +kernel

theorem w997 : walk 14506563047007 1993814 605943 606165 4931061704670094 4931162832811443 2000 =
  some (606561, 606767, 4931371506146878, 4931464616886647) := by
  decide +kernel

theorem c997 : Small.chkStep 14506563047007 1000000000000 1 (1993814 + 2000 + 1) = true := by
  decide +kernel

theorem w998 : walk 14507564642131 1995814 606561 606767 4931371506146878 4931464616886647 2000 =
  some (607150, 607397, 4931666474702759, 4931780120529343) := by
  decide +kernel

theorem c998 : Small.chkStep 14507564642131 1000000000000 1 (1995814 + 2000 + 1) = true := by
  decide +kernel

theorem w999 : walk 14508565235066 1997814 607150 607397 4931666474702759 4931780120529343 2000 =
  some (607754, 608011, 4931968652790164, 4932087303544472) := by
  decide +kernel

theorem c999 : Small.chkStep 14508565235066 1000000000000 1 (1997814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
