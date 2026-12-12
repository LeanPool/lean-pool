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

theorem w99 : walk 12205147218156 197814 60125 60126 4228804420970557 4228779031124223 2000 = some
  (60734, 60736, 4231867421948263, 4231847334741771) := by
  decide +kernel

theorem c99 : Small.chkStep 12205147218156 1000000000000 1 (197814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
