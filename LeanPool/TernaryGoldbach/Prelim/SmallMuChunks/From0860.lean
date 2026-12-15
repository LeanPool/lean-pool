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

theorem w860 : walk 14358889525801 1719814 522834 522692 4886213886082549 4886133410516517 2000 =
  some (523455, 523288, 4886574755816134, 4886479763121584) := by
  decide +kernel

theorem c860 : Small.chkStep 14358889525801 1000000000000 1 (1719814 + 2000 + 1) = true := by
  decide +kernel

theorem w861 : walk 14360050416683 1721814 523455 523288 4886574755816134 4886479763121584 2000 =
  some (524061, 523899, 4886926503449963, 4886834416874514) := by
  decide +kernel

theorem c861 : Small.chkStep 14360050416683 1000000000000 1 (1721814 + 2000 + 1) = true := by
  decide +kernel

theorem w862 : walk 14361209961459 1723814 524061 523899 4886926503449963 4886834416874514 2000 =
  some (524702, 524477, 4887298136750574, 4887169526797019) := by
  decide +kernel

theorem c862 : Small.chkStep 14361209961459 1000000000000 1 (1723814 + 2000 + 1) = true := by
  decide +kernel

theorem w863 : walk 14362368163249 1725814 524702 524477 4887298136750574 4887169526797019 2000 =
  some (525305, 525087, 4887647331900375, 4887522781577984) := by
  decide +kernel

theorem c863 : Small.chkStep 14362368163249 1000000000000 1 (1725814 + 2000 + 1) = true := by
  decide +kernel

theorem w864 : walk 14363525025159 1727814 525305 525087 4887647331900375 4887522781577984 2000 =
  some (525925, 525683, 4888005960514643, 4887867525321197) := by
  decide +kernel

theorem c864 : Small.chkStep 14363525025159 1000000000000 1 (1727814 + 2000 + 1) = true := by
  decide +kernel

theorem w865 : walk 14364680550286 1729814 525925 525683 4888005960514643 4887867525321197 2000 =
  some (526563, 526260, 4888374566585444, 4888200901025400) := by
  decide +kernel

theorem c865 : Small.chkStep 14364680550286 1000000000000 1 (1729814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
