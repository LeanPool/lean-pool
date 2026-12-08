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

theorem w636 : walk 14057526893459 1271814 386494 386670 4794376508734891 4794508056545371 2000 =
  some (387103, 387279, 4794854985221559, 4794986514894883) := by
  decide +kernel

theorem c636 : Small.chkStep 14057526893459 1000000000000 1 (1271814 + 2000 + 1) = true := by
  decide +kernel

theorem w637 : walk 14059095748869 1273814 387103 387279 4794854985221559 4794986514894883 2000 =
  some (387754, 387837, 4795365645276823, 4795424228122407) := by
  decide +kernel

theorem c637 : Small.chkStep 14059095748869 1000000000000 1 (1273814 + 2000 + 1) = true := by
  decide +kernel

theorem w638 : walk 14060662146827 1275814 387754 387837 4795365645276823 4795424228122407 2000 =
  some (388344, 388466, 4795827727827204, 4795916867338727) := by
  decide +kernel

theorem c638 : Small.chkStep 14060662146827 1000000000000 1 (1275814 + 2000 + 1) = true := by
  decide +kernel

theorem w639 : walk 14062226095020 1277814 388344 388466 4795827727827204 4795916867338727 2000 =
  some (388923, 389104, 4796280496721576, 4796415759516854) := by
  decide +kernel

theorem c639 : Small.chkStep 14062226095020 1000000000000 1 (1277814 + 2000 + 1) = true := by
  decide +kernel

theorem w640 : walk 14063787601097 1279814 388923 389104 4796280496721576 4796415759516854 2000 =
  some (389540, 389704, 4796762227942087, 4796884203488273) := by
  decide +kernel

theorem c640 : Small.chkStep 14063787601097 1000000000000 1 (1279814 + 2000 + 1) = true := by
  decide +kernel

theorem w641 : walk 14065346672674 1281814 389540 389704 4796762227942087 4796884203488273 2000 =
  some (390155, 390307, 4797241638823433, 4797354269413752) := by
  decide +kernel

theorem c641 : Small.chkStep 14065346672674 1000000000000 1 (1281814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
