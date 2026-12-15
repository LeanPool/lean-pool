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

theorem w596 : walk 13992664621084 1191814 362177 362358 4774626005177446 4774767222479589 2000 =
  some (362789, 362963, 4775139086073819, 4775274418434289) := by
  decide +kernel

theorem c596 : Small.chkStep 13992664621084 1000000000000 1 (1191814 + 2000 + 1) = true := by
  decide +kernel

theorem w597 : walk 13994338520796 1193814 362789 362963 4775139086073819 4775274418434289 2000 =
  some (363412, 363559, 4775660501762237, 4775773241170615) := by
  decide +kernel

theorem c597 : Small.chkStep 13994338520796 1000000000000 1 (1193814 + 2000 + 1) = true := by
  decide +kernel

theorem w598 : walk 13996009623250 1195814 363412 363559 4775660501762237 4775773241170615 2000 =
  some (364026, 364157, 4776173530095345, 4776272898401149) := by
  decide +kernel

theorem c598 : Small.chkStep 13996009623250 1000000000000 1 (1195814 + 2000 + 1) = true := by
  decide +kernel

theorem w599 : walk 13997677937778 1197814 364026 364157 4776173530095345 4776272898401149 2000 =
  some (364617, 364777, 4776666513342733, 4776790081058103) := by
  decide +kernel

theorem c599 : Small.chkStep 13997677937778 1000000000000 1 (1197814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
