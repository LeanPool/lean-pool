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

theorem w648 : walk 14076192639943 1295814 393813 393942 4800077594769234 4800172655948554 2000 =
  some (394413, 394560, 4800540278273636, 4800649196862532) := by
  decide +kernel

theorem c648 : Small.chkStep 14076192639943 1000000000000 1 (1295814 + 2000 + 1) = true := by
  decide +kernel

theorem w649 : walk 14077732505432 1297814 394413 394560 4800540278273636 4800649196862532 2000 =
  some (395058, 395133, 4801036881485546, 4801090372505304) := by
  decide +kernel

theorem c649 : Small.chkStep 14077732505432 1000000000000 1 (1297814 + 2000 + 1) = true := by
  decide +kernel

theorem w650 : walk 14079270003381 1299814 395058 395133 4801036881485546 4801090372505304 2000 =
  some (395655, 395750, 4801495821696587, 4801564694184438) := by
  decide +kernel

theorem c650 : Small.chkStep 14079270003381 1000000000000 1 (1299814 + 2000 + 1) = true := by
  decide +kernel

theorem w651 : walk 14080805141058 1301814 395655 395750 4801495821696587 4801564694184438 2000 =
  some (396256, 396366, 4801957128266699, 4802037517562856) := by
  decide +kernel

theorem c651 : Small.chkStep 14080805141058 1000000000000 1 (1301814 + 2000 + 1) = true := by
  decide +kernel

theorem w652 : walk 14082337925699 1303814 396256 396366 4801957128266699 4802037517562856 2000 =
  some (396865, 396973, 4802423852789573, 4802502725021749) := by
  decide +kernel

theorem c652 : Small.chkStep 14082337925699 1000000000000 1 (1303814 + 2000 + 1) = true := by
  decide +kernel

theorem w653 : walk 14083868364507 1305814 396865 396973 4802423852789573 4802502725021749 2000 =
  some (397480, 397569, 4802894461933510, 4802958795882653) := by
  decide +kernel

theorem c653 : Small.chkStep 14083868364507 1000000000000 1 (1305814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
