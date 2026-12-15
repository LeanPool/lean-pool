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

theorem w312 : walk 13346810080010 623814 189546 189695 4577794449436837 4578049904470286 2000 =
  some (190153, 190306, 4578765900659867, 4579027837036768) := by
  decide +kernel

theorem c312 : Small.chkStep 13346810080010 1000000000000 1 (623814 + 2000 + 1) = true := by
  decide +kernel

theorem w313 : walk 13350000816825 625814 190153 190306 4578765900659867 4579027837036768 2000 =
  some (190803, 190872, 4579802893349725, 4579930814625555) := by
  decide +kernel

theorem c313 : Small.chkStep 13350000816825 1000000000000 1 (625814 + 2000 + 1) = true := by
  decide +kernel

theorem w314 : walk 13353181405211 627814 190803 190872 4579802893349725 4579930814625555 2000 =
  some (191420, 191472, 4580784155484867, 4580884937481347) := by
  decide +kernel

theorem c314 : Small.chkStep 13353181405211 1000000000000 1 (627814 + 2000 + 1) = true := by
  decide +kernel

theorem w315 : walk 13356351909520 629814 191420 191472 4580784155484867 4580884937481347 2000 =
  some (192043, 192063, 4581771807321239, 4581821779719311) := by
  decide +kernel

theorem c315 : Small.chkStep 13356351909520 1000000000000 1 (629814 + 2000 + 1) = true := by
  decide +kernel

theorem w316 : walk 13359512393492 631814 192043 192063 4581771807321239 4581821779719311 2000 =
  some (192659, 192664, 4582745174533851, 4582771572737942) := by
  decide +kernel

theorem c316 : Small.chkStep 13359512393492 1000000000000 1 (631814 + 2000 + 1) = true := by
  decide +kernel

theorem w317 : walk 13362662920266 633814 192659 192664 4582745174533851 4582771572737942 2000 =
  some (193253, 193289, 4583680862713499, 4583756128630577) := by
  decide +kernel

theorem c317 : Small.chkStep 13362662920266 1000000000000 1 (633814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
