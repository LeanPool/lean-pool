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

theorem w81 : walk 12006493022003 161814 49162 49205 4167587437406123 4167879694232762 2000 = some
  (49794, 49788, 4171469467345230, 4171460312633153) := by
  decide +kernel

theorem c81 : Small.chkStep 12006493022003 1000000000000 1 (161814 + 2000 + 1) = true := by
  decide +kernel

theorem w82 : walk 12018627988740 163814 49794 49788 4171469467345230 4171460312633153 2000 = some
  (50426, 50374, 4175304121969865, 4175015886833898) := by
  decide +kernel

theorem c82 : Small.chkStep 12018627988740 1000000000000 1 (163814 + 2000 + 1) = true := by
  decide +kernel

theorem w83 : walk 12030617461856 165814 50426 50374 4175304121969865 4175015886833898 2000 = some
  (51027, 50990, 4178906663774965, 4178708871160716) := by
  decide +kernel

theorem c83 : Small.chkStep 12030617461856 1000000000000 1 (165814 + 2000 + 1) = true := by
  decide +kernel

theorem w84 : walk 12042464888883 167814 51027 50990 4178906663774965 4178708871160716 2000 = some
  (51670, 51566, 4182716398321357, 4182120099392791) := by
  decide +kernel

theorem c84 : Small.chkStep 12042464888883 1000000000000 1 (167814 + 2000 + 1) = true := by
  decide +kernel

theorem w85 : walk 12054173596250 169814 51670 51566 4182716398321357 4182120099392791 2000 = some
  (52267, 52179, 4186211515213599, 4185708764665307) := by
  decide +kernel

theorem c85 : Small.chkStep 12054173596250 1000000000000 1 (169814 + 2000 + 1) = true := by
  decide +kernel

theorem w86 : walk 12065746794891 171814 52267 52179 4186211515213599 4185708764665307 2000 = some
  (52879, 52788, 4189752774401122, 4189232951642133) := by
  decide +kernel

theorem c86 : Small.chkStep 12065746794891 1000000000000 1 (171814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
