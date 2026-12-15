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

theorem w630 : walk 14048061719447 1259814 382888 382974 4791527873105039 4791588042888323 2000 =
  some (383463, 383612, 4791983921322502, 4792094071327345) := by
  decide +kernel

theorem c630 : Small.chkStep 14048061719447 1000000000000 1 (1259814 + 2000 + 1) = true := by
  decide +kernel

theorem w631 : walk 14049645483037 1261814 383463 383612 4791983921322502 4792094071327345 2000 =
  some (384073, 384218, 4792466962301251, 4792573959978998) := by
  decide +kernel

theorem c631 : Small.chkStep 14049645483037 1000000000000 1 (1261814 + 2000 + 1) = true := by
  decide +kernel

theorem w632 : walk 14051226742286 1263814 384073 384218 4792466962301251 4792573959978998 2000 =
  some (384676, 384836, 4792943727415755, 4793062558393970) := by
  decide +kernel

theorem c632 : Small.chkStep 14051226742286 1000000000000 1 (1263814 + 2000 + 1) = true := by
  decide +kernel

theorem w633 : walk 14052805505101 1265814 384676 384836 4792943727415755 4793062558393970 2000 =
  some (385260, 385470, 4793404719963218, 4793563031550287) := by
  decide +kernel

theorem c633 : Small.chkStep 14052805505101 1000000000000 1 (1265814 + 2000 + 1) = true := by
  decide +kernel

theorem w634 : walk 14054381779352 1267814 385260 385470 4793404719963218 4793563031550287 2000 =
  some (385879, 386069, 4793892570668075, 4794035130048407) := by
  decide +kernel

theorem c634 : Small.chkStep 14054381779352 1000000000000 1 (1267814 + 2000 + 1) = true := by
  decide +kernel

theorem w635 : walk 14055955572873 1269814 385879 386069 4793892570668075 4794035130048407 2000 =
  some (386494, 386670, 4794376508734891, 4794508056545371) := by
  decide +kernel

theorem c635 : Small.chkStep 14055955572873 1000000000000 1 (1269814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
