/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23r0x11Batch5
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Combining checked pruning masks -/

@[expose] public section

namespace Sun273568.Prune23

/-- A consecutive group of checked cuts for this row. -/
noncomputable def r0x11Group5 : List Cut :=
  r0x11Chunk25 ++ r0x11Chunk26 ++ r0x11Chunk27 ++ r0x11Chunk28 ++ r0x11Chunk29

/-- The union of the removed positions checked for this group. -/
noncomputable def r0x11Group5Mask : Nat :=
  sunMask% [
    "8001200005400080000080400002z32/1420000004000800000200268804dz34/163000290000000",
    "00418000000002500001z14/4z12/100002000280018000000081068008000082402001000006z10",
    "/10090a4cz12/200008z14/10002z14/401000000400820000000002080046000000400000003081",
    "000000200000000200408500c00088c10a00400000002000022000080000000102z18/2004000214",
    "0000000025z20/41z45/4z4923/"]

theorem r0x11Group5_checked : removed layer0 (5,3,3) r0x11Group5 = r0x11Group5Mask := by
  simp only [r0x11Group5, removed_append,
    r0x11Chunk25_checked, r0x11Chunk26_checked, r0x11Chunk27_checked, r0x11Chunk28_checked,
    r0x11Chunk29_checked]
  unfold r0x11Group5Mask
  decide +kernel

end Sun273568.Prune23
