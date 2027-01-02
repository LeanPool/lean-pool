/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Prune29r0x10 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x10Chunk45` for the prune29r0x10batch9 case. -/
noncomputable def r0x10Chunk45 : List Cut := [
  ⟨38956, 3, (3, 3, 5), [(5, (0, 1, 2)), (5, (0, 1, 3)), (29, (1, 12, 0)), (29, (1, 0, 12))], (1,
  1, 1), (1, 1, 2), (2, 0, 0), ((-1, 2, 2), (2, 2, -1), (-2, 1, -2)), [33059, 0, 13484, 6959]⟩,
  ⟨38978, 3, (0, 1, 3), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 17, 0)), (29, (1, 16, 27))],
  (1, 1, 2), (1, 2, 1), (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), [27736, 14686, 0,
  1636]⟩, ⟨38990, 3, (0, 1, 3), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 17, 0)), (29, (1, 13,
  2))], (1, 1, 2), (1, 2, 1), (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), [27735,
  14685, 0, 1635]⟩, ⟨39069, 5, (2, 5, 5), [(3, (1, 1, 2)), (3, (1, 2, 2)), (29, (1, 20, 18)),
  (29, (1, 16, 2))], (1, 3, 0), (1, 0, 2), (3, 0, 0), ((-3, -4, 0), (0, 0, 5), (4, -3, 0)),
  [12278, 10538, 0, 8798, 8363, 7928]⟩]

theorem r0x10Chunk45_checked :
    removed layer0 (5,2,5) r0x10Chunk45 =
      sunMask% [
      "2z19/400400001z9739/"] := by
  decide +kernel

end Sun273568.Prune29
