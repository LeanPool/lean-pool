/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Prune29r0x7 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r0x7Chunk55` for the prune29r0x7batch11 case. -/
noncomputable def r0x7Chunk55 : List Cut := [
  ⟨38426, 3, (3, 3, 5), [(5, (0, 1, 2)), (5, (1, 2, 0)), (29, (1, 20, 11)), (29, (1, 17, 0))],
  (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 33400, 26875,
  20350]⟩, ⟨39067, 3, (3, 3, 5), [(5, (0, 1, 2)), (5, (0, 1, 3)), (29, (1, 9, 18)), (29, (1, 2,
  13))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 32699,
  26174, 19649]⟩, ⟨39073, 3, (3, 3, 5), [(5, (0, 1, 2)), (5, (0, 1, 3)), (29, (1, 9, 18)), (29,
  (1, 8, 15))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0,
  32937, 26412, 19887]⟩]

theorem r0x7Chunk55_checked :
    removed layer0 (3,3,5) r0x7Chunk55 =
      sunMask% [
      "208z159/4z9606/"] := by
  decide +kernel

end Sun273568.Prune29
