/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleFast
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x6f1` for the tripleq29x6face1 case. -/
noncomputable def q29x6f1 : Tree := (.split [] (.leaf [o29_5481])
 (.split [o29_7184, o29_5482, o29_5484, o29_7185, o29_7186, o29_5489, o29_7187, o29_5490,
   o29_7188, o29_5491, o29_5495, o29_5497, o29_7189, o29_5498, o29_7190, o29_7191, o29_5500,
   o29_7192, o29_7193, o29_7194, o29_7195, o29_7196, o29_7197, o29_7198, o29_7199, o29_5504,
   o29_5506, o29_5507, o29_7200, o29_5508, o29_7201, o29_5510, o29_7202, o29_5514, o29_5515,
   o29_5516, o29_7203, o29_7204, o29_5521, o29_5522, o29_7205, o29_7206, o29_7207, o29_5528,
   o29_5529, o29_7208] (.leaf [o29_7209])
 (.leaf [o29_7209])
 (.leaf [o29_5481])
 (.leaf [o29_7209]))
 (.split [o29_5585, o29_5482, o29_7210, o29_5542, o29_7211, o29_5544, o29_7212, o29_5545,
   o29_7213, o29_5492, o29_5495, o29_7214, o29_7189, o29_5560, o29_5653, o29_7215, o29_5562,
   o29_5671, o29_7216, o29_7195, o29_7198, o29_7199, o29_7217, o29_5673, o29_5566, o29_7218,
   o29_7219, o29_7220, o29_5676, o29_7207, o29_5677, o29_5528, o29_5529, o29_5678, o29_5679,
   o29_5680, o29_7221, o29_7222, o29_7223, o29_7224, o29_7225, o29_7226, o29_5682, o29_7227,
   o29_7228, o29_5685] (.leaf [o29_5481])
 (.leaf [o29_5481])
 (.leaf [o29_5481])
 (.leaf [o29_5481]))
 (.leaf [o29_7209]))
theorem okq29x6f1 : (covered 29 dirs29 (3, 0, 1) (-1, 0, 0) (0, 1, 1) q29x6f1 ||| 0x0) =
  (sunMask% [
      "3g9787/"])
  := by rw [speed]; decide +kernel

end Sun273568.Triples
