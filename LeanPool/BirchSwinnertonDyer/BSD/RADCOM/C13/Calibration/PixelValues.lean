/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.Pixel
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.CutGram
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.QGram.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws

/-!
# Pixel service by rank Gram valuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

instance pixelService : PixelService where
  rule f y p :=
    pixelRule y {
      mono f x z hb l := y.gram_sub_mono f x z l hb
      quot f x b := y.gram_quot f x b
      sup f x z hi _ b := eq_sub_iff_add_eq.mpr (y.gram_sub_sup_inf f x z hi b)
    } f p

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
