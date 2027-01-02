/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.RFDefs

/-! # Slope of slot degrees -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- In a sharp `RF` object the slot degree is affine in width with slope `F.ρ * B.vol`. -/
class SlotAffine : Prop where
  slope {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.SharpRF P)
      (B : Box) (u v : ℝ) :
    W.d (F.S B v) - W.d (F.S B u) = F.ρ * B.vol * (v - u)

end OAI.NumberTheory.BSD.RADCOM
