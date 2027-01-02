/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.TensorTask
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.TensorReduce
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.TiltPenalty
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Product

/-!
# Tensor pressure formula via slope convolution
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

public instance tensorPressureTheory : TensorPressureTheory where
  full_mul hS hA := Coh.PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hS.mul hA
    len_apply := fun hx => Cut.len_mul le_rfl hx
    slope_fin := Coh.TiltCompat.penalize_right hS hA
  }
  mul_full hA hS := Coh.PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hA.mul hS
    len_apply := fun hx => (Cut.len_mul hx le_rfl).trans (mul_comm ..)
    slope_fin := fun hp l => (Coh.TiltCompat.penalize_left hA hS hp l).trans (mul_comm ..)
  }

end OAI.NumberTheory.BSD.RADCOM
