/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.ShiftSat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Transform
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.BundleLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.LawConv

/-!
Degree function and slope under shift at a place.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR
namespace Coh.Place

variable {W : Coh} [W.Strict] (v : W.Place) {A : W.C.Ob}

theorem D_shift (t : ℝ) (A : W.C.Ob) :
    (W.D (v.shift t A)).Same ((W.D A).shift (v.weight * t)) where
  iff _ := v.reg_shift t
  eq hx := v.deg_shift t ((v.reg_shift t).mp hx)

theorem slope_shift [W.Metric] (t : ℝ) (ha : W.Bundle A) :
    W.slope (v.shift t A) = (W.slope A).shift (v.weight * t) := by
  refine SLaw.call_ext fun x => ?_
  rw [((v.bundle_shift t).mpr ha).slope_call, (v.D_shift _ _).H, Deg.H_shift,
    SLaw.call_shift, ha.slope_call]

end Coh.Place

end OAI.NumberTheory.BSD.RADCOM
