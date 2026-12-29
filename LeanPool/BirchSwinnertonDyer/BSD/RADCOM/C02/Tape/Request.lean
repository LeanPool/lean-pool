/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Place
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Slot.BoxDefs
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.Hartley

/-!
# Packet requests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent OAI.NumberTheory.RankCircuits

/-- Request for a packet (field with color, dimension, box). -/
structure Request (F : NF) (M : WeightPlan) where
  K : NF
  ok : FieldOK K
  σ : K →+* F
  d : Dim M
  B : Box

namespace Request

variable {F : NF} {M : WeightPlan} (R : Request F M)

abbrev reg (N : Modulus) : Reg M.scale := label R.K R.d N

def mass : ℝ := R.d.ratio * R.B.mass

def slope : ℝ := R.d.ratio * R.B.vol

/-- Height budget, with absolute constant C. -/
def budget (C w : ℝ) : ℝ :=
  R.slope * (w + C * R.B.h * (rdLog R.K + Real.log (2 / R.B.ell)))

end Request
end OAI.NumberTheory.BSD.RADCOM.Tape
