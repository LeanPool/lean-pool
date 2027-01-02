/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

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
  /-- The number field of the requested packet. -/
  K : NF
  ok : FieldOK K
  /-- The ring homomorphism from the field `K` into `F`, the packet's color. -/
  σ : K →+* F
  /-- The dimension of the requested packet. -/
  d : Dim M
  /-- The box of the requested packet. -/
  B : Box

namespace Request

variable {F : NF} {M : WeightPlan} (R : Request F M)

/-- The register given by the label of the request's field and dimension at modulus `N`. -/
abbrev reg (N : Modulus) : Reg M.scale := label R.K R.d N

/-- The ratio of the dimension data times the mass of the box. -/
def mass : ℝ := R.d.ratio * R.B.mass

/-- The ratio of the dimension data times the volume of the box. -/
def slope : ℝ := R.d.ratio * R.B.vol

/-- Height budget, with absolute constant C. -/
def budget (C w : ℝ) : ℝ :=
  R.slope * (w + C * R.B.h * (rdLog R.K + Real.log (2 / R.B.ell)))

end Request
end OAI.NumberTheory.BSD.RADCOM.Tape
