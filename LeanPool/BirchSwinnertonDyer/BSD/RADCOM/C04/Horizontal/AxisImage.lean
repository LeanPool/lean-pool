/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Jet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Wall

/-!
# Horizontal singleton literal wall image
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet LitMult

/-- For a torsion point on a matching axis, the image of the scalar action on the axis wall equals
the jet `W.jet`. -/
class AxisImageAPI : Prop where
  act_wall_singleton (W : Coh) [W.Coords] (E : Curve)
      {a : Color} {i : ℕ} {w r : ℚ} {P} :
    color i = a → IsOfFinAddOrder P → 0 ≤ r → r < w →
    (W.act E ((w-r) • HMat.diagId {i}) (w • HMat.diagId {i})
      (wall E a (QMat.unitRow i) P r)).im =
      W.jet (a.curve E) i w P r

export AxisImageAPI (act_wall_singleton)

end OAI.NumberTheory.BSD.RADCOM.Coh
