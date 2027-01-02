/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.ActionDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Defs

/-! # Definition of optimal actions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction
open Set

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

/-- Extremal optimizer closure of codes on code intervals. -/
class Optimal : Prop extends Φ.Basic, Φ.Scaling where
  ends {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) ∧
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p t)

/-- Translate penalties (targets and weights). -/
def trPens {ι : Type*} (A : W.C.Ob) (p : Pens ι W.G.Cut) (z : Z G) : Pens ι W.G.Cut :=
  (p.map fun X ↦ Φ.tr A X z).scale z.R

end OAI.NumberTheory.BSD.RADCOM.CoreAction
