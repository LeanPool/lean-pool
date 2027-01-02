/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.CapDefs

/-!
# Capacity and pressure scaling for core actions

Two flavors of scaling:

* `CapScaling`: capacity on arbitrary core domains.
* `PScaling`: pressure on the whole bundle with code targets.

Both used on the way to proving `Optimal`. One can explain these results
by extremal optimizer transport, but it is important to prove them
independently and *before* constructing core optimizers.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

/-- Capacity scaling: capacity of a translated cut at parameter `z.R * t` is `z.R` times the
capacity at `t`. -/
class CapScaling : Prop where
  cap_tr {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t

/-- Scaling of pressure with finite code penalties. -/
class PScaling : Prop extends Φ.Basic, Φ.Scaling where
  P_tr {A} (h : W.Neutral A)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    (W.D A).P (Φ.trPens A p z) (z.R * t) = z.R * (W.D A).P p t

variable {Φ}

theorem Core.cap_tr [Φ.CapScaling] {A X} (h : Φ.Core A X) (z : Z G) (t : ℝ) :
    W.cap A (Φ.tr A X z) (z.R * t) = z.R * W.cap A X t :=
  CapScaling.cap_tr h z t

end OAI.NumberTheory.BSD.RADCOM.CoreAction
