/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Gadget.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Affordable

/-! # Sparks of gadgets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric] {p : Param} {G : Type}
  (g : Gadget W p G) {B : ℕ}

/-- The ratio `len g.X / W.r g.sep`. -/
def theta : ℝ := len g.X / W.r g.sep

variable [AddCommGroup G] (b : g.book.Enc (ZMod B))

/-- Sensitivity tests. -/
def probe (t : G) : W.G.Back.Cut :=
  g.out b (fun i => (i.val : ℤ) • t)

/-- Basis-free (no horizontal bundle involved) detection conclusions.
In addition we have `Detects` per horizontal literal host. -/
structure Spark : Prop where
  good : g.Good (1e30 / p.L)
  affordable : W.Affordable g.sep 2 g.X
  sensitive : ∃ t, W.r (b.box * g.sep) * (g.theta + 1e-21) ≤
    len (g.probe b 0 ⊔ g.probe b t)

variable [Fintype G]

/-- The join over `t` of the probe cuts `g.probe b t` multiplied with `J t`. -/
def beam (J : G → W.G.Back.Cut) : W.G.Back.Cut :=
  Finset.univ.sup fun t => g.probe b t * J t

/-- The beam of `J` is affordable at price `3` and has length at most `rank * (g.theta + 1e-21 /
2)`. -/
structure Detects (V : W.C.Ob) (J : G → W.G.Back.Cut) : Prop where
  affordable : W.Affordable (b.box * g.sep * V) 3 (g.beam b J)
  len : len (g.beam b J) ≤ W.r (b.box * g.sep * V) * (g.theta + 1e-21/2)

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
