/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.RunOK
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Lane
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Assembly.Grown

/-!
# Gallery

Ambient realization data fixed at one site.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

/-- The realization data fixed at one site: a site, slots and slot evaluations on the map `Φ`, with
their laws. -/
structure Gallery {s : Kit} {G : Sheet} (Φ : s.N.Map G)
    [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP] where
  /-- The site of the gallery. -/
  d : Site s
  /-- The slot data on the map `Φ`. -/
  S : Slots Φ
  /-- The evaluation of the root templates of the site on slots. -/
  E : SlotEval d.r Φ
  laws : d.Laws
  slots : S.Law
  natural : E.Natural S
  run : E.RunOK S
  split : S.SplitSlope

namespace Gallery

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

variable {C D : Type} [Fintype C] [Fintype D]

/-- The type of templates on the slot set `C` over the source of the link `y`. -/
abbrev Tpl (C : Type) [Fintype C] (y : Φ.Link) := g.d.r.Tpl C y.src
/-- The stage of the gallery site at the placement `a` over the source of `y`. -/
abbrev stage (a : D ↪ C) (y : Φ.Link) := g.d.r.stage a y.src
/-- The host object of the gallery slots on `C` over the link `y`. -/
abbrev host (C : Type) [Fintype C] (y : Φ.Link) := g.S.host C y

/-- Evaluate a root template. -/
def eval (y : Φ.Link) : g.Tpl C y → G.Cut := g.E.eval C y

/-- The sublattice of evaluable cuts. -/
def Shows (C : Type) [Fintype C] (y : Φ.Link) (A : G.Cut) : Prop :=
  A ∈ Set.range (g.eval (C := C) y)

/-- Evaluate endpoints. -/
def ends (y : Φ.Link) (e : Ends (g.Tpl C y)) : Ends G.Cut := e.map (g.eval y)

/-- Single pair interval (on Bool slots). -/
def pair : Ends G.Cut := g.ends 1 g.d.pair.ends

/-- Joint interval. -/
def joint (R : Type) [Fintype R] [Nonempty R] : Ends G.Cut :=
  g.ends 1 (g.d.joint R).ends

variable {Λ R : Type} [Fintype Λ] [Fintype R] [Nonempty R]

/-- Interval painted from a blend, ready for analysis.
The weights are the lane masses and need not be normalized. -/
def Paint (a : D ↪ C) (y : Φ.Link)
    (p : Λ → R × Bool ≃ D) (w : Λ → ℝ) (e : Ends G.Cut) : Prop :=
  ∃ v : Λ → Ends (g.Tpl C y), g.d.Blend a p w v ∧ g.ends y (.mix v) = e

/-- The slope law of the endpoint pair `e` for the degree function read at `x`. -/
def slope (a : D ↪ C) (y : Φ.Link) (e : Ends G.Cut) (x : QCol D) : SLaw :=
  e.slope ((g.S.read a y).h x)

/-- The slope of the gallery pair on two slots at the column `x`. -/
def pairSlope (x : QCol Bool) : SLaw :=
  g.slope (.refl _) 1 g.pair x

/-- The slope of the joint pair on the slots `R × Bool` at the column `x`. -/
def jointSlope (x : QCol (R × Bool)) : SLaw :=
  g.slope (.refl _) 1 (g.joint R) x

end Gallery

open OAI.NumberTheory.HeckeWeil.AR in
/-- The difference `len e.hi - len e.lo` of the lengths of the endpoints. -/
def Ends.mass {G : Sheet} [G.Length] (e : Ends G.Cut) : ℝ :=
  len e.hi - len e.lo

end OAI.NumberTheory.BSD.RADCOM.C10
