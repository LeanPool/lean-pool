/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Seated
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.ExtLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PreRaw.Presentation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Shape
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Parameters for the Gateway construction
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

/-- The bundled parameters of the gateway construction: ultrafilter, categories, functors, group,
sheet, map, slots and realization. -/
structure Engine where
  /-- The index type of the ultrafilter. -/
  ι : Type 1
  /-- The free ultrafilter used in the construction. -/
  U : Ultrafilter ι
  [free : FreeUl U]
  /-- The first category `W` of the construction. -/
  W : Coh
  [w : W.Here]
  /-- The second category `V` of the construction. -/
  V : Coh
  [v : V.Here]
  /-- The third category `D` of the construction. -/
  D : Coh
  [d : D.Here]
  /-- The strong functor from `W` to `V`. -/
  F : W.Strong V
  /-- The joint functor data relating `U`, `V` and `D`. -/
  L : Joint U V D
  [shift : Shifted L]
  /-- The group of the construction. -/
  G : QGroup
  /-- The sheet with tensor used as the source of `Φ`. -/
  N : Sheet
  [ten : N.Tensor]
  /-- The map from the sheet to the sheet of `D`. -/
  Φ : N.Map D.G
  [sym : Φ.Sym]
  [pp : Φ.PP]
  /-- The slot data on `Φ`. -/
  S : Slots Φ
  /-- The assignment of a pack to each link of `Φ`. -/
  ext : Φ.Link → Pack F L
  /-- The quaternionic realization of the construction. -/
  r : Realize G F L ℍ
  external : ExtLaw ext
  law : S.Law
  seated : S.Seated ext r

namespace Engine

attribute [instance] free w v d shift ten sym pp

variable (E : Engine)

/-- The configuration type of a single mode. -/
abbrev Mode := Cfg E.G E.ι
/-- The type of presentations on `C` for the engine's map and object. -/
abbrev P (C : Type) := Pr E.Φ E.S.M C

variable {C A : Type} [Fintype C]

/-- The realized letter object for configurations `c` at `y`, shifted by `t`. -/
def whole (y : E.Φ.Link) (c : C → E.Mode) (t : ℝ) :=
  (E.D.place none).shift t (E.r.letterObj c (E.ext y))

/-- The realized letter pack for configurations `c` at `y`, shifted by `t`. -/
def packs (y : E.Φ.Link) (c : C → E.Mode) (t : ℝ) :=
  (E.r.letterPack c (E.ext y)).shift t

/-- The slice of the whole object along the presentation's slice. -/
def obj (p : E.P C) (c : C → E.Mode) (t : ℝ) : E.D.C.Ob :=
  E.D.shapes.slice (E.whole p.y c t) p.s

/-- The slice of the shifted pack along the presentation's slice. -/
def pack (p : E.P C) (c : C → E.Mode) (t : ℝ) : Pack E.F E.L :=
  (E.packs p.y c t).slice p.s

/-- Visible on the carrier of the interval. -/
def Vis (p : E.P C) (u : E.D.G.Cut) : Prop :=
  u ≤ p.s.obj.full ∧ E.S.Vis C p.y (p.s.pull u)

variable [Fintype A]

/-- The property that `u` lies under the slice object and its pull is admissible for the slot
reading. -/
def Regular (p : E.P C) (a : A ↪ C) (u : E.D.G.Cut) : Prop :=
  u ≤ p.s.obj.full ∧ (E.S.read a p.y).OK (p.s.pull u)

/-- The degree function on regular cuts: the slot reading relative to the lower end, minus `len u •
g`. -/
def vertical (p : E.P C) (a : A ↪ C) (g : HMat A) : Deg E.D.G.Cut (HMat A) where
  Reg := E.Regular p a
  deg u := (E.S.read a p.y).q (p.s.pull u) - (E.S.read a p.y).q p.s.lo - len u • g

/-- A good presentation whose lower and upper ends are admissible for the slot reading. -/
structure Live (p : E.P C) (a : A ↪ C) : Prop extends p.Good where
  lo : (E.S.read a p.y).OK p.s.lo
  hi : (E.S.read a p.y).OK p.s.hi

/-- The column `x` extended by zero along `a`. -/
abbrev pad (a : A ↪ C) (x : QCol A) := (QMat.select a).adj * x

/-- The property that the probe of configurations `c` equals the padding of `x`. -/
def At (a : A ↪ C) (c : C → E.Mode) (x : QCol A) : Prop :=
  Cfg.probe E.U c = pad a x

end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
