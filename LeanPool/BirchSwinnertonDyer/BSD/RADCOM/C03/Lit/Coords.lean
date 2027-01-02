/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Lit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Zonal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs

/-! # Coordinate structures on coherent categories -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Compatibility with places, projectors and scalars. -/
structure Lit.Agrees {W : Coh} [W.Zonal] [W.Linear KB] (L : W.Lit ⊤) : Prop where
  line (r : RP) (t : ℝ) : L.line (t • Bill.atRP r) = (W.place r).line t
  project {r : RP} (S : Zone r) {h : ℝ} : 0 ≤ h →
    (W.project S ((W.place r).tape h)).im =
      W.bandCut ((W.place r).line (-h)) 1 (L.line ((-h) • (Sᶜ).bill))
  scalar (x : KB) : L.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x

/-- A zonal, linear coherent structure with a literal structure over the full ground agreeing with
both. -/
class Coords (W : Coh) extends W.Zonal, W.Linear KB where
  /-- The literal structure on `W` over the full ground. -/
  coords : W.Lit ⊤
  agrees : @Lit.Agrees W toZonal toLinear coords

variable (W : Coh) [W.Coords]

/-- The literal structure of the coordinates. -/
abbrev lit : W.Lit ⊤ := Coords.coords

lemma lit_agrees : W.lit.Agrees := Coords.agrees

lemma lit_line (r : RP) (t : ℝ) : W.lit.line (t • Bill.atRP r) = (W.place r).line t :=
  W.lit_agrees.line r t

lemma lit_scalar (x : KB) :
    W.lit.map (Mold.num (fun _ => x)) = (1 : W.G.Ob).sca x :=
  W.lit_agrees.scalar x

namespace Map
variable {W} {V : Coh} [V.Coords]

/-- A zonal and linear map that preserves the literal structures. -/
class Coords (F : W.Map V) : Prop extends F.Zonal, F.Linear KB where
  lit : F.PreservesLit W.lit V.lit

variable (F : W.Map V) [F.Coords]

lemma lit : F.PreservesLit W.lit V.lit :=
  Coords.lit

lemma lit_obj {X : Mold} (h : X.Good ⊤) :
    F.c.ob (W.lit.obj X) = V.lit.obj X :=
  F.lit.obj h

lemma lit_map {X Y : Mold} {A : X.Mat Y} (h : A.Global ⊤) :
    F.g.arr (W.lit.map A) = V.lit.map A :=
  F.lit.map h

lemma lit_line (d : Bill) :
    F.c.ob (W.lit.line d) = V.lit.line d :=
  F.lit.line (by simp)

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
