/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Projections
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.EquationPullbackDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrdinaryEquation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Frame
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts

/-!
The monopole equation in the collar frame must agree with the ordinary flat equation on the
hexagonal cylinder.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

/-- Abbreviation for `ℝ × Tor3`. -/
abbrev Cyl := ℝ × Tor3

/-- The flat ordinary equation in hexagonal coordinates. -/
def cylinderEquation : Equation Cyl where
  solderForm := Hexagonal.frame
  rotationConnection := 0
  prescription _ := Spinor.moment

variable {X EX : Type} [TopologicalSpace X] [Space X] [Model X EX]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]

/-- Express an equation in a tubular frame. -/
def cutQ (t : Tube X Tor3) (S : FramedBundle X Tor3 SO4) (q : Equation X) : Equation Cyl :=
  Equation.frameW (S.bundle.pull t.embedding) 1 S.frame⁻¹ (q.pullW t.embedding t.domain) t.domain

/-- Equation is standard in collar. Does not include validity hypotheses. -/
def StandardEquation (t : Tube X Tor3) (S : FramedBundle X Tor3 SO4) (q : Equation X) : Prop :=
  (cutQ t S q).AgreesOn cylinderEquation t.domain

/-- Full compatibility of the pipe geometry. -/
structure CollarCompatible (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (q : Equation X) : Prop where
  tube : t.Regular
  bundle : B.Compatible t
  validEquation : q.RegularBackground B.bundle.rotationBundle
  equation_on_collar : StandardEquation t B.rotationBundle q

variable {L EL : Type} [TopologicalSpace L] [Space L] [Model L EL]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL]
variable {R ER : Type} [TopologicalSpace R] [Space R] [Model R ER]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER]

/-- Equation restricted to left piece. -/
def leftEq (g : Glue L R X Tor3) (s : BundleGluing L R X Tor3 SO4) (q : Equation X) : Equation L :=
  Equation.frame (s.whole.bundle.pull g.left) s.left.bundle s.identifyLeft (q.pull g.left)

/-- Equation restricted to right piece. -/
def rightEq (g : Glue L R X Tor3) (s : BundleGluing L R X Tor3 SO4) (q : Equation X) : Equation R :=
  Equation.frame (s.whole.bundle.pull g.right) s.right.bundle s.identifyRight (q.pull g.right)

/-- The gluing compatible with `glue`, `bundle`, `validEquation`, `equation_on_collar`. -/
structure GluingCompatible (g : Glue L R X Tor3) (b : BundleGluing L R X Tor3 SpinGaugeGroup)
    (q : Equation X) : Prop where
  glue : g.Regular
  bundle : b.Compatible g
  validEquation : q.RegularBackground b.whole.bundle.rotationBundle
  equation_on_collar : StandardEquation g.tube b.whole.rotationBundle q

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
