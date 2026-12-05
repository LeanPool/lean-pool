/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerDef

/-! A metric, pointwise almost-Kähler data and a scalar cutoff interpolate between ordinary and
calibrated regions. Separate cutoff functions enter the equation and the energy estimates. -/

namespace ExoticFourSphere

/-!
# Hybrid geometry for localization

Raw geometry. `σ` switches between ordinary (`0`) and calibrated (`1`) equations.
Energy cutoff `chi` switches separately.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
venues Y F

section
variable (X)

/-- Input geometry. twisted almost-Kähler data are used only where `σ` is positive. -/
structure HybridGeometry where
  /-- G of `HybridGeometry`, of type `Riemannian X`. -/
  g : Riemannian X
  /-- Kahler data of `HybridGeometry`, of type `X → TwistedAlmostKahler E`. -/
  kahlerData : X → TwistedAlmostKahler E
  /-- The `σ` component of `HybridGeometry`, with type `X → ℝ`. -/
  σ : X → ℝ

end

namespace HybridGeometry

/-- The hybrid geometry with the ordinary metric and zero interpolation weight. -/
def ordinary (g : Riemannian X) : HybridGeometry X :=
  ⟨g, default, fun _ => 0⟩

/-- The hybrid geometry that uses the given almost Kähler data at weight one. -/
def pure (g : Riemannian X) (ak : X → TwistedAlmostKahler E) : HybridGeometry X :=
  ⟨g, ak, fun _ => 1⟩

/-- Master cutoff. -/
def smoothStep (s : ℝ) : ℝ :=
  Real.smoothTransition (5*s) ^ 2

/-- A constant controlling derivatives of cutoffs. -/
@[irreducible]
def cutoffBound : ℝ :=
  1 + 10 * |sSup ((fun s => ‖deriv Real.smoothTransition s‖) '' Icc (-5) 5)|

/-- Equation cutoff: switches between .2 and .4. -/
def equationCutoff (b : HybridGeometry X) (x : X) : ℝ :=
  smoothStep (b.σ x - 0.2)

/-- Energy cutoff: switches between .6 and .8. -/
def energyCutoff (b : HybridGeometry X) (x : X) : ℝ :=
  smoothStep (b.σ x - 0.6)

/-- The hybrid geometry obtained by pulling its fields back along the given map. -/
def pull (f : X → Y) (b : HybridGeometry Y) : HybridGeometry X where
  g := b.g.pull f
  kahlerData := fun x => (b.kahlerData (f x)).pull (diff f x)
  σ := b.σ ∘ f

/-- One geometry is a pullback of another at the indicated point;
unused data may differ. -/
structure MatchesUnderLinearMap (b : HybridGeometry X) (c : HybridGeometry Y) (x : X) (y : Y)
    (L : E →L[ℝ] F) : Prop where
  g : b.g x = (c.g y).pull L
  σ : b.σ x = c.σ y
  almostKahler : 0 < b.σ x → b.kahlerData x = (c.kahlerData y).pull L

/-- The matches at condition `MatchesUnderLinearMap b c x (f x) (diff f x)`. -/
def MatchesAt (b : HybridGeometry X) (c : HybridGeometry Y) (f : X → Y) (x : X) : Prop :=
  MatchesUnderLinearMap b c x (f x) (diff f x)

/-- The matches condition `∀ x, MatchesAt b c f x`. -/
def Matches (b : HybridGeometry X) (c : HybridGeometry Y) (f : X → Y) : Prop :=
  ∀ x, MatchesAt b c f x

end HybridGeometry
end Yamabe.Localization

end

end ExoticFourSphere
