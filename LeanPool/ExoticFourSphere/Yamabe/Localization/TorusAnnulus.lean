/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.HybridGeometry
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.ThreeTorus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SpinRateDef
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Frame
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Identification
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.SmoothMetric

/-!
A family of parallel tori connects a calibrated region to the surgery seam. Its distortion and
volume bounds control the variation of holonomy along this family.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Holonomy
open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances

/--
Data for torus annulus consisting of `innerRadius`, `outerRadius`, `parametrization`,
`coframe`.
-/
structure TorusAnnulus (X : Type) where
  /-- Terminal radius. -/
  innerRadius : ℝ
  /-- Outermost radius. -/
  outerRadius : ℝ
  /-- Parametrization of `TorusAnnulus`, of type `ℝ × Tor3 → X`. -/
  parametrization : ℝ × Tor3 → X
  /-- Coframe of `TorusAnnulus`, of type `Solder (ℝ × Tor3) E4`. -/
  coframe : Solder (ℝ × Tor3) E4

namespace TorusAnnulus

variable {X : Type}

/-- Domain defined by `Set.Icc c.innerRadius c.outerRadius ×ˢ (Set.univ : Set Tor3)`. -/
def domain (c : TorusAnnulus X) := Set.Icc c.innerRadius c.outerRadius ×ˢ (Set.univ : Set Tor3)

/-- Outer band defined by `Set.Ioo (c.outerRadius / 2) c.outerRadius ×ˢ (Set.univ : Set Tor3)`. -/
def outerBand (c : TorusAnnulus X) :=
    Set.Ioo (c.outerRadius / 2) c.outerRadius ×ˢ (Set.univ : Set Tor3)

/-- Angular defined by `(0,Pi.single i 1)`. -/
def angular (i : Fin 3) : ℝ × (Fin 3 → ℝ) := (0,Pi.single i 1)

/-- Coordinate basis, radial direction first. -/
def basis : (Fin 4 → ℝ) ≃L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
  (Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)).symm

/-- The determinant of an annular map in the specified domain and ambient bases. -/
def det (L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E4) : ℝ :=
  (E4.equiv.toContinuousLinearMap ∘L L ∘L basis.toContinuousLinearMap).toLinearMap.det

/-- Jacobian defined by `|det (c.coframe x)|`. -/
def jacobian (c : TorusAnnulus X) (x : ℝ × Tor3) := |det (c.coframe x)|

/-- The unit exterior cut is the terminal slice. -/
structure Matches (c : TorusAnnulus X) (t : Tube X Tor3) : Prop where
  ann : ∀ y : Tor3, c.parametrization (c.innerRadius,y) = t.centralSlice y
  solder : ∀ (y : Tor3) (v : Fin 3 → ℝ), c.coframe (c.innerRadius,y) (0,v) = Hexagonal.frameL (0,v)

variable [TopologicalSpace X] [Space X] [Model X E4]

/-- The valid with `innerRadius_pos`, `innerRadius_le`, `log_le`, `so`, `inj`. -/
structure Valid (c : TorusAnnulus X) (o : Orientation X) (b : HybridGeometry X) (R : ℝ) : Prop where
  innerRadius_pos : 0 < c.innerRadius
  innerRadius_le : c.innerRadius ≤ c.outerRadius / 2
  log_le : Real.log c.outerRadius - Real.log c.innerRadius ≤ Real.exp (0.01 * R)
  so : SmoothOn ⊤ c.parametrization c.domain
  inj : Set.InjOn c.parametrization c.domain
  solder : Solder.RegularOn 1 ⊤ c.coframe c.domain
  metric : Set.EqOn (Riemannian.pullWithin c.parametrization c.domain b.g) c.coframe.metric c.domain
  pos : Orientation.PreservesOrientationOn c.coframe.orient o c.parametrization c.domain

  /-- Distortion estimate for a radial strip swept by a short loop. -/
  distortion : ∀ x ∈ c.domain, ∀ i : Fin 3, i ≠ 0 →
    x.1 * ‖c.coframe x (1,0)‖ ^ 2 * ‖c.coframe x (angular i)‖ ^ 2 ≤
      Real.exp (0.79 * R) * c.jacobian x
  /-- Where not standard, small total volume (thus small total curvature). -/
  thin : ∀ x ∈ c.domain, 0 < b.σ (c.parametrization x) →
    x.1 * c.jacobian x ≤ Real.exp (-0.86 * R)

  calibratedBand : ∀ x ∈ c.outerBand, b.σ (c.parametrization x) = 1
  thick : ∀ x ∈ c.outerBand, Real.exp (-0.90 * R) ≤ x.1 * c.jacobian x
  speed : ∀ x ∈ c.outerBand, ∀ i : Fin 3, i ≠ 0 → ‖c.coframe x (angular i)‖ ≤ 1
  tiny : ∀ x ∈ c.outerBand, ∀ i : Fin 3, i ≠ 0 →
    SmallSpinRateAt (Yamabe.Monopole.TwistedAlmostKahler.mpull c.parametrization b.kahlerData)
      c.coframe x (angular i) (Real.exp (-0.01 * R))

end TorusAnnulus

/-- TorusAnnulus existence, terminating on the given tube seam in standard frame. -/
def ExteriorHolonomy {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    (o : Orientation X) (b : HybridGeometry X) (R : ℝ) (t : Tube X Tor3) : Prop :=
  ∃ c : TorusAnnulus X, c.Valid o b R ∧ c.Matches t

end Yamabe.Localization.Holonomy

end

end

end ExoticFourSphere
