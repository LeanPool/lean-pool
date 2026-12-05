/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CoframeWedge

/-! # Rank-one AK recipe, pointwise data

The pair of the coframe and weighted torsion is stored up to a common
phase, exactly as in `SignedCalibration`. We do not assume the coframe has full rank.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Surgery

open Manifolds

/-- Data for surface calibration consisting of `metric`, `weight`, `logDerivative`, `area`. -/
@[ext] structure SurfaceCalibration (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Metric of `SurfaceCalibration`, of type `Gram E`. -/
  metric : Gram E
  /-- Weight of `SurfaceCalibration`, of type `ℝ`. -/
  weight : ℝ
  /-- Log derivative of `SurfaceCalibration`, of type `Alternating E ℝ 1`. -/
  logDerivative : Alternating E ℝ 1
  /-- Area of `SurfaceCalibration`, of type `Alternating E ℝ 2`. -/
  area : Alternating E ℝ 2
  /--
  Phase class of `SurfaceCalibration`, of type `Set (Alternating E ℂ 1 × Alternating E ℂ 2)`.
  -/
  phaseClass : Set (Alternating E ℂ 1 × Alternating E ℂ 2)
  deriving Inhabited

namespace SurfaceCalibration

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Of frame defined by `⟨complexGram e,q,l,complexArea e,phaseOrbit e n⟩`. -/
def ofFrame (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2) :
    SurfaceCalibration E :=
  ⟨complexGram e,q,l,complexArea e,phaseOrbit e n⟩

/-- Flat defined by `⟨g,q,l,area,{p | complexGram p.1 = g ∧ complexArea p.1 = area ∧ p.2 = 0}⟩`. -/
def flat (g : Gram E) (area : Alternating E ℝ 2) (q : ℝ) (l : Alternating E ℝ 1) :
    SurfaceCalibration E :=
  ⟨g,q,l,area,{p | complexGram p.1 = g ∧ complexArea p.1 = area ∧ p.2 = 0}⟩

/-- Pull a surface calibration back along a continuous linear map. -/
def pull (f : E →L[ℝ] F) (w : SurfaceCalibration F) : SurfaceCalibration E :=
  ⟨w.metric.pull f,w.weight,w.logDerivative.pull f,w.area.pull f,
    (fun p => (Alternating.pull f p.1,Alternating.pull f p.2)) '' w.phaseClass⟩

/-- Reverse the calibration area form and conjugate the phase class. -/
def flip (w : SurfaceCalibration E) : SurfaceCalibration E :=
  ⟨w.metric,w.weight,w.logDerivative,-w.area,(fun p => (conjPart p.1,conjPart p.2)) '' w.phaseClass⟩

/-- Signed defined by `if 0 ≤ s then w else w.flip`. -/
def signed (s : ℤ) (w : SurfaceCalibration E) : SurfaceCalibration E := if 0 ≤ s then w else w.flip

/-- The condition `∀ p ∈ w.phaseClass, p.2 = 0`. -/
def Flat (w : SurfaceCalibration E) : Prop := ∀ p ∈ w.phaseClass, p.2 = 0

/-- The condition `∃ e q l n, w = ofFrame e q l n`. -/
def Representable (w : SurfaceCalibration E) : Prop := ∃ e q l n, w = ofFrame e q l n

end SurfaceCalibration
end Yamabe.Surgery

end

end

end ExoticFourSphere
