/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Stereographic
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Transition
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinAxes

/-! Two compatible stereographic charts, a solder form and a spin bundle describe the round
geometry on a manifold diffeomorphic to the standard four-sphere. -/

namespace ExoticFourSphere

/-! A package describing the round geometry of a sphere by a pair of charts. -/

@[expose] public noncomputable section

namespace Yamabe.RoundSphere

open Monopole Manifolds
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

/-- Spin transition defined by `(unitQuaternion x, (unitQuaternion x)⁻¹)`. -/
def spinTransition (x : E4) : Spin4 := (unitQuaternion x, (unitQuaternion x)⁻¹)

/-- The round geometry with `spherical`. -/
structure RoundGeometry (P : Bundle X SO4) where
  spherical : DiffeomorphicSphere X
  /-- Solder form of `RoundGeometry`, of type `Solder X E4`. -/
  solderForm : Solder X E4
  smoothBundle : P.Regular ⊤
  smoothSolder : P.SmoothSolder ⊤ solderForm
  /-- Positive chart of `RoundGeometry`, of type `StereographicCharts X`. -/
  positiveChart : StereographicCharts X
  /-- Negative chart of `RoundGeometry`, of type `StereographicCharts X`. -/
  negativeChart : StereographicCharts X
  pos_zero : positiveChart.f 0 = negativeChart.pole
  neg_zero : negativeChart.f 0 = positiveChart.pole
  chartTransition_eq {x : E4} (hx : x ≠ 0) : negativeChart.f (chartTransition x) = positiveChart.f x
  /-- Spin bundle of `RoundGeometry`, of type `Bundle X Spin4`. -/
  spinBundle : Bundle X Spin4
  spin_good : spinBundle.Regular ⊤
  spin_rot : spinBundle.push Spin4.rot = P
  /-- Frame pos of `RoundGeometry`, of type `X → Spin4`. -/
  positiveFrame : X → Spin4
  /-- Frame neg of `RoundGeometry`, of type `X → Spin4`. -/
  negativeFrame : X → Spin4
  frame_pos_smooth : spinBundle.SmoothFrameOn ⊤ positiveFrame positiveChart.region
  frame_neg_smooth : spinBundle.SmoothFrameOn ⊤ negativeFrame negativeChart.region
  conformal_pos (x v : E4) :
    solderForm (positiveChart.f x) (diff positiveChart.f x v) =
      conformalFactor x • SO4.val (Spin4.rot (positiveFrame (positiveChart.f x))) v
  conformal_neg (x v : E4) :
    solderForm (negativeChart.f x) (diff negativeChart.f x v) =
      conformalFactor x • SO4.val (Spin4.rot (negativeFrame (negativeChart.f x))) v
  clutch {x : E4} (hx : x ≠ 0) :
    (negativeFrame (positiveChart.f x))⁻¹ * positiveFrame (positiveChart.f x) = spinTransition x

namespace RoundGeometry

variable {P : Bundle X SO4} (r : RoundGeometry P)

/-- Abbreviation for `r.solderForm.metric`. -/
abbrev g : Riemannian X := r.solderForm.metric

theorem ne : r.positiveChart.pole ≠ r.negativeChart.pole := r.neg_zero ▸ r.negativeChart.ne 0

theorem cover (x : X) : x ∈ r.positiveChart.region ∨ x ∈ r.negativeChart.region := by
  by_cases h : x = r.positiveChart.pole
  · exact .inr (h.symm ▸ r.ne)
  · exact .inl h

theorem union_eq_univ : r.positiveChart.region ∪ r.negativeChart.region = Set.univ :=
  Set.eq_univ_of_forall r.cover

theorem chartTransition_eq' {x : E4} (hx : x ≠ 0) : r.positiveChart.f
    (chartTransition x) = r.negativeChart.f x := by
  rw [← r.chartTransition_eq (chartTransition_ne hx), chartTransition_chartTransition]

theorem overlap_pos {x : E4} : r.positiveChart.f x ∈ r.negativeChart.region ↔ x ≠ 0 := by
  change r.positiveChart.f x ≠ r.negativeChart.pole ↔ _
  rw [← r.pos_zero, Ne, r.positiveChart.injective.eq_iff]

theorem overlap_neg {x : E4} : r.negativeChart.f x ∈ r.positiveChart.region ↔ x ≠ 0 := by
  change r.negativeChart.f x ≠ r.positiveChart.pole ↔ _
  rw [← r.neg_zero, Ne, r.negativeChart.injective.eq_iff]

end RoundGeometry
end Yamabe.RoundSphere

end

end ExoticFourSphere
