/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePriceSample

/-! # Native Price Haar -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

namespace Selector.Common.Restart.Actual
open _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

variable {m K : ℝ} {T : Plane}

/-- Encodes a horizontal point and selector as a point of the three-coordinate torus. -/
def enc (z : Pt) : LiftedPathTorus p :=
  liftedPathTorusQuotient p (vec (reprPt z))

theorem enc_m : Measurable enc :=
  (continuous_liftedPathTorusQuotient p).measurable.comp (vc.measurable.comp repr_meas)
@[simp]
theorem de (z : Pt) : dec (enc z) = z :=
  project_repr z
theorem dadd (s t : LiftedPathTorus p) : dec (s + t) = dec s + dec t :=
  rfl
/-- Pushes product Haar measure forward to the three-coordinate torus. -/
def η :=
  (haar.prod selectorHaar).map enc
instance ηprob : IsProbabilityMeasure η :=
  (Measure.isProbabilityMeasure_map_iff enc_m.aemeasurable).2 inferInstance
instance ηhaar : η.IsAddLeftInvariant := by
  constructor
  intro x
  have k := measurePreserving_add_left (haar.prod selectorHaar) (dec x)
  have e : (x + ·) ∘ enc = enc ∘ (dec x + ·) := by
    funext y
    apply dinj
    simp [dadd]
  have mx : Measurable (x + ·) := measurable_const.add measurable_id
  rw [η, Measure.map_map mx enc_m, e, ← Measure.map_map enc_m k.measurable, k.map_eq]

/-- Reads the stationary density at a decoded torus point. -/
def density (z : LiftedPathTorus p) :=
  R.π (dec z)
theorem dcρ : Continuous (density R) :=
  (Cells.rho_cont R.D R.k R.p).comp dc
theorem density_fields (x : State 3) :
    density R (liftedPathTorusQuotient p x) = (fields R).ρ x := by
  change _ = R.S.density (unpack x)
  rw [R.lift_rho,
    show projectPt (unpack x) = dec (liftedPathTorusQuotient p (vec (unpack x))) by rfl, vu]
  rfl

theorem integrate (f : LiftedPathTorus p → ℝ) (mf : Measurable f) :
    (∫ x, density R x * f x ∂η) =
      ∫ x, R.S.density x * f (enc (projectPt x)) ∂liftLaw.prod selectorIntervalHaar := by
  have m₁ : Measurable (fun x => density R x * f x) := (dcρ R).measurable.mul mf
  have m₂ : Measurable (fun x => density R (enc x) * f (enc x)) := m₁.comp enc_m
  rw [η, integral_map enc_m.aemeasurable m₁.aestronglyMeasurable, ← projectPt_law.map_eq,
    integral_map projectPt_law.measurable.aemeasurable m₂.aestronglyMeasurable]
  simp only [density, de, R.lift_rho]

theorem marginal (a : Realizes R m K T) (g : LiftedPathTorus p → ℝ) (mg : Measurable g) :
    (∫ x, g ((model R a).ξ x).1 ∂((model R a).P : Measure (World ι))) =
      ∫ q, density R q * g q ∂η := by
  rw [integrate R g mg]
  exact a.initial (g ∘ enc) (mg.comp enc_m)

end Selector.Common.Restart.Actual

end C201.AppendixB
