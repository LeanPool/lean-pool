/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.PiSystem

/-! # Airy top row CDF cylinders -/

@[expose] public section

namespace PathLaws

open Set

/-- Finite upper-threshold cylinders on real continuous curves, the generating
family used for the stationarity and ergodicity input in DOV Proposition P:uniq-sheet.
This elementary generating-family argument is formalized from the checked
Open Math OS draft `airy-top-row-cdf-cylinders/Repaired2.lean`; it is not a
claim that DOV prints this argument or that Airy mixing already follows. -/
def continuousCurveUpperCylinders : Set (Set C(ℝ, ℝ)) :=
  piiUnionInter (fun t : ℝ =>
    range (fun a : ℝ => (fun f : C(ℝ, ℝ) => f t) ⁻¹' Iic a)) univ

/-- The finite upper-threshold cylinders form a pi-system, the first step in
the generating-family input for DOV Proposition P:uniq-sheet. Source: the checked
Open Math OS draft `airy-top-row-cdf-cylinders/Repaired2.lean`. -/
theorem continuousCurveUpperCylinders_isPiSystem :
    IsPiSystem continuousCurveUpperCylinders := by
  unfold continuousCurveUpperCylinders
  apply isPiSystem_piiUnionInter
  intro t
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  -- At the fixed time, intersecting upper half-lines takes the smaller threshold.
  refine ⟨min a b, ?_⟩
  ext f
  simp

/-- Finite upper-threshold cylinders generate the Borel sigma algebra on real
continuous curves: finite intersections, the scalar upper half-line generator,
and Borel generation by evaluations. This supplies the generating-family step
for the stationarity and ergodicity input in DOV Proposition P:uniq-sheet; it
does not assert that Airy mixing already follows. Source: checked Open Math OS
draft `airy-top-row-cdf-cylinders/Repaired2.lean`. -/
theorem continuousCurveUpperCylinders_generate :
    (inferInstance : MeasurableSpace C(ℝ, ℝ)) =
      MeasurableSpace.generateFrom continuousCurveUpperCylinders := by
  let S : ℝ → Set (Set C(ℝ, ℝ)) := fun t =>
    range (fun a : ℝ => (fun f : C(ℝ, ℝ) => f t) ⁻¹' Iic a)
  have hS (t : ℝ) :
      MeasurableSpace.generateFrom (S t) =
        MeasurableSpace.comap (fun f : C(ℝ, ℝ) => f t)
          (inferInstance : MeasurableSpace ℝ) := by
    -- Pulling back the scalar upper half-line generator gives the single-time evaluation field.
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic,
      MeasurableSpace.comap_generateFrom]
    congr 1
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Iic a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  change _ = MeasurableSpace.generateFrom (piiUnionInter S univ)
  apply le_antisymm
  · -- Singleton cylinders generate each evaluation field, hence also their supremum.
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← hS t]
    exact le_generateFrom_piiUnionInter (π := S) univ (mem_univ t)
  · -- Each evaluation field lies in path Borel, which is closed under finite intersections.
    apply generateFrom_piiUnionInter_le
    intro t
    rw [hS t, ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    exact le_iSup
      (fun t : ℝ => MeasurableSpace.comap (fun f : C(ℝ, ℝ) => f t)
        (inferInstance : MeasurableSpace ℝ)) t

end PathLaws
