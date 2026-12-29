/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.RebaseRecord
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift

/-! # Measurable translations of the actual roads

The nominal clock
and its integer normalization are retained by physical translation.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P1

/-- Translate each lattice position of a parametrized road while keeping its clock. -/
def translateRoad (R : ParametrizedWalk) (z : ℤ × ℤ) : ParametrizedWalk :=
  ⟨((fun i => R.val.1 i + z), R.val.2),
    (fun i => (Bridge.shiftIso z).map_rel_iff.mpr (R.property.1 i)), R.property.2⟩

theorem translateRoad_clock (R : ParametrizedWalk) (z : ℤ × ℤ) (u : ℝ) :
    (translateRoad R z).val.2 u = R.val.2 u := rfl

theorem measurable_road_rule_iff {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ParametrizedWalk) : Measurable f ↔ Measurable (fun ω => (f ω).val) :=
  ⟨fun h => measurable_subtypeVal.comp h, fun h => h.subtype_mk⟩

theorem measurable_translateRoad :
    Measurable (fun x : ParametrizedWalk × (ℤ × ℤ) => translateRoad x.1 x.2) := by
  apply (measurable_road_rule_iff _).mpr
  have hv : Measurable (fun x : ParametrizedWalk × (ℤ × ℤ) => fun i : ℤ => x.1.val.1 i + x.2) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp ((measurable_fst.comp measurable_subtypeVal).comp
        measurable_fst)).add measurable_snd
  exact hv.prodMk (measurable_clock.comp measurable_fst)

theorem translateRoad_zero (R : ParametrizedWalk) : translateRoad R 0 = R := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact add_zero _
  · rfl

theorem translateRoad_add (R : ParametrizedWalk) (z w : ℤ × ℤ) :
    translateRoad (translateRoad R z) w = translateRoad R (z + w) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact add_assoc _ _ _
  · rfl

theorem cutParameter_translate (R : ParametrizedWalk) (z : ℤ × ℤ) (a : ℝ) :
    cutParameter (translateRoad R z) a = cutParameter R a := by
  simpa only [Int.cast_zero, add_zero] using cutParameter_rebase (translateRoad R z) R 0 0
    (by intro u; simp only [translateRoad, Int.cast_zero, add_zero]) a

theorem walkPoint_translate (R : ParametrizedWalk) (z : ℤ × ℤ) (u : ℝ) :
    walkPoint (translateRoad R z) u = walkPoint R u + toPlane z := by
  simpa only [Int.cast_zero, add_zero] using walkPoint_rebase (translateRoad R z) R 0 z
    (by intro i; simp only [translateRoad, add_zero]) u

theorem roadRecord_translate (R : ParametrizedWalk) (z : ℤ × ℤ) (a b : ℝ) (hab : a ≤ b) :
    roadRecord (translateRoad R z) a b hab =
      (((roadRecord R a b hab).1.1 + toPlane z, (roadRecord R a b hab).1.2 + toPlane z),
        (roadRecord R a b hab).2.map (translateEntry z 0)) := by
  simpa only [add_zero] using roadRecord_rebase (translateRoad R z) R 0 z 0
    (by intro i; simp only [translateRoad, add_zero])
    (by intro u; simp only [translateRoad, Int.cast_zero, add_zero]) a b hab

end AhlbergHoffman.Strict.R415.P1
