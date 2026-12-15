/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
import Mathlib.MeasureTheory.Order.Lattice

/-!
# Finite calibration potentials

A nonempty finite target set is explicit, so this definition never uses an empty maximum
convention.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Calibration

/-- The source potential `max_y (h(y)-T(x,y))` on an explicit finite target set. -/
def finitePotential (h : Plane →L[ℝ] ℝ) (V : Finset (ℤ × ℤ)) (hV : V.Nonempty)
    (ω : Config) (x : ℤ × ℤ) : ℝ :=
  V.sup' hV (fun y => h (toPlane y) - (passageTime ω x y : ℝ))

theorem measurable_finitePotential (h : Plane →L[ℝ] ℝ) (V : Finset (ℤ × ℤ))
    (hV : V.Nonempty) (x : ℤ × ℤ) :
    Measurable (fun ω => finitePotential h V hV ω x) := by
  have hm :=
    (Finset.measurable_sup' hV (f := fun y ω =>
      h (toPlane y) - (passageTime ω x y : ℝ)) fun y _ =>
        measurable_const.sub (Shape.measurable_passageTime_real x y))
  convert hm using 1
  funext ω
  exact (Finset.sup'_apply hV
    (fun y (ω : Config) => h (toPlane y) - (passageTime ω x y : ℝ)) ω).symm

theorem term_le_finitePotential (h : Plane →L[ℝ] ℝ) (V : Finset (ℤ × ℤ))
    (hV : V.Nonempty) (ω : Config) (x : ℤ × ℤ) {y : ℤ × ℤ} (hy : y ∈ V) :
    h (toPlane y) - (passageTime ω x y : ℝ) ≤ finitePotential h V hV ω x := by
  unfold finitePotential
  exact Finset.le_sup' (fun y => h (toPlane y) - (passageTime ω x y : ℝ)) hy

theorem finitePotential_le_add (h : Plane →L[ℝ] ℝ) (V : Finset (ℤ × ℤ))
    (hV : V.Nonempty) (ω : Config) (x y : ℤ × ℤ) :
    finitePotential h V hV ω y ≤ finitePotential h V hV ω x + (passageTime ω x y : ℝ) := by
  apply Finset.sup'_le
  intro z hz
  have ht : (passageTime ω x z : ℝ) ≤
      (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
    exact_mod_cast Shape.passageTime_triangle ω x y z
  have hp := term_le_finitePotential h V hV ω x hz
  linarith only [ht, hp]

/-- The finite-potential increments are dominated by the original metric. -/
theorem abs_finitePotential_sub_le (h : Plane →L[ℝ] ℝ) (V : Finset (ℤ × ℤ))
    (hV : V.Nonempty) (ω : Config) (x y : ℤ × ℤ) :
    |finitePotential h V hV ω y - finitePotential h V hV ω x| ≤
      (passageTime ω x y : ℝ) := by
  have hxy := finitePotential_le_add h V hV ω x y
  have hyx := finitePotential_le_add h V hV ω y x
  rw [Shape.passageTime_symm ω y x] at hyx
  exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩

/-- Integrability of a finite potential uses only the corresponding finite list
of integrable passage times. -/
theorem integrable_finitePotential {P : Measure Config} [IsProbabilityMeasure P]
    (h : Plane →L[ℝ] ℝ)
    (V : Finset (ℤ × ℤ)) (hV : V.Nonempty) (x : ℤ × ℤ)
    (hT : ∀ y ∈ V, Integrable (fun ω => (passageTime ω x y : ℝ)) P) :
    Integrable (fun ω => finitePotential h V hV ω x) P := by
  have hi : Integrable (fun ω => ∑ y ∈ V,
      |h (toPlane y) - (passageTime ω x y : ℝ)|) P :=
    integrable_finsetSum V fun y hy => ((integrable_const _).sub (hT y hy)).abs
  apply hi.mono' (measurable_finitePotential h V hV x).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_sup' hV
    (fun y => h (toPlane y) - (passageTime ω x y : ℝ))
  change |V.sup' hV _| ≤ _
  rw [heq]
  exact Finset.single_le_sum
    (f := fun y => |h (toPlane y) - (passageTime ω x y : ℝ)|)
    (fun y _ => abs_nonneg _) hy

end AhlbergHoffman.Strict.Calibration
