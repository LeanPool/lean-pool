/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Reduced strip costs

The supporting form is evaluated in increasing column order, including for a
crossing traced backward. The extended-real cost retains inaccessible endpoints
at width one. These definitions implement regularity.tex, lines 176–188.
-/

public section

open MeasureTheory CurvatureVariance
open scoped NNReal ENNReal

namespace FPPLattice

/-- The signed transverse displacement from the reference slope. -/
@[expose] def regTransverse (t : ℝ) (x y : Vertex 1) : ℝ :=
  (y.2 0 : ℝ) - (x.2 0 : ℝ) - t * ((y.1 : ℝ) - (x.1 : ℝ))

/-- The linear form for a slope t and supporting slope b. -/
@[expose] noncomputable def regLinear (μ : PtNorm 1) (t b : ℝ) (x y : Vertex 1) : ℝ :=
  scLinear μ t b (y - x)

/-- Offset from the line of intercept h. -/
@[expose] def regOffset (t h : ℝ) (a x : ℤ) : ℝ :=
  (x : ℝ) - t * (a : ℝ) - h

/-- One-sided tangent remainder. -/
@[expose] noncomputable def regTangent (μ : PtNorm 1) (t b u : ℝ) : ℝ :=
  slopeCost μ (t + u) - slopeCost μ t - b * u

/-- Reduced strip time in traversal order, always charging the supporting form in forward order. -/
@[expose] noncomputable def regStripCost (μ : PtNorm 1) (t b : ℝ)
    (a a' : ℤ) (x y : ℤ) (ω : Config 1) : EReal :=
  (stripTime (min a a') (max a a') ω (vtx a x) (vtx a' y) : EReal) -
    ((if a ≤ a' then regLinear μ t b (vtx a x) (vtx a' y)
      else regLinear μ t b (vtx a' y) (vtx a x)) : EReal)

/-- Free terminal height with a specified initial site and traversal order. -/
@[expose] noncomputable def regFlat (μ : PtNorm 1) (t b : ℝ)
    (a a' x : ℤ) (ω : Config 1) : EReal :=
  ⨅ y : ℤ, regStripCost μ t b a a' x y ω

theorem regStripCost_measurable (μ : PtNorm 1) (t b : ℝ) (a a' x y : ℤ) :
    Measurable (regStripCost μ t b a a' x y) :=
  (measurable_stripTime _ _ _ _).coe_ereal_ennreal.add_const (-_)

theorem regFlat_measurable (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) :
    Measurable (regFlat μ t b a a' x) :=
  Measurable.iInf fun y => regStripCost_measurable μ t b a a' x y

theorem exists_regStripCost_measurable_eq_comp (μ : PtNorm 1) (t b : ℝ) (a a' x y : ℤ) :
    ∃ f : (stripEdgeSet (min a a') (max a a') → ℝ≥0) → EReal, Measurable f ∧
      ∀ ω, regStripCost μ t b a a' x y ω = f (stripRestrict (min a a') (max a a') ω) := by
  obtain ⟨f, hf, heq⟩ := exists_measurable_stripTime_eq_comp (min a a') (max a a')
    (vtx a x) (vtx a' y)
  let c := if a ≤ a' then regLinear μ t b (vtx a x) (vtx a' y)
    else regLinear μ t b (vtx a' y) (vtx a x)
  refine ⟨fun s => (f s : EReal) - (c : EReal), hf.coe_ereal_ennreal.add_const (-_),
    fun ω => ?_⟩
  unfold regStripCost
  rw [heq]
  by_cases h : a ≤ a'
  · simp only [c, ite_eq_left h]
  · simp only [c, ite_eq_right h]

end FPPLattice
