/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovToField
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumFiniteMetricReconstruction

/-!
# Coordinates of the A-K4 transport

The frozen coordinate change `r4upToDOV` sends the field space's point `(x, s, y, t)` to
the Dauvergne–Ortmann–Virág point `![x, y, s, t]`, which is `continuumMetricPoint x y s t`.
This file records that reading, the inverse coordinate change, and the homeomorphism
`R4up ≃ₜ DirectedLandscapeDomain`.
-/

public section

namespace KPZIdentification.Transport

open KPZDirectedLandscape PathLaws.DL PathLaws.DL.Draft

/-- `r4upToDOV` on a point written in the field space's coordinates. -/
@[simp] theorem r4upToDOV_mk (x s y t : ℝ) (h : s < t) :
    r4upToDOV ⟨(x, s, y, t), h⟩ = continuumMetricPoint x y s t h :=
  rfl

/-- `r4upToDOV` is `continuumMetricPoint` of the coordinates of the point. -/
theorem r4upToDOV_apply (p : R4up) :
    r4upToDOV p = continuumMetricPoint p.val.1 p.val.2.2.1 p.val.2.1 p.val.2.2.2 p.property :=
  rfl

/-- The inverse coordinate change, from DOV's `![x, y, s, t]` back to `(x, s, y, t)`. -/
@[expose] def dovToR4up : C(DirectedLandscapeDomain, R4up) where
  toFun u := ⟨(u.val 0, u.val 2, u.val 1, u.val 3), u.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h (i : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.val i :=
      (continuous_apply i).comp continuous_subtypeVal
    exact (h 0).prodMk ((h 2).prodMk ((h 1).prodMk (h 3)))

/-- The inverse coordinate change on a DOV point. -/
@[simp] theorem dovToR4up_continuumMetricPoint (x y s t : ℝ) (h : s < t) :
    dovToR4up (continuumMetricPoint x y s t h) = ⟨(x, s, y, t), h⟩ :=
  rfl

@[simp] theorem dovToR4up_r4upToDOV (p : R4up) : dovToR4up (r4upToDOV p) = p :=
  rfl

@[simp] theorem r4upToDOV_dovToR4up (u : DirectedLandscapeDomain) :
    r4upToDOV (dovToR4up u) = u := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

/-- Every DOV point is a `continuumMetricPoint`. -/
theorem eq_continuumMetricPoint (u : DirectedLandscapeDomain) :
    u = continuumMetricPoint (u.val 0) (u.val 1) (u.val 2) (u.val 3) u.property :=
  (r4upToDOV_dovToR4up u).symm

/-- The frozen coordinate change is a homeomorphism `R4up ≃ₜ DirectedLandscapeDomain`. -/
@[expose] def r4upHomeomorph : R4up ≃ₜ DirectedLandscapeDomain where
  toFun := r4upToDOV
  invFun := dovToR4up
  left_inv := dovToR4up_r4upToDOV
  right_inv := r4upToDOV_dovToR4up
  continuous_toFun := r4upToDOV.continuous
  continuous_invFun := dovToR4up.continuous

@[simp] theorem coe_r4upHomeomorph : ⇑r4upHomeomorph = r4upToDOV :=
  rfl

@[simp] theorem coe_r4upHomeomorph_symm : ⇑r4upHomeomorph.symm = dovToR4up :=
  rfl

theorem r4upToDOV_injective : Function.Injective r4upToDOV :=
  r4upHomeomorph.injective

theorem r4upToDOV_surjective : Function.Surjective r4upToDOV :=
  r4upHomeomorph.surjective

/-- `dovToField` reads a DOV landscape through the coordinate change. -/
theorem dovToField_apply (g : C(DirectedLandscapeDomain, ℝ)) (p : R4up) :
    dovToField g p = g (r4upToDOV p) :=
  rfl

/-- `dovToField g` at the field-space point `(x, s, y, t)` is `g` at DOV's `![x, y, s, t]`. -/
@[simp] theorem dovToField_mk (g : C(DirectedLandscapeDomain, ℝ)) (x s y t : ℝ) (h : s < t) :
    dovToField g ⟨(x, s, y, t), h⟩ = g (continuumMetricPoint x y s t h) :=
  rfl

/-- `dovToField` is precomposition with `r4upToDOV`. -/
theorem dovToField_eq_comp (g : C(DirectedLandscapeDomain, ℝ)) :
    dovToField g = g.comp r4upToDOV :=
  rfl

end KPZIdentification.Transport

end
