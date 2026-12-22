/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! # Partial differentiation of a smooth family parametrized by a manifold -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E F H J Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {I : ModelWithCorners ℝ J H} [TopologicalSpace Y] [ChartedSpace H Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → Y → F} {x : E} {y : Y}

theorem smooth_partial [IsManifold I ∞ Y]
    (a : ContMDiffAt (𝓘(ℝ, E).prod I) 𝓘(ℝ, F) ∞ f.uncurry (x, y)) :
    ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,E →L[ℝ] F) ∞
      (fun q => fderiv ℝ (fun z => f z q.2) q.1) (x,y) := by
  let g : E × Y → E → F := fun q z => f z q.2
  have b : ContMDiffAt ((𝓘(ℝ,E).prod I).prod 𝓘(ℝ,E)) 𝓘(ℝ,F) ∞ g.uncurry ((x,y),x) :=
    a.comp ((x,y),x) (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have l : ContMDiffAt (𝓘(ℝ,E).prod I) 𝓘(ℝ,E) ∞ Prod.fst (x,y) := contMDiffAt_fst
  have h := b.mfderiv g Prod.fst l (by simp)
  erw [inTangentCoordinates_model_space] at h
  simp_rw [mfderiv_eq_fderiv] at h
  exact h

end
end LiYau
