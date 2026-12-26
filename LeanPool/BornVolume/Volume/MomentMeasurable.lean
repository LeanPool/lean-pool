/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.MomentMap
public import LeanPool.BornVolume.LinearAlgebra.Projectivization.MeasureSpace

/-!
# Measurability of the moment map

`momentMap_measurable`: each coordinate of the moment map is measurable on `ℂℙ^(N-1)`.
-/

@[expose] public section

open MeasureTheory
open scoped LinearAlgebra.Projectivization

namespace BornVolume

variable {N : ℕ}

/-- **`momentMap · i` is measurable.** `momentMap` is defined via the
representative `rep`, but it is scale-invariant, so it descends from the
measurable function `v ↦ ‖vᵢ‖²/‖v‖²` on the nonzero subtype, by
`Projectivization.measurable_iff_measurable_comp_mk'`. -/
theorem momentMap_measurable (i : Fin N) :
    Measurable (fun p : CPN N => momentMap p i) := by
  borelize (EuclideanSpace ℂ (Fin N))
  rw [Projectivization.measurable_iff_measurable_comp_mk']
  have hcomp : (fun p : CPN N => momentMap p i) ∘ (Projectivization.mk' ℂ)
      = fun w : { v : EuclideanSpace ℂ (Fin N) // v ≠ 0 } =>
          ‖(w : EuclideanSpace ℂ (Fin N)) i‖ ^ 2 / ‖(w : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
    funext w
    change momentMap (Projectivization.mk ℂ (w : EuclideanSpace ℂ (Fin N)) w.property) i = _
    rw [momentMap_mk]
  rw [hcomp]
  refine Measurable.div ?_ ?_
  · exact (((EuclideanSpace.proj i).continuous.comp continuous_subtypeVal).norm.pow 2).measurable
  · exact (continuous_subtypeVal.norm.pow 2).measurable

end BornVolume
