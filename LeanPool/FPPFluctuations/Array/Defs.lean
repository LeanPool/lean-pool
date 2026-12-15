/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Geometry
public import Mathlib.Probability.ProductMeasure

/-!
# Array presentations of a planar noise model

Source: proof of Proposition `shift`, `paper/growth.tex` l.132–138 (exploration by whole unit
squares; the white-noise
and Poisson arrays). `SquareArray N` presents a planar noise model as a glued i.i.d. array of unit
cells: the law of the
noise is the image of the product law under a gluing map that is local and translation covariant. It
is the only
noise-specific input of the development; it is constructed (never assumed) for the canonical
white-noise and Poisson
models.
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set

namespace FPPFluctuations.Array

universe u

/-- The half-open unit cell `[i₁, i₁ + 1) × [i₂, i₂ + 1)`. -/
def cell (i : ℤ × ℤ) : Set (Pt 1) :=
  {x | Pt.lon x ∈ Ico (i.1 : ℝ) (i.1 + 1) ∧ Pt.tr x 0 ∈ Ico (i.2 : ℝ) (i.2 + 1)}

/-- Translation by a lattice vector, a proper rigid motion. -/
def latticeShift (v : ℤ × ℤ) : Pt 1 ≃ᵃⁱ[ℝ] Pt 1 :=
  AffineIsometryEquiv.constVAdd ℝ (Pt 1) (Pt.mk (v.1 : ℝ) (EuclideanSpace.single 0 (v.2 : ℝ)))

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- An array presentation of a planar noise model: the law of the noise is the image of an
i.i.d. array of cell contents under a gluing map which is local (cells whose `1/4`-thickening
misses `U` do not affect the information in `U`) and translation covariant. -/
structure SquareArray (N : NoiseModel.{u} 1) where
  /-- The coordinate space of one cell. -/
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  [sbΞ : StandardBorelSpace Ξ]
  /-- The law of one cell. -/
  ν : Measure Ξ
  [probν : IsProbabilityMeasure ν]
  /-- The gluing map. -/
  glue : (ℤ × ℤ → Ξ) → N.Ω
  measurable_glue : Measurable glue
  map_glue : (Measure.infinitePi fun _ : ℤ × ℤ => ν).map glue = N.P
  /-- A full-measure set of good cell contents (white noise: the summability set). -/
  goodCell : Set Ξ
  measurableSet_goodCell : MeasurableSet goodCell
  ae_goodCell : ν goodCellᶜ = 0
  /-- Locality: no set of `info U` separates two good arrays that agree on the cells whose
  `1/4`-thickening meets `U`. -/
  insep : ∀ ξ ξ' : ℤ × ℤ → Ξ, (∀ i, ξ i ∈ goodCell) → (∀ i, ξ' i ∈ goodCell) →
    ∀ U : Set (Pt 1), IsOpen U →
      (∀ i, (Metric.cthickening (1 / 4) (cell i) ∩ U).Nonempty → ξ i = ξ' i) →
        ∀ E : Set N.Ω, MeasurableSet[N.info U] E → (glue ξ ∈ E ↔ glue ξ' ∈ E)
  /-- Covariance: shifting the array by `v` moves the glued noise by `v`. -/
  glue_shift : ∀ (v : ℤ × ℤ) (ξ : ℤ × ℤ → Ξ), (∀ i, ξ i ∈ goodCell) →
    glue (fun i => ξ (i - v)) = N.act (latticeShift v) (glue ξ)

attribute [instance] SquareArray.mΞ SquareArray.sbΞ SquareArray.probν

end FPPFluctuations.Array
