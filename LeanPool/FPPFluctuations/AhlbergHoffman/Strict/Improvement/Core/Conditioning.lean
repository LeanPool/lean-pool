/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Conditioning on the inputs located in a region, by product integration

Source: Part V, Section 4.2. Primitive inputs are located at their spatial positions: an edge weight
(physical or a
label's private copy) at the edge midpoint, a private coordinate at its field location (microscopic
coordinates). For a
region `I`, `E[F | 𝓕_I]` is the product integral of `F` over all coordinates located outside `I`
(`condMean`), and `𝓒_I F = E[F | 𝓕_I] - E F` (`centeredCond`). The same definition is used for the
box
conditional means of Section 7 (Part V, Section 7.1: "define the conditional mean by the product
integral over all unobserved
coordinates").
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {U : PrivateField} {Λ : Type}

/-- The world agreeing with `x` at every input located in `I` and with `y` at every other input. -/
noncomputable def mergeWorld (I : Set Plane) (x y : World U Λ) : World U Λ := by
  classical
  exact (fun e => if edgeMidpoint e ∈ I then x.1 e else y.1 e,
    fun ℓ => (fun i => if U.location i ∈ I then (x.2 ℓ).1 i else (y.2 ℓ).1 i,
      fun e => if edgeMidpoint e ∈ I then (x.2 ℓ).2 e else (y.2 ℓ).2 e))

/-- `E[F | 𝓕_I]` at `x`: the product integral over the inputs located outside `I` (Part V, Section
4.2).
-/
noncomputable def condMean (P : Measure Config) (I : Set Plane)
    (F : World U Λ → ℝ) (x : World U Λ) : ℝ :=
  letI := worldMeasurableSpace U Λ
  ∫ y, F (mergeWorld I x y) ∂(worldLaw P U Λ)

/-- `𝓒_I F = E[F | 𝓕_I] - E F` (Part V, Section 4.2). -/
noncomputable def centeredCond (P : Measure Config) (I : Set Plane)
    (F : World U Λ → ℝ) (x : World U Λ) : ℝ :=
  letI := worldMeasurableSpace U Λ
  condMean P I F x - ∫ y, F y ∂(worldLaw P U Λ)

end AhlbergHoffman.Strict.Improvement
