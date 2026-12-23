/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Functionals on `W^{1,p}_0(D)` represented by a measure on smooth tests

`RepresentsOnTests D p σ L`, the functional `L` on the frozen `zeroTraceSubspace D p` acts on
each smooth test `φ` compactly supported in `D` by `∫ φ dσ`. "`w` is the graph class of `φ`" is
written out exactly as in the generators of the frozen `zeroTraceSubspace`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace

/-- The functional `L` on `W^{1,p}_0(D)` acts on each smooth compactly supported test `φ` in `D` by
`∫ φ dσ`, for a locally finite positive measure `σ` on `D` (spec `RepresentsOnTests`). -/
def RepresentsOnTests {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (σ : Measure D) [IsLocallyFiniteMeasure σ]
    (L : zeroTraceSubspace D p →L[ℝ] ℝ) : Prop :=
  ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace D p),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (D : Set (Fin n → ℝ)) →
    (w : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ →
    (fun x => WithLp.ofLp ((w : SobolevSpace D p).grad x))
      =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
    L w = ∫ y, φ y ∂σ

end PLaplace

end
