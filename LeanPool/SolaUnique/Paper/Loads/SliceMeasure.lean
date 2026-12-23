/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Slice measures (`eq:slice-measure`)

Subsection "Slice
measures": "With `t ∈ ℝ` and `φ₀ ∈ C_c^∞(Ω)` we define the slice measure
`γ_{t,φ₀} := φ₀ ℋ^{n-1} ⌞ (Ω ∩ {x₁ = t})`, which is a finite signed measure with compact support
in `Ω`."

* `x₁` is the coordinate `0: Fin n` (so `n ≠ 0`, `[NeZero n]`; the standing assumption gives
  `n > 2`).
* `ℋ^{n-1}` is Mathlib's `(n-1)`-dimensional Hausdorff measure `μH[n - 1]` of the coordinate space
  `Fin n → ℝ`. Its metric is the supremum metric, but on a coordinate hyperplane `{x₁ = t}` this
  measure is the Lebesgue measure of `ℝ^{n-1}` (the hyperplane is isometric to `Fin (n-1) → ℝ`,
  and Mathlib's `hausdorffMeasure_pi_real`), which is also the normalized Euclidean `ℋ^{n-1}` of
  the source on that hyperplane. The measure is used only on such hyperplanes. (Mathlib's
  Euclidean Hausdorff measure is unnormalized and would differ by a constant factor.)
* The signed measure `φ₀ ν` is `ν.withDensityᵥ φ₀` (Mathlib). `φ₀` is integrable for the
  restricted Hausdorff measure because it is continuous with compact support and the slice of a
  compact set has finite `ℋ^{n-1}` measure, so the integrability fallback of `withDensityᵥ` is
  never reached on the carrier fixed by the three hypotheses on `φ₀`, which do not enter the body.
* Measures on `Ω` are extended by zero to `Ω̄` (graph conventions), so the slice measure is a
  finite signed measure on the frozen carrier `↥(P.carrier Ω)` of either problem: the Hausdorff
  measure restricted to `Ω ∩ {x₁ = t}`, pulled back to the subtype (which contains `Ω`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `eq:slice-measure`: the slice measure `γ_{t,φ₀} = φ₀ ℋ^{n-1} ⌞ (Ω ∩ {x₁ = t})`
for `φ₀ ∈ C_c^∞(Ω)`, as a finite signed measure on the carrier `𝓜` of the problem `P`. -/
noncomputable def sliceMeasure {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (t : ℝ) (φ₀ : (Fin n → ℝ) → ℝ)
    (_hφ : ContDiff ℝ ∞ φ₀) (_hφc : HasCompactSupport φ₀)
    (_hφΩ : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))) : SignedMeasure ↥(P.carrier Ω) :=
  (((Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin n → ℝ)).restrict
      ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t})).comap Subtype.val).withDensityᵥ
    (fun x => φ₀ (x : Fin n → ℝ))

end PLaplace.Paper

end
