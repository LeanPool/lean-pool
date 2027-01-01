/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Definitions for differentiation in the height variable

Heights range over an open set `I: Opens ℝ`; a signed datum on `↥I` is the Jordan pair
`Radon.LocalSigned ↥I`.

* `heightVol I` is Lebesgue measure on the subtype `↥I` (the comap of `volume` by the inclusion);
  `band I a b` is the open height interval `(a, b)` as a subset of `↥I`.
* `HasHeightDensity I s θ`: `θ` is Borel and locally integrable on `↥I`, and the two Jordan parts
  are `θ⁺ dt` and `θ⁻ dt`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Radon

/-- Lebesgue measure on the open height set `I`, as a measure on the subtype `↥I`
(spec `heightVol`). -/
noncomputable def heightVol (I : TopologicalSpace.Opens ℝ) : Measure I :=
  Measure.comap (Subtype.val : I → ℝ) (volume : Measure ℝ)

/-- The open height interval `(a, b)`, as a subset of `↥I` (spec `band`). -/
def band (I : TopologicalSpace.Opens ℝ) (a b : ℝ) : Set I :=
  {t | a < (t : ℝ) ∧ (t : ℝ) < b}

/-- `θ` is a height density of the local signed datum `s` on `↥I`: `θ` is Borel and locally
integrable for `heightVol I`, and the Jordan parts of `s` are `θ⁺ dt` and `θ⁻ dt`
(spec `HasHeightDensity`). -/
def HasHeightDensity (I : TopologicalSpace.Opens ℝ) (s : LocalSigned I) (θ : I → ℝ) : Prop :=
  Measurable θ ∧ LocallyIntegrable θ (heightVol I) ∧
    s.pos = (heightVol I).withDensity (fun t => ENNReal.ofReal (θ t)) ∧
    s.neg = (heightVol I).withDensity (fun t => ENNReal.ofReal (-θ t))

end PLaplace.Radon

end
