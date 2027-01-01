/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.FlatEstimate
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.ChartEstimate
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.SmoothEstimate
import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo.ChartEstimate

/-!
# Fractional regularity of boundary traces

The trace of a Sobolev function has finite surface Slobodeckij integral.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `1 < p < ∞` the trace of every
`G ∈ W^{1,p}(Ω)` has finite surface Slobodeckij integral of order `1 - 1/p`. -/
theorem slobo_lt_top_of_mem_range_trace {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ p T) (G : SobolevSpace Ω p) :
    (∫⁻ x, ∫⁻ y, (if x = y then 0 else
      ENNReal.ofReal (|T G x - T G y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1))))
        ∂(surfaceMeasure Ω) ∂(surfaceMeasure Ω)) < ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact DT8_main (by omega) hn Ω hb hΩ p hp T hT G

end PLaplace
