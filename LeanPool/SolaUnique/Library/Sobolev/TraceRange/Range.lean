/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Gagliardo
public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The range of the boundary trace

On a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, and for `1 < p < ∞`, a boundary class
`b ∈ Lᵖ(σ)` lies in the range of the trace operator `T: W^{1,p}(Ω) → Lᵖ(σ)` iff its surface
Slobodeckij integral of order `1 - 1/p` is finite (`PLaplace.mem_range_trace_iff_slobo`).
The forward direction is `PLaplace.slobo_lt_top_of_mem_range_trace` applied at a preimage, and
the reverse direction is `PLaplace.mem_range_trace_of_slobo_lt_top`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `1 < p < ∞`, a boundary class `b ∈ Lᵖ(σ)` is the trace of some `G ∈ W^{1,p}(Ω)` iff its
surface Slobodeckij integral of order `1 - 1/p` is finite. -/
theorem mem_range_trace_iff_slobo {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ p T) (b : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω)) :
    b ∈ Set.range T ↔
      (∫⁻ x, ∫⁻ y, (if x = y then 0 else
        ENNReal.ofReal (|b x - b y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1))))
          ∂(surfaceMeasure Ω) ∂(surfaceMeasure Ω)) < ⊤ := by
  constructor
  · rintro ⟨G, rfl⟩
    exact slobo_lt_top_of_mem_range_trace hn Ω hb hΩ p hp T hT G
  · intro h
    exact mem_range_trace_of_slobo_lt_top hn Ω hb hΩ p hp T hT b h

end PLaplace

end
