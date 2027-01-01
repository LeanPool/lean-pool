/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Order.LiminfLimsup
public import LeanPool.SolaUnique.Paper.Conditional.Prelim.Strict.CompactUpperBound
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague

/-!
# Compact masses under positive vague convergence (`lem:strict#compact-upper-bound`)

The statement `lem:strict#compact-upper-bound`, proved from
`PLaplace.Paper.lem_strict.compact_upper_bound_of_inputs` and the library result
`PLaplace.Radon.compact_limsup_of_vague`.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `lem:strict#compact-upper-bound`: positive vague convergence on an
open `Q` gives `limsup_j λ_j(K) ≤ λ(K)` for every compact `K ⊂ Q`. -/
theorem lem_strict.compact_upper_bound {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (μs : ℕ → Measure Q) [∀ j, IsLocallyFiniteMeasure (μs j)]
    (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    (hconv : ∀ φ : C_c(Q, ℝ),
      Tendsto (fun j => ∫ x, φ x ∂(μs j)) atTop (𝓝 (∫ x, φ x ∂μ)))
    (K : Set Q) (hK : IsCompact K) :
    atTop.limsup (fun j => μs j K) ≤ μ K := by
  exact lem_strict.compact_upper_bound_of_inputs PLaplace.Radon.compact_limsup_of_vague Q μs μ
    hconv K hK

end PLaplace.Paper

end
