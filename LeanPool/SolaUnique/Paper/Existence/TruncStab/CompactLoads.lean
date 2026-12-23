/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import LeanPool.SolaUnique.Paper.Conditional.Existence.TruncStab.CompactLoads
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence

/-!
# Uniform evaluation by compact loads (`lem:trunc-stab#compact-loads`)

The statement `lem:trunc-stab#compact-loads`, proved from
`PLaplace.Paper.lem_trunc_stab.compact_loads_of_inputs` and the library results
`PLaplace.completeSpace_w1p`, `PLaplace.reflexive_w1p` and
`PLaplace.exists_weakly_convergent_subseq`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:trunc-stab#compact-loads`: loads from a compact subset of
`(W^{1,p}(Ω))'`, evaluated on a bounded sequence tending to `0` in `L^p`, tend to `0`. -/
theorem lem_trunc_stab.compact_loads {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (𝒦 : Set (StrongDual ℝ (SobolevSpace Ω p))) (h𝒦 : IsCompact 𝒦)
    (w : ℕ → SobolevSpace Ω p) (hwb : ∃ M : ℝ, ∀ m, ‖w m‖ ≤ M)
    (hw0 : Tendsto (fun m => ‖(w m).value‖) atTop (𝓝 0))
    (G : ℕ → StrongDual ℝ (SobolevSpace Ω p)) (hG : ∀ m, G m ∈ 𝒦) :
    Tendsto (fun m => G m (w m)) atTop (𝓝 0) := by
  exact lem_trunc_stab.compact_loads_of_inputs PLaplace.completeSpace_w1p PLaplace.reflexive_w1p
    PLaplace.exists_weakly_convergent_subseq Ω hΩb hΩc hΩL p hp hpn 𝒦 h𝒦 w hwb hw0 G hG

end PLaplace.Paper

end
