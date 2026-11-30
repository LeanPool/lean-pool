/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Order.IntermediateValue

/-! A connected regular level curve is injective in its height coordinate.
This is the Rolle-theorem argument used for the source's interior Chebyshev bands,
§2.1, lines 179–193. DAG node `G04B_ConnectedRegularFiber`. -/

@[expose] public section

namespace Hilbert16
open Set

/-- If a connected planar set satisfies `f(x) = g(y)` and `f'` never vanishes
at its abscissas, its height coordinate is injective. Indeed equal heights give
equal f values. Distinct abscissas would give a zero derivative between them by
Rolle's theorem, and connectedness supplies a point of the set at that abscissa.
Source: Rolle's theorem, applied to the branch argument in §2.1, lines 179–193. -/
theorem injOn_snd_of_regular_level {S : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    (hS : IsPreconnected S) (hf : Continuous f)
    (hlevel : ∀ p ∈ S, f p.1 = g p.2)
    (hreg : ∀ p ∈ S, deriv f p.1 ≠ 0) : InjOn Prod.snd S := by
  have hnotlt (p : ℝ × ℝ) (hp : p ∈ S) (r : ℝ × ℝ) (hr : r ∈ S)
      (hy : p.2 = r.2) : ¬ p.1 < r.1 := by
    intro hlt
    have heq : f p.1 = f r.1 := by rw [hlevel p hp, hlevel r hr, hy]
    obtain ⟨x, hx, hxzero⟩ := exists_deriv_eq_zero hlt hf.continuousOn heq
    obtain ⟨z, hz, hzx⟩ := hS.intermediate_value hp hr continuous_fst.continuousOn
      (Ioo_subset_Icc_self hx)
    exact hreg z hz (hzx.symm ▸ hxzero)
  intro p hp r hr hy
  exact Prod.ext (le_antisymm (le_of_not_gt (hnotlt r hr p hp hy.symm))
    (le_of_not_gt (hnotlt p hp r hr hy))) hy

end Hilbert16
