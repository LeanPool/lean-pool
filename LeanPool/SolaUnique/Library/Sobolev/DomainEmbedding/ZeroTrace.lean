/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Zero-trace critical Sobolev and Poincaré inequalities on bounded Lipschitz domains

For a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, and `1 ≤ s < n`, every `u ∈ W^{1,s}_0(Ω)`
satisfies the critical Sobolev inequality `‖u‖_{L^{s*}(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`
`sobolev_zero_boundary_domain` and the Poincaré inequality `‖u‖_{Lˢ(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`
`poincare_zero_boundary_domain`, with a real constant `C > 0`.

The first is the zero-trace Sobolev inequality `sobolev_zero`, which holds on every open set, at
`D = Ω`. The second is the zero-trace Poincaré inequality `norm_le_grad_of_memW10_boundedOpen` on
the bounded `Ω` at exponent `s`; its constant `C: ℝ≥0` is replaced by the positive real `C + 1`.
The Lipschitz boundary is a standing hypothesis of the statements and is not used.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- Critical Sobolev on `W^{1,s}_0(Ω)` for a bounded Lipschitz domain, without connectedness:
`‖u‖_{L^{s*}(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`. -/
theorem sobolev_zero_boundary_domain {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ zeroTraceSubspace Ω s,
      eLpNorm (⇑u.value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have _ := hb
  have _ := hΩ
  obtain ⟨C, hC, h⟩ := sobolev_zero hn s hsn
  exact ⟨C, hC, fun u hu => (h Ω ⟨u, hu⟩).2⟩

/-- Poincaré on `W^{1,s}_0(Ω)` for a bounded Lipschitz domain, `1 ≤ s < n`:
`‖u‖_{Lˢ(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`. -/
theorem poincare_zero_boundary_domain {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ zeroTraceSubspace Ω s,
      eLpNorm (⇑u.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have _ := hΩ
  have _ := hsn
  obtain ⟨C, h⟩ := norm_le_grad_of_memW10_boundedOpen (by omega) s Ω hb
  refine ⟨(C : ℝ) + 1, by positivity, fun u hu => (h ⟨u, hu⟩).trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end PLaplace

end
