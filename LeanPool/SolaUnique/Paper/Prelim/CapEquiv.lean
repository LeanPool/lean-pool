/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Paper.Prelim.Capacity.Relative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.PolarMaps
import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.RelativeBound
import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.SmallSmoothCutoff
import LeanPool.SolaUnique.Paper.Prelim.Charts

/-!
# Capacities (`lem:cap-equiv`)

The standing assumptions on `Ω`
are hypotheses of (cap2) only. (cap1) has the form of
`lem_cap_equiv.polar_maps`: a bi-Lipschitz homeomorphism between open subsets of `ℝⁿ` is an
`OpenPartialHomeomorph` with `LipPair`, and polar sets are carried to polar sets in both
directions. (cap2) compares the relative capacity
`relativeCapacity` (the source's `cap_{closure Ω}`) with `capacity`; its constant
is chosen after `Ω` and `p` and before `E`. (cap3) has the form of
`lem_cap_equiv.small_smooth_cutoff`; "`ψ = 1` in a neighborhood of `K`" is an open set containing
`K` on which `ψ = 1`, and the norm is that of a Sobolev class whose value is `ψ`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal

namespace PLaplace.Paper

universe u

/-- `lem:cap-equiv`: (cap1) monotonicity, countable subadditivity, the
Lebesgue outer-measure bound and bi-Lipschitz invariance of polar sets; (cap2) equivalence of the
relative and the whole-space capacity on subsets of `closure Ω`; (cap3) small smooth cutoffs of
compact polar sets. -/
theorem lem_cap_equiv {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    -- (cap1)
    (Monotone (capacity (n := n) p) ∧
      (∀ (ι : Type u) [Countable ι] (E : ι → Set (Fin n → ℝ)),
        capacity p (⋃ i, E i) ≤ ∑' i, capacity p (E i)) ∧
      (∀ E : Set (Fin n → ℝ), volume E ≤ capacity p E) ∧
      ∀ (Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (L₁ L₂ : ℝ≥0),
        LipPair Ψ L₁ L₂ →
        (∀ E ⊆ Ψ.target, IsPolar p E → IsPolar p (Ψ.source ∩ Ψ ⁻¹' E)) ∧
        (∀ E ⊆ Ψ.source, IsPolar p E → IsPolar p (Ψ '' E))) ∧
    -- (cap2)
    (∀ (Ω : Opens (Fin n → ℝ))
        (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
        (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
        (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))),
      ∃ c : ℝ, 0 < c ∧
        ∀ (E : Set (Fin n → ℝ)) (hE : E ⊆ closure (Ω : Set (Fin n → ℝ))),
          relativeCapacity Ω hΩb hΩc hΩL p hp hpn E hE ≤ capacity p E ∧
          capacity p E ≤ ENNReal.ofReal c * relativeCapacity Ω hΩb hΩc hΩL p hp hpn E hE) ∧
    -- (cap3)
    (∀ {K : Set (Fin n → ℝ)}, IsCompact K → IsPolar p K →
      ∀ {O : Set (Fin n → ℝ)}, IsOpen O → K ⊆ O →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
          (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
          (∃ G : Set (Fin n → ℝ), IsOpen G ∧ K ⊆ G ∧ Set.EqOn ψ (fun _ => 1) G) ∧
          ∃ v : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
            v.value =ᵐ[volume] ψ ∧ ‖v‖ ≤ ε) := by
  refine ⟨lem_cap_equiv.polar_maps.{u} hp hpn, ?_, lem_cap_equiv.small_smooth_cutoff hp hpn⟩
  have hn : 0 < n := by exact_mod_cast (show 0 < p by linarith).trans hpn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ k =>
      intro Ω hΩb hΩc hΩL
      obtain ⟨m, Ψ, hcov, hchart⟩ := eq_charts Ω hΩb hΩc hΩL
      exact lem_cap_equiv.relative_bound Ω hΩb hΩc hΩL hp hpn Ψ hcov hchart

end PLaplace.Paper

end
