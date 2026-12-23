/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.GoodRadii.PositiveDensity
public import LeanPool.SolaUnique.Paper.Excess.GoodRadii.PolarDensity
public import LeanPool.SolaUnique.Paper.Excess.GoodRadii.ScaleSelection
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup

/-!
# Densities and good radii (`lem:good-radii`)

Lemma `lem:good-radii`: for a finite
compactly supported measure `Ξ`, (i) the upper `n`-density of `Ξ` is positive `Ξ`-almost
everywhere, (ii) on a polar Borel set the upper `(n-1)`-density is infinite `Ξ`-almost everywhere,
and (iii) where the upper `γ`-density is infinite, arbitrarily small radii satisfy both
inequalities of (`eq:good-r`). The lemma is the conjunction of its three proved steps
`PLaplace.Paper.lem_good_radii.positive_density`, `PLaplace.Paper.lem_good_radii.polar_density`
and `PLaplace.Paper.lem_good_radii.scale_selection`, with the same carriers; nothing is re-proved.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:good-radii`: clauses (i)–(iii). -/
theorem lem_good_radii {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ]
    (hΞ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ Ξ Kᶜ = 0) :
    -- (i)
    (∀ᵐ x ∂Ξ, 0 < limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (-(n : ℝ))) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0)) ∧
    -- (ii)
    (∀ N : Set (Fin n → ℝ), MeasurableSet N → IsPolar p N →
      ∀ᵐ x ∂Ξ, x ∈ N → limsup (fun r : ℝ =>
        ENNReal.ofReal (r ^ (1 - (n : ℝ))) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) = ⊤) ∧
    -- (iii)
    ∀ (x : Fin n → ℝ) (γ : ℝ), 0 < γ →
      limsup (fun r : ℝ => ENNReal.ofReal (r ^ (-γ)) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) = ⊤ →
      ∀ K : ℝ, 1 ≤ K → ∀ r₀ : ℝ, 0 < r₀ → ∃ r ∈ Set.Ioo 0 r₀,
        ENNReal.ofReal (K * r ^ γ) ≤ Ξ {y | len (y - x) ≤ r} ∧
        Ξ {y | len (y - x) ≤ r} ≤ ENNReal.ofReal (2 * 32 ^ γ) * Ξ {y | len (y - x) ≤ r / 32} := by
  exact ⟨lem_good_radii.positive_density Ξ hΞ,
    fun N hNm hNp => lem_good_radii.polar_density p hp hpn Ξ hΞ N hNm hNp,
    fun x γ hγ hx => lem_good_radii.scale_selection Ξ hΞ x γ hγ hx⟩

end PLaplace.Paper

end
