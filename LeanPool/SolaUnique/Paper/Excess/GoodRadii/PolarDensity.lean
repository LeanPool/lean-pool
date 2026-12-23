/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup
public import LeanPool.SolaUnique.Paper.Conditional.Excess.GoodRadii.PolarDensity
public import LeanPool.SolaUnique.Library.Capacity.Hausdorff.Polar
public import LeanPool.SolaUnique.Library.Capacity.Hausdorff.Cover

/-!
# Infinite upper `(n-1)`-density on polar sets (`lem:good-radii#polar-density`)

The statement `lem:good-radii#polar-density`, proved from
`PLaplace.Paper.lem_good_radii.polar_density_of_inputs` and the library results
`PLaplace.Capacity.hausdorff_zero_of_polar` and
`PLaplace.Capacity.exists_fine_cover_of_hausdorff_zero`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:good-radii#polar-density`: on a polar Borel set, the upper
`(n-1)`-density is infinite `Ξ`-almost everywhere. -/
theorem lem_good_radii.polar_density {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ]
    (hΞ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ Ξ Kᶜ = 0)
    (N : Set (Fin n → ℝ)) (hNm : MeasurableSet N) (hNp : IsPolar p N) :
    ∀ᵐ x ∂Ξ, x ∈ N → limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (1 - (n : ℝ))) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) = ⊤ := by
  exact lem_good_radii.polar_density_of_inputs PLaplace.Capacity.hausdorff_zero_of_polar
    PLaplace.Capacity.exists_fine_cover_of_hausdorff_zero p hp hpn Ξ hΞ N hNm hNp

end PLaplace.Paper

end
