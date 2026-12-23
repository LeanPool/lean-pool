/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Measurability of the Wolff potential

For `p > 1`, an s-finite measure `m` on `ℝⁿ` and a real cutoff `s`, the Wolff potential
`x ↦ wolff p hp m x s` is Borel measurable (`PLaplace.measurable_wolff`). The ball mass
`(x, t) ↦ m {y | len (y - x) < t}` is jointly measurable, since the incidence set
`{((x, t), y) | len (y - x) < t}` is open (`len` is continuous); the integrand is then jointly
measurable in `(x, t)`, and the integral over `t` against the restriction of Lebesgue measure to
`Set.Ioo 0 s` (empty when `s ≤ 0`) is measurable in `x` by `Measurable.lintegral_prod_right'`.
-/

public section

section WI1_helpers

open MeasureTheory

namespace PLaplace

/-- The mass of the open ball `{y | len (y - x) < t}` is jointly measurable in `(x, t)`. -/
theorem WI1_measurable_ball_mass {n : ℕ} (m : Measure (Fin n → ℝ)) [SFinite m] :
    Measurable (fun q : (Fin n → ℝ) × ℝ => m {y | len (y - q.1) < q.2}) := by
  have hS : MeasurableSet {r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) | len (r.2 - r.1.1) < r.1.2} :=
    measurableSet_lt (PLaplace.continuous_len.comp (by fun_prop)).measurable
      (by fun_prop : Continuous fun r : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) => r.1.2).measurable
  exact measurable_measure_prodMk_left hS

end PLaplace

end WI1_helpers

open MeasureTheory

namespace PLaplace

/-- For `p > 1`, an s-finite measure `m` on `ℝⁿ` and a real cutoff `s`, the Wolff potential
`x ↦ W^m(x, s)` is Borel measurable. -/
theorem measurable_wolff {n : ℕ} (p : ℝ) (hp : 1 < p) (m : Measure (Fin n → ℝ)) [SFinite m]
    (s : ℝ) : Measurable (fun x => wolff p hp m x s) := by
  have hf : Measurable (fun q : (Fin n → ℝ) × ℝ =>
      ((m {y | len (y - q.1) < q.2} / ENNReal.ofReal q.2 ^ ((n : ℝ) - p)) ^
        (1 / (p - 1))) / ENNReal.ofReal q.2) := by
    have hball := WI1_measurable_ball_mass m
    have hof : Measurable (fun q : (Fin n → ℝ) × ℝ => ENNReal.ofReal q.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    exact ((hball.div (hof.pow_const _)).pow_const _).div hof
  exact hf.lintegral_prod_right' (ν := volume.restrict (Set.Ioo 0 s))

end PLaplace

end
