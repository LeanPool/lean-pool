/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Measurable
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Measurability of the Wolff potential of a subtype measure

For an s-finite positive measure `μ` on an open set `U ⊆ ℝⁿ`, the Wolff potential of its zero
extension `μ.map Subtype.val` is Borel measurable (`PLaplace.Testing.measurable_wolff`). The
pushforward of an s-finite measure is s-finite (the `SFinite` instance of `Measure.map`), so the
claim is `PLaplace.measurable_wolff` applied to `μ.map Subtype.val`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Testing

/-- For `1 < p < n`, `r > 0` and an s-finite positive measure `μ` on an open `U`, the Wolff
potential of its zero extension, `x ↦ W^μ(x, r)`, is Borel measurable. -/
theorem measurable_wolff {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (p r : ℝ)
    (μ : Measure U) [SFinite μ] (hp : 1 < p) (hpn : p < (n : ℝ)) (hr : 0 < r) :
    Measurable (fun x => PLaplace.wolff p hp (μ.map Subtype.val) x r) := by
  exact (fun _ _ => PLaplace.measurable_wolff p hp (μ.map Subtype.val) r) hpn hr

end PLaplace.Testing

end
