/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrictAux

/-!
# Restricting the labels of a world

Source: Part V, Section 4.2 ("All statements are on the common physical environment, and adjoining
auxiliary independent
coordinates preserves the required norms"), Part V, Section 4.2 (fresh transverse roads with fresh
private inputs), Part V, Section 7
(separate private arrays for the roads of a grid). Generic helper for
`markedGauge_increment_transverse`,
`markedGauge_increment` and `phasesLocality`: the proofs insert auxiliary roads with fresh labels,
i.e.
work in a world over a larger label set `Λ'`, and need that the world over `Λ` is the marginal.
Along an injection
`e : Λ → Λ'` the restriction `x ↦ (x.1, x.2 ∘ e)` pushes the law of the world over `Λ'` to the law
of the world over `Λ`
(product structure; a bijection `e` gives the invariance under relabeling). Since `copyWalk π c x`
reads only
`x.1` and `x.2 c.label`, every quantity of a copy with label `ℓ` in `Λ` is the quantity of the copy
with label `e ℓ` in
`Λ'` at the lifted world, so the statements for `Λ` follow from those for `Λ'`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The world law over a larger label set restricts to the world law over a smaller one (Part V,
Section 4.2).
-/
theorem worldLaw_map_restrict
    (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) {Λ Λ' : Type}
    (e : Λ → Λ') (he : Function.Injective e) :
    letI := worldMeasurableSpace U Λ
    letI := worldMeasurableSpace U Λ'
    (worldLaw P U Λ').map (fun x : World U Λ' => ((x.1, fun ℓ => x.2 (e ℓ)) : World U Λ)) =
      worldLaw P U Λ := by
  exact worldLaw_map_restrict_aux P U e he

end AhlbergHoffman.Strict.Improvement
