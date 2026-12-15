/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.ThreeArms
import LeanPool.FPPFluctuations.Planar.ThreeArmsLattice

/-!
# The planar three-arms obstruction

There are no three pairwise disjoint path-connected sets in a closed disk, each touching the
bounding circle, avoiding two disjoint open disks inside it and touching both of their closures.
This is the non-planarity of `K₃,₃` used in Lemma `top` of `paper/growth.tex` (lines 151–174):
the continuum statement `not_three_arms_of_lattice` applied to the lattice statement
`latticeNoThreeArms`.
-/

@[expose] public section

namespace FPPFluctuations.Planar

/-- No three disjoint arms (non-planarity of `K₃,₃`), unconditional form. -/
theorem not_three_arms {c p q : IsotropicVariance.Pt 1} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hpq : Disjoint (Metric.closedBall p r₁) (Metric.closedBall q r₂))
    (hp : Metric.closedBall p r₁ ⊆ Metric.ball c R) (hq : Metric.closedBall q r₂ ⊆ Metric.ball c R)
    {K : Fin 3 → Set (IsotropicVariance.Pt 1)} (hK : ∀ i, IsPathConnected (K i))
    (hKK : Pairwise fun i j => Disjoint (K i) (K j)) (hKR : ∀ i, K i ⊆ Metric.closedBall c R)
    (hKpq : ∀ i, Disjoint (K i) (Metric.ball p r₁ ∪ Metric.ball q r₂))
    (hKp : ∀ i, (K i ∩ Metric.closedBall p r₁).Nonempty)
    (hKq : ∀ i, (K i ∩ Metric.closedBall q r₂).Nonempty)
    (hKc : ∀ i, (K i ∩ Metric.sphere c R).Nonempty) : False :=
  not_three_arms_of_lattice latticeNoThreeArms hr₁ hr₂ hpq hp hq hK hKK hKR hKpq hKp hKq hKc

end FPPFluctuations.Planar
