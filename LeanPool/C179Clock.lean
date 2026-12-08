/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179ClockModel
public import LeanPool.C179Clock.C179Winding.PrintedStatement
public import LeanPool.C179Clock.C179Cover.ClockGeometry

/-!
# Clock rigidity from finite unmarked arrivals on hyperbolic surfaces

Source: url:https://github.com/VanGogh7777/c179-lean/tree/4782a527a7870b789730e6e1db36f4e881aa634d/geometry
Authors: Mark Gladden
Status: verified
Main declarations: `C179Clock.manuscript_headline`,
  `C179Cover.c179_E3_original_prop8_canonical_host_area`,
  `C179Cover.c179_E3_native_presented_cover_arrival_converse`,
  `C179Cover.actual_canonical_area_two_sided_isometry`,
  `C179Cover.actual_clock_then_pointed_geometry`
Tags: hyperbolic-geometry, inverse-problems, rigidity
MSC: 53C22, 57M50
-/

public section
noncomputable section

namespace C179Clock

open Set MeasureTheory Polynomial Matrix
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] surfaceBorel

/-- The pointwise lift bound is equivalent to the native quotient-diameter bound. -/
private theorem diameterLe_iff (G : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul G ℍ]
    (D : ℝ) : diameterLe G D ↔ A62U5.Deck.DiamLe G D := by
  constructor
  · intro h p q
    exact Quotient.inductionOn₂ p q fun u v => h u v
  · intro h u v
    exact h (Quotient.mk _ u) (Quotient.mk _ v)

/-- Quadratic clock synchronization on the printed complete 26D or 50D window. -/
theorem manuscript_headline (G : Subgroup PGL(2, ℝ)) [IsMulTorsionFree G]
    [ProperlyDiscontinuousSMul G ℍ] [CompactSpace (Surface G)] (A B : Set ℍ) :
    ∀ᵐ z ∂(portLaw G A).prod (portLaw G B),
      ∀ (u v : ℍ), Quotient.mk _ u = z.1 → Quotient.mk _ v = z.2 →
      ∀ (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (Surface Δ)] (D t : ℝ), diameterLe Δ D → 0 ≤ D → 0 ≤ t →
      ∀ (oriented : Bool), (oriented = true → orientationPreserving Δ) →
      ∀ (a b : ℍ) (P Q : ℝ[X]), P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
        (∀ x, 0 ≤ x → 0 < P.derivative.eval x) →
        (∀ x, 0 ≤ x → 0 < Q.derivative.eval x) →
        Q.eval '' (arrivals Δ a b ∩ Icc t (t + (if oriented then 26 * D else 50 * D)))
          ⊆ P.eval '' arrivals G u v → Set.EqOn P.eval Q.eval (Ici 0) := by
  filter_upwards [C179Winding.PrintedStatement.manuscript_headline G A B] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht oriented hOrientation a b P Q hP hQ dP dQ hIncl
  exact hz u v hu hv Δ D t ((diameterLe_iff Δ D).mp hD) h0 ht oriented hOrientation
    a b P Q hP hQ dP dQ hIncl

end C179Clock
