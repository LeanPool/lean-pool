/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Core.C19Geometry

/-! # Dependence on initial data inside a C19 neighborhood -/

@[expose] public section
namespace LeanMetric

/-- Two second-order runs may use completely different boundary rules.
Old values are used locally and current values within one stencil step.
The integer margin may be the minimum clearance to several walls. -/
theorem agreeingInterior {S X : Type} (clear : S → ℤ) (x y : ℕ → S → X)
    (start : ∀ j, 0 ≤ clear j → x 0 j = y 0 j)
    (first : ∀ j, 0 ≤ clear j → x 1 j = y 1 j)
    (step : ∀ n i, 0 < clear i → x n i = y n i →
      (∀ j, clear i - 1 ≤ clear j → x (n + 1) j = y (n + 1) j) →
      x (n + 2) i = y (n + 2) i)
    (n : ℕ) (i : S) (safe : (n : ℤ) ≤ clear i) : x n i = y n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact start i safe
  | one => exact first i (by omega)
  | more n old cur =>
    apply step n i (by omega) (old i (by omega))
    intro j h
    exact cur j (by omega)

/-- For C19 use a one-step clearance bound for the 18 neighbours.
The state can include the axial background as well as the weak rows. -/
theorem c19Interior {S X : Type} (G : LeanDirac.C19Lattice S) (clear : S → ℤ)
    (locality : ∀ i d, clear i - 1 ≤ clear (G.neighbor i d))
    (x y : ℕ → S → X)
    (init : ∀ n ≤ 1, ∀ j, 0 ≤ clear j → x n j = y n j)
    (step : ∀ n i, 0 < clear i → x n i = y n i → x (n + 1) i = y (n + 1) i →
      (∀ d, x (n + 1) (G.neighbor i d) = y (n + 1) (G.neighbor i d)) →
      x (n + 2) i = y (n + 2) i)
    (n : ℕ) (i : S) (safe : (n : ℤ) ≤ clear i) : x n i = y n i := by
  apply agreeingInterior clear x y (init 0 (by decide)) (init 1 le_rfl) _ n i safe
  intro k j h old cur
  exact step k j h old (cur j (by omega)) (fun d => cur _ (locality j d))

/-- Correct a clamped C19 centre-minus-neighbour sum for a prescribed
exterior background. The displacement still has the clamped boundary rule.
Each index is one directed neighbour, even at an edge of the box. -/
theorem backgroundCorrection (a u : ℂ)
    (inside outside motion : LeanDirac.C19Neighbor → ℂ) :
    let w := fun i => (LeanDirac.c19Weight i : ℂ)
    (∑ i, w i * ((a + u) - (inside i + motion i))) +
      (∑ i, w i * (inside i - outside i)) =
      ∑ i, w i * ((a + u) - (outside i + motion i)) := by
  intro w
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end LeanMetric
