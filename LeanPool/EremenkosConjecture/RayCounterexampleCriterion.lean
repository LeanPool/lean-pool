/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.RayGeometry
public import LeanPool.EremenkosConjecture.ComponentBarriers
public import LeanPool.EremenkosConjecture.ScaffoldingOrbits
public import LeanPool.EremenkosConjecture.ComplexDynamics.Transcendence

/-! # Dynamical conclusion of the Section 7 construction

This module proves the implication from the specified analytic construction
data to the counterexample conclusions. Existence of the construction data
is a separate obligation; the structure below is not an existence theorem.
-/

@[expose] public section

open Set Metric Function Filter ComplexDynamics
open scoped Topology

namespace EremenkosConjecture

open Scaffolding

/-- Orbit and barrier data sufficient for the conclusion of Theorem 7.1,
with its endpoint translated to `ζ`. The approximation construction must
supply all these fields. -/
structure RayConstructionData (f : ℂ → ℂ) (ζ : ℂ) : Prop where
  entire : IsEntire f
  widths : ∃ a b : ℕ → ℝ, (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ j, MapsTo (f^[returnTime j + 1]) (frontier (closedHalfStrip ζ (a j) (b j))) trappingDisk
  trapping : MapsTo f trappingDisk (ball 0 (1 / 2))
  excursions : ∀ j, MapsTo (f^[returnTime j]) (horizontalRay ζ) (targetStrip j)
  returns : ∀ j, MapsTo (f^[returnTime j + 1]) (horizontalRay ζ) (sourceStrip 0)
  boundedReturns : ∀ z ∈ horizontalRay ζ, z ≠ ζ →
    ∀ᶠ j in atTop, |((f^[returnTime j + 1]) z).re| ≤ 1
  endpoint : ∀ j n, returnTime j + 1 ≤ n → n ≤ returnTime (j + 1) →
    (j : ℝ) ≤ |((f^[n]) ζ).re|

theorem RayConstructionData.endpoint_escapes {f : ℂ → ℂ} {ζ : ℂ}
    (D : RayConstructionData f ζ) : ζ ∈ escapingSet f :=
  mem_escapingSet_of_return_blocks D.endpoint

theorem RayConstructionData.ray_bungee {f : ℂ → ℂ} {ζ : ℂ}
    (D : RayConstructionData f ζ) {z : ℂ} (hz : z ∈ horizontalRay ζ) (hne : z ≠ ζ) :
    z ∈ bungeeSet f :=
  mem_bungeeSet_of_strip_returns (fun j => D.excursions j hz)
    (fun j => D.returns j hz) (D.boundedReturns z hz hne)

/-- The escaping endpoint and bounded images along the first strip boundary
rule out a polynomial. -/
theorem RayConstructionData.isTranscendentalEntire {f : ℂ → ℂ} {ζ : ℂ}
    (D : RayConstructionData f ζ) : IsTranscendentalEntire f := by
  obtain ⟨a, b, ha, hb, _, _, hboundary⟩ := D.widths
  obtain ⟨u, hu, huinfty⟩ := exists_unbounded_frontier_sequence (ha 0).le (hb 0).le
  exact isTranscendentalEntire_of_escape_and_bounded_values D.entire D.endpoint_escapes u huinfty
      (1 / 2) (fun n => by
        have H := hboundary 0 (hu n)
        simpa only [returnTime_zero, zero_add, iterate_one, trappingDisk,
          mem_closedBall, dist_zero_right] using H)

end EremenkosConjecture
