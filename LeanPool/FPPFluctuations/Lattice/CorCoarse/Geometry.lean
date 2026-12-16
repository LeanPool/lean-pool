/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Geometry.Classical
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-! Chart radius estimates for coarse certificates and prescribed paths. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Paper.Proofs.Geometry
  SimpleGraph

theorem corCoarse_radius_sub_le_add (k : ℤ) (x y z : Vertex 1) :
    corRadius k (z - x) ≤ corRadius k (z - y) + corRadius k (y - x) := by
  simp only [corRadius, corColumn_sub, Prod.snd_sub, Pi.sub_apply]
  apply max_le
  · rw [← sub_add_sub_cancel (corColumn k z) (corColumn k y) (corColumn k x)]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [← sub_add_sub_cancel (z.2 0) (y.2 0) (x.2 0)]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem corCoarse_radius_sub_le_length {k : ℤ} (hk : |k| ≤ 1) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : corRadius k (y - x) ≤ γ.length := by
  induction γ with
  | nil => simp [corRadius, corColumn]
  | @cons x z y h γ ih =>
    simpa only [corRadius_eq_one_of_adj hk h, Walk.length_cons] using
      (corCoarse_radius_sub_le_add k x z y).trans (add_le_add_left ih (corRadius k (z - x)))

theorem corCoarse_box_mono {k : ℤ} {p : Vertex 1} {r s : ℕ} (hrs : r ≤ s) :
    corBox k p r ⊆ corBox k p s :=
  fun _ hx => (show _ ≤ r from hx).trans hrs

theorem corCoarse_chord_radius_le {k : ℤ} {p x y : Vertex 1} {r : ℕ}
    (hx : x ∈ corBox k p r) (hy : y ∈ corBox k p r) :
    corRadius k (y - x) ≤ 2 * r := by
  obtain ⟨hl, hu, hj, hj'⟩ := (mem_corBox_iff k p x r).mp hx
  obtain ⟨hl', hu', hi, hi'⟩ := (mem_corBox_iff k p y r).mp hy
  change y ∈ corBox k x (2 * r)
  rw [mem_corBox_iff]
  push_cast
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem corCoarse_chord_norm_le {k : ℤ} (hk : |k| ≤ 1) {p x y : Vertex 1} {r : ℕ}
    (hx : x ∈ corBox k p r) (hy : y ∈ corBox k p r) :
    ‖point y - point x‖ ≤ 6 * (r : ℝ) := by
  rw [← point_sub]
  refine (norm_point_le_l1Dist (y - x)).trans ?_
  have h₁ := cor_l1Norm_le hk (y - x)
  have h₂ := corCoarse_chord_radius_le hx hy
  have heq (z : Vertex 1) : l1Dist 0 z = l1Norm z := by
    change (0 - z.1).natAbs + (∑ i : Fin 1, (0 - z.2 i).natAbs) =
      z.1.natAbs + ∑ i : Fin 1, (z.2 i).natAbs
    simp only [zero_sub, Int.natAbs_neg]
  rw [heq]
  exact_mod_cast (show l1Norm (y - x) ≤ 6 * r by omega)

theorem corCoarse_boundary_length_le {k : ℤ} (hk : |k| ≤ 1)
    {p x y : Vertex 1} {r s : ℕ} (hx : x ∈ corBox k p r)
    (hy : corRadius k (y - p) = s) (γ : (latticeGraph 1).Walk x y) :
    s - r ≤ γ.length := by
  have hd := corCoarse_radius_sub_le_add k p x y
  have hx' : corRadius k (x - p) ≤ r := hx
  have hγ := corCoarse_radius_sub_le_length hk γ
  omega

end FPPLattice
