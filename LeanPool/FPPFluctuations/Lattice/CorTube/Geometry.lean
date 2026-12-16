/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorCover.Interpolant
import Mathlib.Algebra.Order.Floor.Semiring
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanDefs

/-! Tracking a chord with vertex sums of rounded multiplicities. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corTube_radius_add_le (k : ℤ) (x y : Pt 1) :
    corPointRadius k (x + y) ≤ corPointRadius k x + corPointRadius k y := by
  simp only [corPointRadius_eq_max, map_add]
  exact max_le
    ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem corTube_box_subset {k : ℤ} {z x : Vertex 1} {h s E : ℝ} {M : ℕ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : corPointRadius k (point x - s • point z) ≤ E)
    (hM : (M : ℝ) + E ≤ h) :
    corBox k x M ⊆ corTube k z h := by
  intro y hy
  refine ⟨s, hs, ?_⟩
  have he : point y - s • point z = point (y - x) + (point x - s • point z) := by
    rw [point_sub]
    abel
  rw [he]
  refine (corTube_radius_add_le k _ _).trans (le_trans ?_ hM)
  rw [corPointRadius_point]
  exact add_le_add (by exact_mod_cast (show corRadius k (y - x) ≤ M from hy)) hx

/-- Position after realizing a vector of segment multiplicities. -/
def corTubePosition {q : ℕ} (u : Fin q → Vertex 1) (n : Fin q → ℕ) : Vertex 1 :=
  ∑ i, n i • u i

theorem corTube_position_add {q : ℕ} (u : Fin q → Vertex 1) (a b : Fin q → ℕ) :
    corTubePosition u (a + b) = corTubePosition u a + corTubePosition u b := by
  simp only [corTubePosition, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]

/-- At each scheduled parameter, floor rounding moves the position by at most one segment radius
per type. -/
theorem corTube_floor_position_error {q m : ℕ} {k : ℤ} (u : Fin q → Vertex 1)
    (hu : ∀ i, u i ∈ corBox k 0 m) (w : Fin q → ℝ) (hw : ∀ i, 0 ≤ w i)
    {v : Pt 1} (hv : (∑ i, w i • point (u i)) = v) {s : ℝ} (hs : 0 ≤ s) :
    corPointRadius k (point (corTubePosition u (fun i => ⌊s * w i⌋₊)) - s • v) ≤ q * m := by
  have hcoord (f : Pt 1 →ₗ[ℝ] ℝ) (hf : ∀ x, |f x| ≤ corPointRadius k x) :
      |f (point (corTubePosition u (fun i => ⌊s * w i⌋₊)) - s • v)| ≤ q * m := by
    have heq : f (point (corTubePosition u (fun i => ⌊s * w i⌋₊)) - s • v) =
        ∑ i, ((⌊s * w i⌋₊ : ℝ) - s * w i) * f (point (u i)) := by
      rw [← hv]
      simp only [corTubePosition, point_sum, point_nsmul, map_sub, map_sum, map_smul,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [heq]
    calc
      _ ≤ ∑ i, |((⌊s * w i⌋₊ : ℝ) - s * w i) * f (point (u i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin q, (m : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hfloor := Nat.floor_le (mul_nonneg hs (hw i))
        have hfloor' := Nat.lt_floor_add_one (s * w i)
        have habs : |(⌊s * w i⌋₊ : ℝ) - s * w i| ≤ 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hfloor)]
          linarith only [hfloor']
        have hfu : |f (point (u i))| ≤ m := (hf _).trans (by
          rw [corPointRadius_point]
          exact_mod_cast (show corRadius k (u i) ≤ m by
            simpa only [corBox, Set.mem_ofPred_eq, sub_zero] using hu i))
        rw [abs_mul]
        exact (mul_le_mul habs hfu (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  rw [corPointRadius_eq_max]
  exact max_le (hcoord (corColumnCoord k) fun x => le_max_left _ _)
    (hcoord corHeightCoord fun x => le_max_right _ _)

end FPPLattice
