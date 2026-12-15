/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Lattice
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Theorem

/-!
# Lattice points in the plane

Arithmetic of `toPlane`, comparison of the Euclidean and sup norms of lattice points, and the
conversion of a sublinear error `f(z) = o(|z|)` into a bound `|f z| ≤ ε |z| + K`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418

theorem toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem toPlane_neg (x : ℤ × ℤ) : toPlane (-x) = -toPlane x := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  rw [sub_eq_add_neg, toPlane_add, toPlane_neg, ← sub_eq_add_neg]

theorem toPlane_zero' : toPlane (0 : ℤ × ℤ) = 0 := Shape.toPlane_zero

theorem toPlane_zsmul (n : ℤ) (z : ℤ × ℤ) : toPlane (n • z) = (n : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem norm_toPlane_le_abs_add_abs (x : ℤ × ℤ) :
    ‖toPlane x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
  have h : toPlane x = toPlane (x.1, 0) + toPlane (0, x.2) := by
    rw [← toPlane_add]; simp
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · rw [EuclideanSpace.norm_eq]; simp [toPlane, Real.sqrt_sq_eq_abs]
  · rw [EuclideanSpace.norm_eq]; simp [toPlane, Real.sqrt_sq_eq_abs]

theorem norm_toPlane_le_two_mul_supNorm (x : ℤ × ℤ) :
    ‖toPlane x‖ ≤ 2 * (Shape.supNorm x : ℝ) := by
  refine (norm_toPlane_le_abs_add_abs x).trans ?_
  have h1 : |(x.1 : ℝ)| ≤ Shape.supNorm x := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |(x.2 : ℝ)| ≤ Shape.supNorm x := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs (x.2)]; exact_mod_cast le_max_right _ _
  linarith

theorem finite_setOf_norm_toPlane_lt (c : ℝ) : {x : ℤ × ℤ | ‖toPlane x‖ < c}.Finite := by
  have := Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop c)
  rw [Filter.eventually_cofinite] at this
  simpa [not_le] using this

/-- A sublinear error is at most `ε |z| + K`. -/
theorem exists_bound_of_tendsto {f : ℤ × ℤ → ℝ}
    (h : Tendsto (fun z => |f z| / ‖toPlane z‖) cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ z, |f z| ≤ ε * ‖toPlane z‖ + K := by
  classical
  have hev : ∀ᶠ z in cofinite, |f z| / ‖toPlane z‖ < ε ∧ 0 < ‖toPlane z‖ :=
    (h.eventually (gt_mem_nhds hε)).and
      (Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0))
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ z ∉ S, |f z| / ‖toPlane z‖ < ε ∧ 0 < ‖toPlane z‖ :=
    ⟨(Filter.eventually_cofinite.1 hev).toFinset, fun z hz => by simpa using hz⟩
  refine ⟨∑ z ∈ S, |f z|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  by_cases hz : z ∈ S
  · have := Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) hz
    nlinarith [norm_nonneg (toPlane z)]
  · obtain ⟨h1, h2⟩ := hS z hz
    rw [div_lt_iff₀ h2] at h1
    nlinarith [Finset.sum_nonneg fun z (_ : z ∈ S) => abs_nonneg (f z)]

end AhlbergHoffman.R418
