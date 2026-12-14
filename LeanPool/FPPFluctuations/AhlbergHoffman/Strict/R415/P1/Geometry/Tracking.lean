/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.Crossings
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.Vertical
import Mathlib.Order.Filter.AtTopBot.Group

/-! # Coordinate properness and orientation of tracked lattice walks

Reversing an index is used only
in a deterministic intersection proof, not to assign a signed physical cost.
-/

public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.P1

theorem tendsto_atTop_of_tracking {I : Type*} (L : Filter I) (f : I → ℤ) (t : I → ℝ)
    (ht : Tendsto t L atTop) (a C : ℝ) (ha : 0 < a)
    (h : ∀ i, |(f i : ℝ) - a * t i| ≤ C) : Tendsto f L atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [ht.eventually (eventually_ge_atTop (((M : ℝ) + C) / a))] with i hi
  have hmul := (div_le_iff₀ ha).mp hi
  have he := (abs_le.mp (h i)).1
  have hreal : (M : ℝ) ≤ f i := by nlinarith only [hmul, he]
  exact_mod_cast hreal

theorem tendsto_atBot_of_tracking {I : Type*} (L : Filter I) (f : I → ℤ) (t : I → ℝ)
    (ht : Tendsto t L atBot) (a C : ℝ) (ha : 0 < a)
    (h : ∀ i, |(f i : ℝ) - a * t i| ≤ C) : Tendsto f L atBot := by
  apply tendsto_atBot.mpr
  intro M
  filter_upwards [ht.eventually (eventually_le_atBot (((M : ℝ) - C) / a))] with i hi
  have hmul := (le_div_iff₀ ha).mp hi
  have he := (abs_le.mp (h i)).2
  have hreal : (f i : ℝ) ≤ M := by nlinarith only [hmul, he]
  exact_mod_cast hreal

theorem adjacent_reverse_indices (p : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1))) :
    ∀ i, squareLattice.Adj (p (-i)) (p (-(i + 1))) := by
  intro i
  have h := (hp (-(i + 1))).symm
  simpa only [show -(i + 1) + 1 = -i by omega] using h

/-- A nonzero tracked coordinate can be oriented to be proper in the increasing direction.
Every vertex of the reindexed walk is an actual occurrence of the original walk. -/
theorem exists_oriented_coordinate (p : ℤ → ℤ × ℤ)
    (hp : ∀ i, squareLattice.Adj (p i) (p (i + 1)))
    (π : (ℤ × ℤ) → ℤ) (t : ℤ → ℝ)
    (hb : Tendsto t atBot atBot) (ht : Tendsto t atTop atTop)
    (a C : ℝ) (ha : a ≠ 0) (h : ∀ i, |(π (p i) : ℝ) - a * t i| ≤ C) :
    ∃ q : ℤ → ℤ × ℤ,
      (∀ i, squareLattice.Adj (q i) (q (i + 1))) ∧
      Tendsto (fun i => π (q i)) atBot atBot ∧
      Tendsto (fun i => π (q i)) atTop atTop ∧ ∀ i, ∃ j, q i = p j := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have htb : Tendsto (fun i : ℤ => -t (-i)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (ht.comp tendsto_neg_atBot_atTop)
    have htt : Tendsto (fun i : ℤ => -t (-i)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (hb.comp tendsto_neg_atTop_atBot)
    have he : ∀ i : ℤ, |(π (p (-i)) : ℝ) - (-a) * (-t (-i))| ≤ C := by
      intro i
      simpa only [neg_mul_neg] using h (-i)
    exact ⟨fun i => p (-i), adjacent_reverse_indices p hp,
      tendsto_atBot_of_tracking _ _ _ htb (-a) C (neg_pos.mpr hneg) he,
      tendsto_atTop_of_tracking _ _ _ htt (-a) C (neg_pos.mpr hneg) he,
      fun i => ⟨-i, rfl⟩⟩
  · exact ⟨p, hp, tendsto_atBot_of_tracking _ _ _ hb a C hpos h,
      tendsto_atTop_of_tracking _ _ _ ht a C hpos h, fun i => ⟨i, rfl⟩⟩

theorem slope_bound_of_tracking (x y t a b C : ℝ) (ha : a ≠ 0)
    (hx : |x - a * t| ≤ C) (hy : |y - b * t| ≤ C) :
    |y - (b / a) * x| ≤ C + |b / a| * C := by
  have heq : y - (b / a) * x = (y - b * t) - (b / a) * (x - a * t) := by
    field_simp
    ring
  rw [heq]
  calc |y - b * t - (b / a) * (x - a * t)|
      ≤ |y - b * t| + |(b / a) * (x - a * t)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (y - b * t) 0 ((b / a) * (x - a *
        t))
    _ = |y - b * t| + |b / a| * |x - a * t| := by rw [abs_mul]
    _ ≤ C + |b / a| * C := add_le_add hy (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

end AhlbergHoffman.Strict.R415.P1
