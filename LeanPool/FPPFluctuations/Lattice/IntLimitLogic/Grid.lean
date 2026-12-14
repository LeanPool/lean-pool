/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Uniform grids on compact real intervals -/

public section

open Filter Set
open scoped Topology

namespace FPPLattice

/-- The (i)-th boundary of the grid with (n+1) equal cells. -/
@[expose] noncomputable def intGridPoint (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (b - a) / (n + 1) * i

private theorem int_grid_point_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (intGridPoint a b n) := by
  intro i j hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr hab) (by positivity)))

private theorem int_grid_point_last (a b : ℝ) (n : ℕ) : intGridPoint a b n (n + 1) = b := by
  rw [intGridPoint, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
  exact add_sub_cancel _ _

/-- Each cell is contained in the interval being subdivided. -/
theorem int_grid_cell_subset {a b : ℝ} (hab : a ≤ b) {n : ℕ} (i : Fin (n + 1)) :
    Icc (intGridPoint a b n i) (intGridPoint a b n ((i : ℕ) + 1)) ⊆ Icc a b := by
  apply Icc_subset_Icc
  · have h := int_grid_point_mono hab n (Nat.zero_le (i : ℕ))
    simpa only [intGridPoint, Nat.cast_zero, mul_zero, add_zero] using h
  · exact (int_grid_point_mono hab n (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt))).trans_eq
      (int_grid_point_last a b n)

/-- If one cell precedes another, its upper endpoint is at most the other's lower endpoint. -/
theorem int_grid_point_succ_le_of_lt {a b : ℝ} (hab : a ≤ b) {n : ℕ} {i j : Fin (n + 1)}
    (hij : i < j) : intGridPoint a b n ((i : ℕ) + 1) ≤ intGridPoint a b n j :=
  int_grid_point_mono hab n (Nat.succ_le_of_lt hij)

private theorem int_grid_cell_covers {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (n : ℕ) :
    ∃ i : Fin (n + 1), x ∈ Icc (intGridPoint a b n i) (intGridPoint a b n ((i : ℕ) + 1)) := by
  rcases hx.2.lt_or_eq with hxb | rfl
  · let w : ℝ := (b - a) / (n + 1)
    have hw : 0 < w := div_pos (sub_pos.mpr hab) (by positivity)
    have hwn : w * ((n : ℝ) + 1) = b - a := div_mul_cancel₀ _ (by positivity)
    have ht : (x - a) / w < (n : ℝ) + 1 := by
      rw [div_lt_iff₀ hw, mul_comm, hwn]
      exact sub_lt_sub_right hxb _
    have ht₀ : 0 ≤ (x - a) / w := div_nonneg (sub_nonneg.mpr hx.1) hw.le
    let i := ⌊(x - a) / w⌋₊
    have hi : i < n + 1 := by
      have h := (Nat.floor_le ht₀).trans_lt ht
      exact_mod_cast h
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · have h := (le_div_iff₀ hw).1 (Nat.floor_le ht₀)
      change a + w * i ≤ x
      rw [mul_comm] at h
      linarith only [h]
    · have h := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one ((x - a) / w))
      change x ≤ a + w * ((i + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one, mul_comm]
      linarith only [h]
  · refine ⟨⟨n, Nat.lt_succ_self _⟩, ?_, (int_grid_point_last a x n).ge⟩
    exact (int_grid_point_mono hab.le n (Nat.le_succ n)).trans_eq (int_grid_point_last a x n)

private theorem int_abs_sub_le_grid_width {a b x y : ℝ} {n i : ℕ}
    (hx : x ∈ Icc (intGridPoint a b n i) (intGridPoint a b n (i + 1)))
    (hy : y ∈ Icc (intGridPoint a b n i) (intGridPoint a b n (i + 1))) :
    |x - y| ≤ (b - a) / (n + 1) := by
  have hw : intGridPoint a b n (i + 1) - intGridPoint a b n i = (b - a) / (n + 1) := by
    simp only [intGridPoint, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    abel
  rw [← hw]
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩

/-- Eventually a uniform grid can assign distinct cells to any fixed finite list
of distinct points in the interval. -/
theorem int_eventually_grid_cells_injective {a b : ℝ} (hab : a < b)
    {k : ℕ} (x : Fin k ↪ ℝ) (hx : ∀ i, x i ∈ Icc a b) :
    ∀ᶠ n in atTop, ∃ f : Fin k ↪ Fin (n + 1), ∀ i, x i ∈
      Icc (intGridPoint a b n (f i)) (intGridPoint a b n ((f i : ℕ) + 1)) := by
  have hw : Tendsto (fun n : ℕ => (b - a) / (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
  have hsep (i j : Fin k) : ∀ᶠ n : ℕ in atTop,
      i ≠ j → (b - a) / (n + 1) < |x i - x j| := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · refine (hw.eventually_lt_const ?_).mono fun _ h _ => h
      exact abs_pos.mpr (sub_ne_zero.mpr (x.injective.ne hij))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hsep i)] with n hn
  choose f hf using fun i => int_grid_cell_covers hab (hx i) n
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hxj := hf j
    rw [← hij] at hxj
    exact (not_lt_of_ge (int_abs_sub_le_grid_width (hf i) hxj)) (hn i j hne)
  exact ⟨⟨f, hfinj⟩, hf⟩

end FPPLattice

end
