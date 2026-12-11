/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module

public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lattice slopes and coordinatewise floor cells -/

@[expose] public section
noncomputable section

open Filter Metric Set
open scoped Pointwise Topology

namespace C181Broader

/-- Exact real direction of the integer mode in the positive Laurent grade. -/
def fixedCellRaySlope {d : ℕ} (n : ℕ) (k : LaurentModes d) : Fin d → ℝ :=
  fun i => (k i : ℝ) / (n : ℝ)

/-- The normalized lattice mode lies in the body exactly when it lies in the grade. -/
theorem fixedCell_slope_mem_iff {d n : ℕ} {F : Set (Fin d → ℝ)}
    (hn : 0 < n) (k : LaurentModes d) :
    fixedCellRaySlope n k ∈ F ↔ k ∈ fixedCellLaurentGrade F n := by
  have nz : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  constructor
  · intro hk
    refine Set.mem_smul_set.mpr ⟨fixedCellRaySlope n k, hk, ?_⟩
    funext i
    change (n : ℝ) * ((k i : ℝ) / (n : ℝ)) = (k i : ℝ)
    field_simp [nz]
  · intro hk
    obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp hk
    have eq : fixedCellRaySlope n k = x := by
      funext i
      have hi := congrFun e i
      change (n : ℝ) * x i = (k i : ℝ) at hi
      change (k i : ℝ) / (n : ℝ) = x i
      rw [← hi]
      field_simp [nz]
    rwa [eq]

private theorem fixedCell_mode_cast_nsmul {d : ℕ} (k : LaurentModes d) (l : ℕ) (i : Fin d) :
    (((l • k) i : ℤ) : ℝ) = (l : ℝ) * (k i : ℝ) := by
  change ((l • k i : ℤ) : ℝ) = _
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- Scaling the integer mode and grade by the same positive multiple preserves its slope. -/
theorem fixedCell_slope_on_ray {d r l : ℕ}
    (hr : 0 < r) (hl : 0 < l) (g : LaurentModes d) :
    fixedCellRaySlope (r * l) (l • g) = fixedCellRaySlope r g := by
  funext i
  change ((((l • g) i : ℤ) : ℝ) / ((r * l : ℕ) : ℝ)) = (g i : ℝ) / (r : ℝ)
  rw [fixedCell_mode_cast_nsmul, Nat.cast_mul]
  have rz : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne'
  have lz : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl : (0 : ℝ) < l).ne'
  apply (div_eq_div_iff (mul_ne_zero rz lz) rz).2
  ring

/-- The grid point at the lower corner of the floor cell containing the point. -/
def fixedCellFloorMode {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : LaurentModes d :=
  fun i => ⌊(n : ℝ) * x i⌋

/-- The fiber of the coordinatewise floor at a given grid point. -/
def fixedCellFloorBox {d : ℕ} (n : ℕ) (k : LaurentModes d) : Set (Fin d → ℝ) :=
  {x | fixedCellFloorMode n x = k}

theorem fixedCell_floor_box_eq {d n : ℕ} (hn : 0 < n) (k : LaurentModes d) :
    fixedCellFloorBox n k =
      (univ : Set (Fin d)).pi (fun i => Ico ((k i : ℝ) / (n : ℝ)) (((k i : ℝ) + 1) / (n : ℝ))) :=
        by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  ext x
  constructor
  · intro hx
    apply mem_univ_pi.mpr
    intro i
    have a : ⌊(n : ℝ) * x i⌋ = k i := congrFun hx i
    obtain ⟨l, u⟩ := Int.floor_eq_iff.mp a
    exact ⟨(div_le_iff₀ np).2 (by simpa only [mul_comm (x i)] using l),
      (lt_div_iff₀ np).2 (by simpa only [mul_comm (x i)] using u)⟩
  · intro hx
    change fixedCellFloorMode n x = k
    funext i
    have z := mem_univ_pi.mp hx i
    apply Int.floor_eq_iff.mpr
    exact ⟨by simpa only [mul_comm (x i)] using (div_le_iff₀ np).1 z.1,
      by simpa only [mul_comm (x i)] using (lt_div_iff₀ np).1 z.2⟩

theorem fixedCell_floor_error {d n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) :
    dist (fixedCellRaySlope n (fixedCellFloorMode n x)) x ≤ (n : ℝ)⁻¹ := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have xcell : x ∈ fixedCellFloorBox n (fixedCellFloorMode n x) := rfl
  rw [fixedCell_floor_box_eq hn] at xcell
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr np.le)).2
  intro i
  rw [Real.norm_eq_abs]
  change |(fixedCellFloorMode n x i : ℝ) / (n : ℝ)-x i| ≤ (n : ℝ)⁻¹
  have c := mem_univ_pi.mp xcell i
  have u := c.2
  rw [add_div, one_div] at u
  exact abs_le.mpr ⟨by linarith only [u],
    by linarith only [c.1, inv_nonneg.mpr np.le]⟩

theorem fixedCell_floor_slope_tendsto {d : ℕ} (x : Fin d → ℝ) :
    Tendsto (fun n => fixedCellRaySlope n (fixedCellFloorMode n x)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  have er := Metric.tendsto_nhds.mp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) ε he
  filter_upwards [eventually_gt_atTop (0 : ℕ), er] with n hn h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at h
  exact (fixedCell_floor_error hn x).trans_lt h

/-- The floor approximants to an interior point eventually lie in the exact grades. -/
theorem fixedCell_floor_eventually_mem_grade {d : ℕ} {F : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ interior F) :
    ∀ᶠ n : ℕ in atTop, fixedCellFloorMode n x ∈ fixedCellLaurentGrade F n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (fixedCell_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hx)] with n hn hnx
  exact (fixedCell_slope_mem_iff hn _).mp (interior_subset hnx)

end C181Broader
