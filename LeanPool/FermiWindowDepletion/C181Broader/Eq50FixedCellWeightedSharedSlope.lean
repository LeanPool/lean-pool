/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedRationalRay

/-! # Eq50 Fixed Cell Weighted Shared Slope -/

public section
noncomputable section

open Filter
open scoped Topology

namespace C181Broader

/-- The unchanged weighted log evaluated at the actual lattice point (r*l,l•g). -/
@[expose] def eq50FixedCellWeightedRayValue {d : ℕ} (F : Set (Fin d → ℝ))
    (I : Set (UnitAddTorus (Fin d))) (w s : ℝ) (r : ℕ) (g : LaurentModes d) (l : ℕ) : ℝ :=
  eq50FixedCellWeightedPrintedT F I w s (r * l) (l • g) / ((r * l : ℕ) : ℝ)

private theorem eq50_weighted_cofinal_nat_multiple {r : ℕ} (hr : 0 < r) :
    Tendsto (fun l : ℕ => l * r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with l h
  calc
    n ≤ l := h
    _ = l * 1 := (Nat.mul_one l).symm
    _ ≤ l * r := Nat.mul_le_mul_left l hr

theorem eq50_fixed_cell_weighted_ray_cross_modes {d r q : ℕ}
    (hr : 0 < r) (hq : 0 < q) (g h : LaurentModes d)
    (hslope : eq50FixedCellWeightedRaySlope r g = eq50FixedCellWeightedRaySlope q h) :
    q • g = r • h := by
  funext i
  have H : (g i : ℝ) / (r : ℝ) = (h i : ℝ) / (q : ℝ) := congrFun hslope i
  have pr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have E : (q : ℝ) * (g i : ℝ) = (r : ℝ) * (h i : ℝ) := by
    calc
      _ = (g i : ℝ) * (q : ℝ) := mul_comm _ _
      _ = (h i : ℝ) * (r : ℝ) := (div_eq_div_iff pr.ne' pq.ne').1 H
      _ = _ := mul_comm _ _
  change (q • g i : ℤ) = (r • h i : ℤ)
  simp only [nsmul_eq_mul]
  exact_mod_cast E

/-- Different positive rational denominators with exactly the same angular
slope have the same native weighted ray value, by a shared cofinal sequence
of literal identical lattice modes and grades. -/
theorem eq50_fixed_cell_weighted_shared_slope_limit {d r q : ℕ}
    (F : Set (Fin d → ℝ)) (I : Set (UnitAddTorus (Fin d))) (w s : ℝ)
    (hr : 0 < r) (hq : 0 < q) (g h : LaurentModes d)
    (hslope : eq50FixedCellWeightedRaySlope r g = eq50FixedCellWeightedRaySlope q h)
    {L M : ℝ}
    (hL : Tendsto (eq50FixedCellWeightedRayValue F I w s r g) atTop (𝓝 L))
    (hM : Tendsto (eq50FixedCellWeightedRayValue F I w s q h) atTop (𝓝 M)) :
    L = M := by
  have cross := eq50_fixed_cell_weighted_ray_cross_modes hr hq g h hslope
  have same : (fun l : ℕ => eq50FixedCellWeightedRayValue F I w s r g (l * q)) =
      (fun l : ℕ => eq50FixedCellWeightedRayValue F I w s q h (l * r)) := by
    funext l
    have hd : r * (l * q) = q * (l * r) := by ac_rfl
    have hm : (l * q) • g = (l * r) • h := by
      simpa only [mul_smul] using congrArg (fun v : LaurentModes d => l • v) cross
    unfold eq50FixedCellWeightedRayValue
    rw [hd, hm]
  have L' := hL.comp (eq50_weighted_cofinal_nat_multiple hq)
  have M' : Tendsto (fun l : ℕ => eq50FixedCellWeightedRayValue F I w s q h (l * r)) atTop (𝓝 M) :=
    hM.comp (eq50_weighted_cofinal_nat_multiple hr)
  rw [← same] at M'
  exact tendsto_nhds_unique L' M'

end C181Broader
