/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofSameGradeLog
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Ring

/-! # Hard Roof Direction Add -/

public section
noncomputable section
open Set Filter
open scoped Topology Pointwise
namespace C181Broader

/-- The directional hard limit along every admissible Laurent-mode sequence with the given
slope. -/
@[expose] def HardDir {d : ℕ} (B : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d)))
    (x : Fin d → ℝ) (a : ℝ) : Prop :=
  ∀ k : ℕ → LaurentModes d, (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade B n) →
    Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
    Tendsto (fun n => -(fixedCellPrintedT B E n (k n) / (n : ℝ))) atTop (𝓝 a)

/-- Positivity of the exterior Chebyshev infimum in every positive grade at each admissible
mode. -/
@[expose] def HardPositive {d : ℕ} (B : Set (Fin d → ℝ)) (E : Set (UnitAddTorus (Fin d))) : Prop :=
  ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade B n, 0 < sInf (fixedCellMonicSupValues B E n k)

private theorem hard_floor_seed {d : ℕ} {B : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ interior B) :
    (∀ᶠ n : ℕ in atTop, fixedCellFloorMode n x ∈ fixedCellLaurentGrade B n) ∧
    Tendsto (fun n => fixedCellRaySlope n (fixedCellFloorMode n x)) atTop (𝓝 x) := by
  refine ⟨?_, fixedCell_floor_slope_tendsto x⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (fixedCell_floor_slope_tendsto x).eventually (isOpen_interior.mem_nhds hx)] with n hn hnx
  exact (fixedCell_slope_mem_iff hn _).mp (interior_subset hnx)

/-- The three actual hard profiles obey addition for every pair of interior
points, at identical mesh and identical physical exterior. Inputs are exactly
the all-grade positive infima and universal directional limits produced by the
original hard graph, not a separately assumed shape inequality. -/
theorem hardRoof_direction_add {d : ℕ} {F G : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (he : E.Nonempty)
    (posF : HardPositive F E) (posG : HardPositive G E) (posH : HardPositive (F + G) E)
    {x y : Fin d → ℝ} (hx : x ∈ interior F) (hy : y ∈ interior G)
    {a b c : ℝ} (dx : HardDir F E x a) (dy : HardDir G E y b)
    (dz : HardDir (F + G) E (x + y) c) : a + b ≤ c := by
  let k (n : ℕ) := fixedCellFloorMode n x
  let j (n : ℕ) := fixedCellFloorMode n y
  let l (n : ℕ) := k n + j n
  obtain ⟨kg, ks⟩ := hard_floor_seed hx
  obtain ⟨jg, js⟩ := hard_floor_seed hy
  have gl : ∀ᶠ n : ℕ in atTop, l n ∈ fixedCellLaurentGrade (F + G) n := by
    filter_upwards [kg, jg] with n hk hj
    exact hardRoof_grade_add hk hj
  have sl : Tendsto (fun n => fixedCellRaySlope n (l n)) atTop (𝓝 (x + y)) := by
    apply (ks.add js).congr
    intro n
    ext i
    simp only [l, k, j, fixedCellRaySlope, Pi.add_apply, Int.cast_add, add_div]
  apply le_of_tendsto_of_tendsto ((dx k kg ks).add (dy j jg js)) (dz l gl sl)
  filter_upwards [kg, jg, eventually_gt_atTop (0 : ℕ)] with n hk hj hn
  have p := hardRoof_cross_log hE he hk hj (posF n hn _ hk) (posG n hn _ hj)
    (posH n hn _ (hardRoof_grade_add hk hj))
  have z := neg_le_neg (div_le_div_of_nonneg_right p (Nat.cast_nonneg n))
  simpa only [l, k, j, add_div, neg_add_rev, add_comm] using z

end C181Broader
