/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementAuxBasic

/-! # Rounding nominal cuts and subdividing a bounded segment. -/

@[expose] public section

open MeasureTheory
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul abCoord_le)
open AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux (coord_add)

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux

variable {μ : PlaneNorm} {f : FlatFace μ} {Λ : Type}

theorem coord_map_add (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x + y) = abCoord g x + abCoord g y := funext (coord_add g x y)

theorem coord_map_sub (g : RoadGeometry f) (x y : Plane) :
    abCoord g (x - y) = abCoord g x - abCoord g y := funext (coord_sub g x y)

theorem coord_map_smul (g : RoadGeometry f) (t : ℝ) (x : Plane) :
    abCoord g (t • x) = t • abCoord g x := funext (coord_smul g t x)

theorem nominal_triangle (g : RoadGeometry f) (x y z : Plane) :
    ‖abCoord g (z - x)‖ ≤ ‖abCoord g (y - x)‖ + ‖abCoord g (z - y)‖ := by
  rw [coord_map_sub, coord_map_sub, coord_map_sub]
  have he : abCoord g z - abCoord g x =
      (abCoord g y - abCoord g x) + (abCoord g z - abCoord g y) := by abel
  rw [he]
  exact norm_add_le _ _

theorem nominal_symm (g : RoadGeometry f) (x y : Plane) :
    ‖abCoord g (y - x)‖ = ‖abCoord g (x - y)‖ := by
  rw [coord_map_sub, coord_map_sub, norm_sub_rev]

/-- Road copy whose translation is the lattice rounding of the rescaled point `x`. -/
noncomputable def rounded (_g : RoadGeometry f) (n : ℕ+) (b : Bool) (l : Λ) (x : Plane) : RoadCopy
  Λ :=
  ⟨b, latticeFloor ((n : ℝ) • x), l⟩

theorem rounded_nominal (g : RoadGeometry f) (n : ℕ+) (b : Bool) (l : Λ) (x : Plane) :
    copyNominal g n (rounded g n b l x) 0 =
      (1 / (n : ℝ)) • toPlane (latticeFloor ((n : ℝ) • x)) := by
  simp only [copyNominal, rounded, zero_smul, add_zero]

theorem floor_frame_le (g : RoadGeometry f) (v : Plane) :
    ‖g.frame (toPlane (latticeFloor v) - v)‖ ≤ 2 * latticeConstant g := by
  have he : toPlane (latticeFloor v) - v =
      ((⌊v 0⌋ : ℝ) - v 0) • toPlane (1, 0) + ((⌊v 1⌋ : ℝ) - v 1) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane, latticeFloor]
  have h0 : |(⌊v 0⌋ : ℝ) - v 0| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (v 0), Int.lt_floor_add_one (v 0)]
  have h1 : |(⌊v 1⌋ : ℝ) - v 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (v 1), Int.lt_floor_add_one (v 1)]
  rw [he, map_add, map_smul, map_smul]
  calc
    _ ≤ ‖((⌊v 0⌋ : ℝ) - v 0) • g.frame (toPlane (1, 0))‖ +
        ‖((⌊v 1⌋ : ℝ) - v 1) • g.frame (toPlane (0, 1))‖ := norm_add_le _ _
    _ ≤ 1 * latticeConstant g + 1 * latticeConstant g := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul h0 (le_max_left _ _) (norm_nonneg _) (by norm_num))
        (mul_le_mul h1 (le_max_right _ _) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem rounded_near (g : RoadGeometry f) (n : ℕ+) (hn : 8 * latticeConstant g ≤ (n : ℝ))
    (b : Bool) (l : Λ) (x : Plane) :
    ‖abCoord g (copyNominal g n (rounded g n b l x) 0 - x)‖ ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have he : copyNominal g n (rounded g n b l x) 0 - x =
      (1 / (n : ℝ)) • (toPlane (latticeFloor ((n : ℝ) • x)) - (n : ℝ) • x) := by
    rw [rounded_nominal, smul_sub, smul_smul, one_div_mul_cancel (ne_of_gt hn0), one_smul]
  rw [he]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro k
  rw [Real.norm_eq_abs]
  refine (abCoord_le g _ k).trans ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hfl := floor_frame_le g ((n : ℝ) • x)
  have hmul : 1 / (n : ℝ) * ‖g.frame (toPlane (latticeFloor ((n : ℝ) • x)) - (n : ℝ) • x)‖ ≤
    1 / 4 := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hn0).2
    nlinarith only [hfl, hn]
  linarith only [hmul]

/-- Point at fraction `k / K` along the segment from `x` to `y`. -/
noncomputable def segment (K : ℕ) (x y : Plane) (k : ℕ) : Plane :=
  x + ((k : ℝ) / K) • (y - x)

theorem segment_start (K : ℕ) (x y : Plane) : segment K x y 0 = x := by
  simp [segment]

theorem segment_end (K : ℕ) (hK : 0 < K) (x y : Plane) : segment K x y K = y := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  simp [segment, div_self hk]

theorem segment_step (g : RoadGeometry f) (K : ℕ) (hK : 0 < K) (x y : Plane)
    (hxy : ‖abCoord g (y - x)‖ ≤ K) (k : ℕ) :
    ‖abCoord g (segment K x y (k + 1) - segment K x y k)‖ ≤ 1 := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have he : segment K x y (k + 1) - segment K x y k = (1 / (K : ℝ)) • (y - x) := by
    unfold segment
    rw [Nat.cast_add, Nat.cast_one]
    module
  rw [he, coord_map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ (1 / (K : ℝ)) * K := mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = 1 := one_div_mul_cancel (ne_of_gt hk)

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux
