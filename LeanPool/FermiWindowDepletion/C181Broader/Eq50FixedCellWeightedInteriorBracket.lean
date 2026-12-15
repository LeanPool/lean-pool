/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedRationalRay
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Interior Bracket -/

public section
noncomputable section

open Set Metric
open scoped Pointwise Topology

namespace C181Broader

/-- True finite lattice residuals near an interior ray. The surrounding ball
is in the actual F, and the difference modes are never rounded or shifted. -/
theorem eq50_fixed_cell_weighted_interior_residual_grades {d r n a b : ℕ}
    {F : Set (Fin d → ℝ)} (hr : 0 < r) (hn : 0 < n)
    (g k : LaurentModes d) {η ρ : ℝ} (he : 0 < η) (hρ : 0 < ρ)
    (hball : Metric.ball (eq50FixedCellWeightedRaySlope r g) ρ ⊆ F)
    (hclose : dist (eq50FixedCellWeightedRaySlope n k)
      (eq50FixedCellWeightedRaySlope r g) < η * ρ)
    (hle : (r : ℝ) * (a : ℝ) ≤ (1 - η) * (n : ℝ))
    (hge : (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ)) :
    r * a < n ∧ n < r * b ∧
      k - a • g ∈ fixedCellLaurentGrade F (n-r * a) ∧
      b • g - k ∈ fixedCellLaurentGrade F (r * b-n) := by
  let q := eq50FixedCellWeightedRaySlope r g
  let x := eq50FixedCellWeightedRaySlope n k
  have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have rr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have pen : 0 < η * (n : ℝ) := mul_pos he nn
  have hna : r * a < n := by
    have h : (r : ℝ) * (a : ℝ) < (n : ℝ) := by nlinarith only [hle, pen]
    exact_mod_cast h
  have hbn : n < r * b := by
    have h : (n : ℝ) < (r : ℝ) * (b : ℝ) := by nlinarith only [hge, pen]
    exact_mod_cast h
  let dm : ℝ := ((n-r * a : ℕ) : ℝ)
  let dp : ℝ := ((r * b-n : ℕ) : ℝ)
  have em : dm = (n : ℝ) - (r : ℝ) * (a : ℝ) := by dsimp [dm]; rw [Nat.cast_sub hna.le,
    Nat.cast_mul]
  have ep : dp = (r : ℝ) * (b : ℝ) - (n : ℝ) := by dsimp [dp]; rw [Nat.cast_sub hbn.le,
    Nat.cast_mul]
  have lm : η * (n : ℝ) ≤ dm := by rw [em]; nlinarith only [hle]
  have lp : η * (n : ℝ) ≤ dp := by rw [ep]; nlinarith only [hge]
  have pm := pen.trans_le lm
  have pp := pen.trans_le lp
  have hxq : ‖x-q‖ < η * ρ := by simpa only [dist_eq_norm] using hclose
  have near (z : ℝ) (hz : 0 < z) (hl : η * (n : ℝ) ≤ z) :
      ‖((n : ℝ) / z) • (x-q)‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg nn.le hz.le), div_mul_eq_mul_div]
    apply (div_lt_iff₀ hz).2
    exact (mul_lt_mul_of_pos_left hxq nn).trans_le (by
      calc
        _ = (η * (n : ℝ)) * ρ := by ring
        _ ≤ z * ρ := mul_le_mul_of_nonneg_right hl hρ.le
        _ = _ := mul_comm z ρ)
  have memM : q + ((n : ℝ) / dm) • (x-q) ∈ F := by
    apply hball
    change dist (q + ((n : ℝ) / dm) • (x-q)) q < ρ
    rw [dist_eq_norm, add_sub_cancel_left]
    exact near dm pm lm
  have memP : q - ((n : ℝ) / dp) • (x-q) ∈ F := by
    apply hball
    change dist (q - ((n : ℝ) / dp) • (x-q)) q < ρ
    rw [dist_eq_norm, show q - ((n : ℝ) / dp) • (x-q) - q =
      -(((n : ℝ) / dp) • (x-q)) by abel, norm_neg]
    exact near dp pp lp
  refine ⟨hna, hbn, ?_, ?_⟩
  · change (fun i => ((k-a • g) i : ℝ)) ∈ dm • F
    refine Set.mem_smul_set.mpr ⟨_, memM, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Int.cast_sub,
      q, x, eq50FixedCellWeightedRaySlope, fixedCellRaySlope]
    field_simp [pm.ne', rr.ne', nn.ne']
    rw [em, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · change (fun i => ((b • g-k) i : ℝ)) ∈ dp • F
    refine Set.mem_smul_set.mpr ⟨_, memP, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub,
      q, x, eq50FixedCellWeightedRaySlope, fixedCellRaySlope]
    field_simp [pp.ne', rr.ne', nn.ne']
    rw [ep, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring

/-- Normalized finite two-sided noncollinear comparison on the original
weighted max. The only residuals are the actual lattice differences in
the original body supplied by the preceding interior calculation. -/
theorem eq50_fixed_cell_weighted_interior_ray_bracket {d r n a b : ℕ}
    {F : Set (Fin d → ℝ)} (cF : Convex ℝ F)
    (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hr : 0 < r) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (g k : LaurentModes d) (hk : k ∈ fixedCellLaurentGrade F n)
    {η ρ : ℝ} (he : 0 < η) (hρ : 0 < ρ)
    (hball : Metric.ball (eq50FixedCellWeightedRaySlope r g) ρ ⊆ F)
    (hclose : dist (eq50FixedCellWeightedRaySlope n k)
      (eq50FixedCellWeightedRaySlope r g) < η * ρ)
    (hle : (r : ℝ) * (a : ℝ) ≤ (1 - η) * (n : ℝ))
    (hge : (1 + η) * (n : ℝ) ≤ (r : ℝ) * (b : ℝ)) :
    let T := eq50FixedCellWeightedPrintedT F I w s
    let v := fun j : ℕ => T (r * j) (j • g) / ((r * j : ℕ) : ℝ)
    r * a < n ∧ n < r * b ∧
      k - a • g ∈ fixedCellLaurentGrade F (n-r * a) ∧
      b • g - k ∈ fixedCellLaurentGrade F (r * b-n) ∧
      (((r * b : ℕ) : ℝ) / (n : ℝ)) * v b ≤ T n k / (n : ℝ) ∧
      T n k / (n : ℝ) ≤ (((r * a : ℕ) : ℝ) / (n : ℝ)) * v a := by
  intro T v
  obtain ⟨hla, hlb, hm, hp⟩ :=
    eq50_fixed_cell_weighted_interior_residual_grades hr hn g k he hρ hball hclose hle hge
  have hgf : eq50FixedCellWeightedRaySlope r g ∈ F := hball (Metric.mem_ball_self hρ)
  have hga : a • g ∈ fixedCellLaurentGrade F (r * a) :=
    (eq50_fixed_cell_weighted_ray_slope_mem_iff (Nat.mul_pos hr ha) _).mp
      (by rwa [eq50_fixed_cell_weighted_ray_slope_constant hr ha])
  have lo : T (r * b) (b • g) ≤ T n k := by
    have h := eq50_fixed_cell_weighted_t_subadditive cF I w s hk hp
    rw [Nat.add_sub_of_le hlb.le, show k + (b • g-k) = b • g by abel] at h
    exact h.trans (add_le_of_nonpos_right (eq50_fixed_cell_weighted_t_linear_bounds I hw hs hp).2)
  have up : T n k ≤ T (r * a) (a • g) := by
    have h := eq50_fixed_cell_weighted_t_subadditive cF I w s hga hm
    rw [Nat.add_sub_of_le hla.le, show a • g + (k-a • g) = k by abel] at h
    exact h.trans (add_le_of_nonpos_right (eq50_fixed_cell_weighted_t_linear_bounds I hw hs hm).2)
  have nn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have cancel (j : ℕ) (hj : 0 < j) :
      (((r * j : ℕ) : ℝ) / (n : ℝ)) * v j = T (r * j) (j • g) / (n : ℝ) := by
    have rc : (↑(r * j) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hr hj) : (0 : ℝ) < ↑(r * j)).ne'
    change (((r * j : ℕ) : ℝ) / (n : ℝ)) * (T (r * j) (j • g) / ((r * j : ℕ) : ℝ)) = _
    rw [mul_comm, ← mul_div_assoc, div_mul_cancel₀ _ rc]
  refine ⟨hla, hlb, hm, hp, ?_, ?_⟩
  · rw [cancel b hb]
    exact div_le_div_of_nonneg_right lo nn.le
  · rw [cancel a ha]
    exact div_le_div_of_nonneg_right up nn.le

end C181Broader
