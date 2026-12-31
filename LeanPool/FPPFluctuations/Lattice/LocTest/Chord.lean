/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Space.FloorVertex
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Reduction.Transport

/-! Rounding a subdivided chord adds a bounded error per piece. -/

@[expose] public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- Linear interpolation between two lattice points, before rounding. -/
noncomputable def locTestChord (x y : Vertex 1) (t : ℝ) : Pt 1 :=
  point x + t • (point y - point x)

theorem locTest_chord_sub (x y : Vertex 1) (t u : ℝ) :
    locTestChord x y u - locTestChord x y t = (u - t) • (point y - point x) := by
  rw [locTestChord, locTestChord, add_sub_add_left_eq_sub, sub_smul]

theorem locTest_chord_dist (x y : Vertex 1) {t u : ℝ} (htu : t ≤ u) :
    ‖locTestChord x y u - locTestChord x y t‖ = (u - t) * ‖point y - point x‖ := by
  rw [locTest_chord_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htu)]

theorem locTest_chord_round_le (w : Pt 1) : ‖point (floorVertex w) - w‖ ≤ 2 := by
  refine (CurvatureVariance.Paper.Proofs.Reduction.norm_point_floorVertex_sub_le w).trans ?_
  norm_num

private theorem locTest_sub_sub_sub (a b c d : Pt 1) :
    a - b = (a - c) + (c - d) + (d - b) := by abel

theorem locTest_chord_rounded_dist_le (x y : Vertex 1) {t u : ℝ} (htu : t ≤ u) :
    ‖point (floorVertex (locTestChord x y u)) - point (floorVertex (locTestChord x y t))‖ ≤
      (u - t) * ‖point y - point x‖ + 4 := by
  let c := locTestChord x y u
  let d := locTestChord x y t
  rw [locTest_sub_sub_sub _ _ c d]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  rw [norm_sub_rev d, locTest_chord_dist x y htu]
  linarith only [locTest_chord_round_le c, locTest_chord_round_le d]

theorem locTest_chord_rounded_cost_le {μ : PtNorm 1} {B : ℝ} (hB : 0 ≤ B)
    (hμ : ∀ w : Pt 1, μ.val w ≤ B * ‖w‖) (x y : Vertex 1) {t u : ℝ} (htu : t ≤ u) :
    μ.val (point (floorVertex (locTestChord x y u)) - point (floorVertex (locTestChord x y t))) ≤
      (u - t) * μ.val (point y - point x) + 4 * B := by
  let c := locTestChord x y u
  let d := locTestChord x y t
  have hc := (hμ (point (floorVertex c) - c)).trans
    (mul_le_mul_of_nonneg_left (locTest_chord_round_le c) hB)
  have hd : μ.val (d - point (floorVertex d)) ≤ B * 2 :=
    (hμ (d - point (floorVertex d))).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact locTest_chord_round_le d) hB)
  have hmid : μ.val (c - d) = (u - t) * μ.val (point y - point x) := by
    dsimp [c, d]
    rw [locTest_chord_sub, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr htu)]
  rw [locTest_sub_sub_sub _ _ c d]
  refine (map_add_le_add μ.val _ _).trans
    ((add_le_add (map_add_le_add μ.val _ _) (le_refl _)).trans ?_)
  linarith only [hc, hd, hmid]

theorem locTest_chord_rounded_ball_le {p x y : Vertex 1} {r t : ℝ}
    (hx : ‖point x - point p‖ ≤ r) (hy : ‖point y - point p‖ ≤ r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖point (floorVertex (locTestChord x y t)) - point p‖ ≤ r + 2 := by
  have hline : locTestChord x y t - point p =
      (1 - t) • (point x - point p) + t • (point y - point p) := by
    simp only [locTestChord, sub_smul, one_smul, smul_sub]
    abel
  have hconv : ‖locTestChord x y t - point p‖ ≤ r := by
    rw [hline]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁), Real.norm_of_nonneg ht₀]
    calc
      _ ≤ (1 - t) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁))
          (mul_le_mul_of_nonneg_left hy ht₀)
      _ = r := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (locTestChord x y t) _).trans
    (by linarith only [locTest_chord_round_le (locTestChord x y t), hconv])

theorem locTest_chord_rounded_fst (x y : Vertex 1) (t : ℝ) :
    ↑(floorVertex (locTestChord x y t)).1 ≤ (x.1 : ℝ) + t * ((y.1 : ℝ) - x.1) ∧
      (x.1 : ℝ) + t * ((y.1 : ℝ) - x.1) < ↑(floorVertex (locTestChord x y t)).1 + 1 := by
  change (↑⌊(x.1 : ℝ) + t * ((y.1 : ℝ) - x.1)⌋ : ℝ) ≤ _ ∧
    _ < (↑⌊(x.1 : ℝ) + t * ((y.1 : ℝ) - x.1)⌋ : ℝ) + 1
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- The uniform estimate on lattice displacements extends to the plane by resolving
a vector along the two coordinate axes. -/
theorem locTest_norm_le_of_lattice {μ : PtNorm 1} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : Vertex 1, μ.val (point y - point x) ≤ B * ‖point y - point x‖)
    (w : Pt 1) : μ.val w ≤ (2 * B) * ‖w‖ := by
  let e : Vertex 1 := (1, 0)
  let f : Vertex 1 := (0, Pi.single 0 1)
  have he : μ.val (point e) ≤ B := by
    simpa only [point_zero, sub_zero, show ‖point e‖ = 1 from norm_point_longitudinal, mul_one]
      using h 0 e
  have hf : μ.val (point f) ≤ B := by
    simpa only [point_zero, sub_zero, show ‖point f‖ = 1 from norm_point_transverse 0, mul_one]
      using h 0 f
  have hw : w = w.fst • point e + (w.snd 0) • point f := by
    apply pt_ext
    · simp [e, f]
    · ext j
      fin_cases j
      simp [e, f, point, transversePoint]
  calc
    μ.val w ≤ μ.val (w.fst • point e) + μ.val ((w.snd 0) • point f) := by
      conv_lhs => rw [hw]
      exact map_add_le_add μ.val _ _
    _ ≤ |w.fst| * B + |w.snd 0| * B := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hf (abs_nonneg _))
    _ ≤ (2 * B) * ‖w‖ := by
      nlinarith only [mul_le_mul_of_nonneg_right (stripCompare_abs_fst_le_norm w) hB,
        mul_le_mul_of_nonneg_right (stripCompare_abs_snd_le_norm w) hB]

end FPPLattice
