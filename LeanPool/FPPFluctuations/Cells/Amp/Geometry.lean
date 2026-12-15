/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.TreeGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.ChainStraight
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Chain
import Mathlib.Tactic.Positivity

/-! # Geometry of the cells used to cut a passage path -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open IsotropicVariance.Paper.Proofs
open FPPFluctuations.Strip

namespace FPPFluctuations.Cells

theorem amp_dist_sq (x y : Pt 1) :
    dist y x ^ 2 = (Pt.lon y - Pt.lon x) ^ 2 + (trv y - trv x) ^ 2 := by
  rw [dist_eq_norm, Profiles.norm_sq_eq_lon_tr, Pt.lon_sub, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one, Pt.tr_sub, PiLp.sub_apply]
  rfl

theorem amp_axis_mem (t w : ℝ) (hw : 0 ≤ w) :
    t • (e₁ : Pt 1) ∈ vseg t 0 w := by
  refine ⟨by rw [Pt.lon_smul, Pt.lon_e₁, mul_one], ?_⟩
  simp [trv, Pt.tr, e₁, show 0 ≤ w / 2 by positivity]

theorem amp_axis_step_dist (t a : ℝ) (ha : 0 ≤ a) :
    dist (t • (e₁ : Pt 1)) ((t + a) • e₁) = a := by
  rw [dist_comm, dist_eq_norm, ← sub_smul, add_sub_cancel_left, norm_smul, norm_e₁,
    mul_one, Real.norm_eq_abs, abs_of_nonneg ha]

/-- The nearest transverse lattice index puts the point in a closed cell. -/
theorem amp_exists_cell {w t : ℝ} (hw : 0 < w) (x : Pt 1) (hx : Pt.lon x = t) :
    ∃ j : ℤ, x ∈ vseg t (j * w) w := by
  refine ⟨⌊trv x / w + 1 / 2⌋, hx, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Int.floor_le (trv x / w + 1 / 2)
    have h' := (le_div_iff₀ hw).mp (show (↑⌊trv x / w + 1 / 2⌋ : ℝ) - 1 / 2 ≤ trv x / w by linarith)
    linarith
  · have h := Int.lt_floor_add_one (trv x / w + 1 / 2)
    have h' := (div_lt_iff₀ hw).mp
      (show trv x / w < (↑⌊trv x / w + 1 / 2⌋ : ℝ) + 1 / 2 by linarith)
    linarith

private theorem amp_cell_transverse {t a w : ℝ} {j k : ℤ} {x y : Pt 1}
    (hx : x ∈ vseg t (j * w) w) (hy : y ∈ vseg (t + a) (k * w) w) :
    |(trv y - trv x) - ((k - j : ℤ) : ℝ) * w| ≤ w := by
  have h := abs_add_le (trv y - (k : ℝ) * w) (-(trv x - (j : ℝ) * w))
  rw [abs_neg] at h
  have he : trv y - trv x - ((k - j : ℤ) : ℝ) * w =
      (trv y - (k : ℝ) * w) + -(trv x - (j : ℝ) * w) := by push_cast; ring
  rw [he]
  exact h.trans (by linarith only [hx.2, hy.2])

private theorem amp_cell_transverse_bounds {t a w : ℝ} {j k : ℤ} {x y : Pt 1}
    (hx : x ∈ vseg t (j * w) w) (hy : y ∈ vseg (t + a) (k * w) w) :
    |((k - j : ℤ) : ℝ)| * w ≤ |trv y - trv x| + w ∧
      |trv y - trv x| ≤ |((k - j : ℤ) : ℝ)| * w + w := by
  have hxy := amp_cell_transverse hx hy
  have hw : 0 ≤ w := (abs_nonneg _).trans hxy
  constructor
  · have hh := abs_add_le (trv y - trv x) (-((trv y - trv x) - ((k - j : ℤ) : ℝ) * w))
    rw [abs_neg, show trv y - trv x + -(trv y - trv x - ((k - j : ℤ) : ℝ) * w) =
      ((k - j : ℤ) : ℝ) * w by ring, abs_mul, abs_of_nonneg hw] at hh
    exact hh.trans (add_le_add_right hxy _)
  · have hh := abs_add_le (((k - j : ℤ) : ℝ) * w)
      ((trv y - trv x) - ((k - j : ℤ) : ℝ) * w)
    rw [add_sub_cancel, abs_mul, abs_of_nonneg hw] at hh
    exact hh.trans (add_le_add_right hxy _)

/-- In the bounded-slope regime, Euclidean curvature pays a linear penalty in the
absolute difference of the two integer indices, with a constant error in units of Q. -/
theorem amp_cell_dist_short {t a w Q B : ℝ} {j k : ℤ} {x y : Pt 1}
    (ha : 0 < a) (hw : 0 ≤ w) (hwa : w ≤ a) (hB : 0 ≤ B) (hwQ : w ^ 2 = a * Q)
    (hx : x ∈ vseg t (j * w) w) (hy : y ∈ vseg (t + a) (k * w) w)
    (hshort : |((k - j : ℤ) : ℝ)| * w ≤ B * a) :
    dist y x ≤ (B + 2) * a ∧
      a + Q / (B + 3) * (|((k - j : ℤ) : ℝ)| - 2) ≤ dist y x := by
  let d := |((k - j : ℤ) : ℝ)|
  let z := |trv y - trv x|
  obtain ⟨hdz, hzd⟩ := amp_cell_transverse_bounds hx hy
  change d * w ≤ z + w at hdz
  change z ≤ d * w + w at hzd
  change d * w ≤ B * a at hshort
  have hd2 : dist y x ^ 2 = a ^ 2 + z ^ 2 := by
    rw [amp_dist_sq, hy.1, hx.1, add_sub_cancel_left]
    dsimp [z]
    rw [sq_abs]
  have hz : 0 ≤ z := abs_nonneg _
  have hdist : a ≤ dist y x := by
    have h := Infra.Slab.abs_lon_sub_le y x
    rwa [hy.1, hx.1, add_sub_cancel_left, abs_of_pos ha] at h
  have hsum : dist y x ≤ a + z := by
    nlinarith only [hd2, dist_nonneg (x := y) (y := x), ha, hz, mul_nonneg ha.le hz]
  have hzs : z ≤ (B + 1) * a := by
    linarith only [hzd, hshort, hwa, show (B + 1) * a = B * a + a by ring]
  have hup : dist y x ≤ (B + 2) * a := by
    linarith only [hsum, hzs, show (B + 2) * a = (B + 1) * a + a by ring]
  refine ⟨hup, ?_⟩
  have hquad : a * (Q * (d - 2)) ≤ z ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hdz hw
    have hh' : d * w ^ 2 ≤ z * w + w ^ 2 := by nlinarith only [hh]
    rw [hwQ] at hh'
    nlinarith only [hh', hwQ, sq_nonneg (z - w), sq_nonneg z, sq_nonneg w]
  have hprod := mul_le_mul_of_nonneg_right
    (show dist y x + a ≤ (B + 3) * a by
      linarith only [hup, show (B + 3) * a = (B + 2) * a + a by ring])
    (sub_nonneg.mpr hdist)
  have hkey : a * (Q * (d - 2)) ≤ a * ((B + 3) * (dist y x - a)) := by
    nlinarith only [hprod, hquad, hd2]
  have hcancel := (mul_le_mul_iff_right₀ ha).mp hkey
  have hdiv : Q / (B + 3) * (d - 2) ≤ dist y x - a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < B + 3 by positivity)]
    simpa only [mul_comm (B + 3)] using hcancel
  linarith only [hdiv]

open IsotropicVariance.Infra.TimeConstant in
/-- For steep displacements the lower density bound pays for the step and its penalty. -/
theorem amp_passTime_ge_of_steep {m M t a w Q : ℝ} (X : Setting 1)
    (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (ω : X.Ω) (ha : 0 < a) (hw : w ≤ a) (hq : Q ≤ w) {j k : ℤ} {x y : Pt 1}
    (hx : x ∈ vseg t (j * w) w) (hy : y ∈ vseg (t + a) (k * w) w)
    (hsteep : (4 + 4 / m) * a < |((k - j : ℤ) : ℝ)| * w) :
    a + m / 4 * Q * |((k - j : ℤ) : ℝ)| ≤ X.passTime ω x y := by
  let d := |((k - j : ℤ) : ℝ)|
  let z := |trv y - trv x|
  have hdz : d * w ≤ z + w := (amp_cell_transverse_bounds hx hy).1
  have hd2 := amp_dist_sq x y
  rw [← sq_abs (trv y - trv x)] at hd2
  have hzd : z ≤ dist y x := by
    dsimp [z]
    nlinarith only [hd2, sq_nonneg (Pt.lon y - Pt.lon x), dist_nonneg (x := y) (y := x),
      abs_nonneg (trv y - trv x)]
  have hp := (passage_bounds hm.le (hρ ω) x y).1
  change m * dist x y ≤ X.passTime ω x y at hp
  rw [dist_comm] at hp
  have hh := mul_lt_mul_of_pos_left hsteep hm
  have he : m * ((4 + 4 / m) * a) = (4 * m + 4) * a := by field_simp
  rw [he] at hh
  have h₁ := mul_le_mul_of_nonneg_left hdz hm.le
  have h₂ := mul_le_mul_of_nonneg_left hzd hm.le
  have h₃ := mul_le_mul_of_nonneg_left hw hm.le
  have h₄ : m * (d * Q) ≤ m * (d * w) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (abs_nonneg _)) hm.le
  have h₅ := mul_nonneg hm.le ha.le
  change (4 * m + 4) * a < m * (d * w) at hh
  change a + m / 4 * Q * d ≤ _
  nlinarith only [hh, h₁, h₂, h₃, h₄, h₅, hp, ha]

/-- Ordered hits give a row of cells whose endpoint passage times sum to within one
of the full passage time. -/
theorem amp_exists_cut_cells (X : Setting 1) (ω : X.Ω) {n : ℕ} (hn : 1 ≤ n)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∃ (x : Fin (n + 1) → Pt 1) (j : Fin (n + 1) → ℤ),
      j 0 = 0 ∧ (∀ i : Fin (n + 1), x i ∈ vseg ((i : ℝ) * a) (j i * w) w) ∧
      (∑ i : Fin n, X.passTime ω (x i.castSucc) (x i.succ)) ≤ X.TRV (n * a) ω + 1 := by
  obtain ⟨γ, hγ, _⟩ := SlabComparison.exists_oneOptimal_lipschitz X ω 0
    (0 + (n * a) • e₁)
  obtain ⟨t, ht0, htn, hmono, ht⟩ := SlabComparison.exists_ordered_hyperplane_hits n hn ha 0 γ
  let x : Fin (n + 1) → Pt 1 := fun i => γ.toFun (t i)
  have hxl (i : Fin (n + 1)) : Pt.lon (x i) = (i : ℝ) * a := by
    simpa only [x, Pt.lon_zero, zero_add, min_eq_left (show (i : ℕ) ≤ n by omega)] using (ht i).2
  have hx0 : x 0 = 0 := by simp [x, ht0, γ.map_zero]
  have hcells (i : Fin (n + 1)) : ∃ j : ℤ, (i = 0 → j = 0) ∧
      x i ∈ vseg ((i : ℝ) * a) (j * w) w := by
    by_cases hi : i = 0
    · refine ⟨0, fun _ => rfl, ?_⟩
      subst i
      simpa only [hx0, Fin.val_zero, Nat.cast_zero, Int.cast_zero, zero_mul, zero_smul] using
        amp_axis_mem 0 w hw.le
    · obtain ⟨j, hj⟩ := amp_exists_cell hw (x i) (hxl i)
      exact ⟨j, fun h => (hi h).elim, hj⟩
  choose j hj using hcells
  refine ⟨x, j, (hj 0).1 rfl, fun i => (hj i).2, ?_⟩
  have h := SlabComparison.ordered_passTime_sum_le_add_one X ω γ.toRectifiable hγ t
    (fun i => (ht i).1) hmono n
  simpa only [x, Fin.val_castSucc, Fin.val_succ, SlabComparison.lip_toRectifiable_apply,
    ht0, htn, γ.map_zero, γ.map_one, zero_add, Setting.TRV] using h

end FPPFluctuations.Cells
