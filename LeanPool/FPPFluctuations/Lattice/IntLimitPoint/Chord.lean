/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Tactic.Linarith

/-! Rounding the chord used for the fixed-point upper estimate in intrinsic.tex, lines 223–229. -/

public section

namespace FPPLattice

open CurvatureVariance

theorem intPoint_duration_bounds {h : ℚ} (hh : 0 < (h : ℝ)) (n : ℕ) :
    (intDuration h n : ℝ) ≤ (h : ℝ) * n ∧
      (h : ℝ) * n - 1 < (intDuration h n : ℝ) := by
  have hf : 0 ≤ ⌊(h : ℝ) * n⌋ := Int.floor_nonneg.mpr (mul_nonneg hh.le (Nat.cast_nonneg _))
  have hm : (intDuration h n : ℤ) = ⌊(h : ℝ) * n⌋ := Int.toNat_of_nonneg hf
  have hm' : (intDuration h n : ℝ) = (⌊(h : ℝ) * n⌋ : ℤ) := by exact_mod_cast hm
  rw [hm']
  exact ⟨Int.floor_le _, by linarith only [Int.lt_floor_add_one ((h : ℝ) * n)]⟩

theorem intPoint_timeFactor_monoOn : MonotoneOn intTimeFactor (Set.Ici 0) := by
  intro r hr s _ hrs
  unfold intTimeFactor
  split_ifs with h₁ h₂ h₂
  · exact Real.rpow_le_rpow hr hrs (by norm_num)
  · calc
      _ ≤ (1 : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hr h₁ (by norm_num)
      _ = Real.sqrt 1 := by simp
      _ ≤ _ := Real.sqrt_le_sqrt (le_of_not_ge h₂)
  · exact (h₁ (hrs.trans h₂)).elim
  · exact Real.sqrt_le_sqrt hrs

theorem intPoint_timeFactor_pos {h : ℝ} (hh : 0 < h) : 0 < intTimeFactor h := by
  unfold intTimeFactor
  split <;> positivity

private theorem intPoint_pt2_sub (a b c d : ℝ) :
    pt2 a b - pt2 c d = (a - c) • pt2 1 0 + (b - d) • pt2 0 1 := by
  rw [apGeom_pt2_smul, apGeom_pt2_smul]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change a - c = (a - c) * 1 + (b - d) * 0
    ring
  · apply PiLp.ext
    intro i
    change b - d = (a - c) * 0 + (b - d) * 1
    ring

private theorem intPoint_norm_le (μ : PtNorm 1) (a b c d : ℝ) :
    μ.val (pt2 a b) ≤ μ.val (pt2 c d) +
      (|a - c| * μ.val (pt2 1 0) + |b - d| * μ.val (pt2 0 1)) := by
  have h := le_abs_self (μ.val (pt2 a b) - μ.val (pt2 c d))
  have h' := μ.val.norm_sub_map_le_sub (pt2 a b) (pt2 c d)
  rw [Real.norm_eq_abs, intPoint_pt2_sub] at h'
  have h'' := map_add_le_add μ.val ((a - c) • pt2 1 0) ((b - d) • pt2 0 1)
  simp only [map_smul_eq_mul, Real.norm_eq_abs] at h''
  linarith only [h, h', h'']

theorem intPoint_rounded_norm (μ : PtNorm 1) {n q w t H d : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hw : 0 < w) (hH : 0 < H) (hd : |d| ≤ H)
    (ht : |t| ≤ 1) (heq : n * secondDiff μ t (w / n) = q)
    (m : ℕ) (hm : 0 < (m : ℝ)) (hmerr : |(m : ℝ) - n * H| ≤ 1) :
    let j := round (t * (m : ℝ) + w * d)
    (m : ℝ) * slopeCost μ ((j : ℝ) / m) ≤
      scLinear μ t (symmSecant μ t (w / n)) (vtx m j - vtx 0 0) + q * H +
        (μ.val (pt2 1 0) + 2 * μ.val (pt2 0 1) + |slopeCost μ t|) := by
  intro j
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let b := symmSecant μ t (w / n)
  have hb : |b| ≤ V := intCut_abs_secant_le μ t (div_pos hw hn)
  have hj : |(j : ℝ) - (t * (m : ℝ) + w * d)| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hty : |t * ((m : ℝ) - n * H)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hmerr (abs_nonneg _) zero_le_one
  have hy : |(j : ℝ) - (t * (n * H) + w * d)| ≤ 3 / 2 := by
    rw [show (j : ℝ) - (t * (n * H) + w * d) =
      ((j : ℝ) - (t * (m : ℝ) + w * d)) + t * ((m : ℝ) - n * H) by ring]
    exact (abs_add_le ..).trans (by linarith only [hj, hty])
  have hd' : |d / H| ≤ 1 := by simpa only [abs_div, abs_of_pos hH, div_le_one hH] using hd
  have hsec : 0 < secondDiff μ t (w / n) := by
    rw [← mul_pos_iff_of_pos_left hn, heq]
    exact hq
  have hr := int_reduced_norm μ hn hq hw hH t d heq
  have hbound := le_trans (le_abs_self _)
    (((reducedSlopeCost_bounds μ (div_pos hw hn) hsec).2.2.2.1 _ hd').trans hd')
  have hnorm : μ.val (pt2 (n * H) (t * (n * H) + w * d)) ≤
      n * H * slopeCost μ t + b * (w * d) + q * H := by
    have hh := mul_le_mul_of_nonneg_left hbound hH.le
    rw [mul_one, ← hr] at hh
    have hh' := (div_le_iff₀ hq).mp hh
    change _ - (n * H * slopeCost μ t + b * (w * d)) ≤ H * q at hh'
    linarith only [hh', mul_comm H q]
  have hround := intPoint_norm_le μ m j (n * H) (t * (n * H) + w * d)
  have hxnorm := mul_le_mul_of_nonneg_right hmerr (apply_nonneg μ.val (pt2 1 0))
  have hynorm := mul_le_mul_of_nonneg_right hy hV
  have ha : (n * H - (m : ℝ)) * slopeCost μ t ≤ |slopeCost μ t| := by
    calc
      _ ≤ |(n * H - (m : ℝ)) * slopeCost μ t| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_sub_comm (n * H)]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmerr (abs_nonneg (slopeCost μ t))
  have hc : b * (w * d - ((j : ℝ) - t * m)) ≤ V / 2 := by
    calc
      _ ≤ |b * (w * d - ((j : ℝ) - t * m))| := le_abs_self _
      _ = |b| * |(j : ℝ) - (t * m + w * d)| := by
        rw [abs_mul, abs_sub_comm (w * d)]
        congr 2
        ring
      _ ≤ V / 2 := by
        simpa only [mul_one_div] using mul_le_mul hb hj (abs_nonneg _) hV
  have hpt : μ.val (pt2 m (j : ℝ)) = (m : ℝ) * slopeCost μ ((j : ℝ) / m) := by
    have e : (m : ℝ) • pt2 1 ((j : ℝ) / m) = pt2 m (j : ℝ) := by
      rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hm.ne']
    rw [← e, map_smul_eq_mul, Real.norm_of_nonneg hm.le]
    rfl
  rw [hpt] at hround
  have hlin : scLinear μ t b (vtx m j - vtx 0 0) =
      (m : ℝ) * slopeCost μ t + b * ((j : ℝ) - t * m) := by
    simp [scLinear, vtx]
  rw [hlin]
  change _ ≤ _ + _ + (μ.val (pt2 1 0) + 2 * V + _)
  linarith only [hround, hxnorm, hynorm, hnorm, ha, hc]

end FPPLattice
