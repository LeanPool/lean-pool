/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.LBins

/-! A positive moving-bin contrast gives inverse width, not merely a
logarithm. The logarithmic cost term is strictly lower order at fine mesh. -/

@[expose] public section
noncomputable section
namespace A62U12
theorem coarse_gap {g X Y : ℝ} (hg : 0 < g) (hx : X ≤ g / 16) (hy : 9 * g / 16 ≤ Y) :
    g/4 ≤ gap Y X^2 := by
  have hs := Real.sq_sqrt hg.le
  have hl : Real.sqrt X ≤ Real.sqrt g / 4 := by
    apply (Real.sqrt_le_iff).mpr; constructor
    · positivity
    · nlinarith
  have hh : 3*Real.sqrt g/4 ≤ Real.sqrt Y := by
    apply (Real.le_sqrt (by positivity) (by linarith : 0 ≤ Y)).mpr
    nlinarith
  have hgap : Real.sqrt g/2 ≤ gap Y X := (show Real.sqrt g/2 ≤
    Real.sqrt Y - Real.sqrt X by linarith).trans (le_max_left _ _)
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt g/2) hgap 2]

theorem edge_inverse_width {u m B s X Y I : ℝ} (hu : 0 < u) (hm : 0 < m) (hs : 0 < s)
    (hBs : 2 * s ≤ B) (hx : X ≤ u * m * s / 16) (hy : 9 * (u * m * s) / 16 ≤ Y)
    (hedge : (2 * B * (B - s) / (u * s ^ 2)) * (gap Y X) ^ 2 ≤ I) : B ^ 2 * m / (4 * s) ≤ I := by
  have hB : 0 < B := by linarith
  have hg := coarse_gap (mul_pos (mul_pos hu hm) hs) hx hy
  have hfactor : 0 ≤ 2 * B * (B - s) / (u * s ^ 2) := by
    have hdiff : 0 ≤ B - s := by linarith
    positivity
  have hbase := (mul_le_mul_of_nonneg_left hg hfactor).trans hedge
  have hred : B ^ 2 * m / (4 * s) ≤ 2 * B * (B - s) / (u * s ^ 2) * (u * m * s / 4) := by
    field_simp [hs.ne', hu.ne'];
    nlinarith [mul_nonneg (sub_nonneg.mpr hBs)
        (mul_nonneg (mul_nonneg hB.le hm.le) (mul_nonneg hu.le hs.le))]
  exact hred.trans hbase

theorem log_remainder_domination {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s*(1+Real.log (1/s)) ≤ 3*Real.sqrt s := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r^2=s := Real.sq_sqrt hs.le
  have hr1 : r ≤ 1 := by exact (Real.sqrt_le_one.mpr hs1)
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
  have he : Real.log (1/s) = 2*Real.log (1/r) := by
    rw [← hr2,← one_div_pow,Real.log_pow]; norm_num
  change s*(1+Real.log (1/s)) ≤ 3*r
  rw [he,← hr2]
  have h := mul_le_mul_of_nonneg_left hlog (sq_nonneg r)
  have hi : r^2*(1/r-1)=r-r^2 := by field_simp
  rw [hi] at h; nlinarith [sq_nonneg r]

theorem inverse_cost_after_log {p q s σ : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsmall : 6 * q * Real.sqrt s ≤ p)
    (hbudget : p / s - q * (1 + Real.log (1 / s)) ≤ σ) :
    p/(2*s) ≤ σ := by
  have h := mul_le_mul_of_nonneg_left (log_remainder_domination hs hs1) hq
  have hh := mul_le_mul_of_nonneg_right hbudget hs.le
  field_simp [hs.ne'] at hh ⊢
  nlinarith
end A62U12
