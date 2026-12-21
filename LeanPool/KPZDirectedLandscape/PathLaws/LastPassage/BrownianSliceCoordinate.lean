/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinate conversion for the normalized Brownian slice. -/

@[expose] public section

namespace PathLaws.DL

/-- The row center in `runs/DL-PUBLIC-SLICE-447/spec.md` satisfies
`Z(θ) = x + (y-x)*H/(H+r) + n^(1/3)*D*r/(2*(H+r)*N)`,
where `D = H+r+2*(y-x)*n^(-1/3)`, `N = n*(H+r)+1`, and
`θ = (n*H+1)/N`. -/
theorem brownian_slice_coordinate_center (n H r x y : ℝ)
    (hn : 0 < n) (hHr : H + r ≠ 0) (hN : n * (H + r) + 1 ≠ 0) :
    x + n ^ ((1 : ℝ) / 3) *
        ((H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) *
          ((n * H + 1) / (n * (H + r) + 1)) - H) / 2 =
      x + (y - x) * H / (H + r) +
        n ^ ((1 : ℝ) / 3) * (H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) * r /
          (2 * (H + r) * (n * (H + r) + 1)) := by
  -- The reciprocal cube-root factors cancel in the affine coordinate.
  have hp : n ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  have hp' : n ^ ((1 : ℝ) / 3) * n ^ (-(1 / 3 : ℝ)) = 1 := by
    convert hp using 1; norm_num
  -- Expand the row fraction and clear its two nonzero denominators.
  have hN' : (H + r) * n + 1 ≠ 0 := by simpa only [mul_comm] using hN
  field_simp [hHr, hN, hN']
  linear_combination 2 * H * (y - x) * (n * (H + r) + 1) * hp'

/-- The deterministic scale bounds in `runs/DL-PUBLIC-SLICE-447/spec.md`:
for `D = H+r+2*(y-x)*n^(-1/3)`, `N = n*(H+r)+1` and
`θ = (n*H+1)/N`, one has `D ≤ 6*b`, `n/N ≤ b`,
`min θ (1-θ) ≤ b*r`, and `|x+(y-x)*H/(H+r)-y| ≤ 2*b^2*r`. -/
theorem brownian_slice_coordinate_scale_bounds (b n H r x y : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hH : 1 / b ≤ H)
    (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b) :
    let D := H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let N := n * (H + r) + 1
    let θ := (n * H + 1) / N
    D ≤ 6 * b ∧ n / N ≤ b ∧ min θ (1 - θ) ≤ b * r ∧
      |x + (y - x) * H / (H + r) - y| ≤ 2 * b ^ 2 * r := by
  -- Positivity of the mesh and long duration gives positive denominators.
  have hn0 : 0 < n := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hT : 0 < H + r := by positivity
  have hN : 0 < n * (H + r) + 1 := by positivity
  have hbt : 1 ≤ b * (H + r) := by
    have h := (div_le_iff₀ hb).mp hH
    nlinarith
  have hNbound : n ≤ b * (n * (H + r) + 1) := by nlinarith
  have hnN : n / (n * (H + r) + 1) ≤ b := (div_le_iff₀ hN).2 hNbound
  -- The endpoint range and the decreasing negative power bound the duration.
  have hxy : |y - x| ≤ 2 * b := by
    have := abs_sub y x
    linarith
  have hp0 : 0 ≤ n ^ (-(1 : ℝ) / 3) := (Real.rpow_pos_of_pos hn0 _).le
  have hp1 : n ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hdiff : y - x ≤ 2 * b := (le_abs_self _).trans hxy
  have hD : H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 6 * b := by
    have hmul : (y - x) * n ^ (-(1 : ℝ) / 3) ≤ 2 * b := by
      calc
        _ ≤ (2 * b) * n ^ (-(1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hdiff hp0
        _ ≤ 2 * b := by nlinarith
    linarith
  -- The short-row fraction is `nr/N`, and `n/N ≤ b`.
  have hshort : 1 - (n * H + 1) / (n * (H + r) + 1) =
      n * r / (n * (H + r) + 1) := by
    field_simp
    ring
  have heta : min ((n * H + 1) / (n * (H + r) + 1))
      (1 - (n * H + 1) / (n * (H + r) + 1)) ≤ b * r := by
    calc
      _ ≤ 1 - (n * H + 1) / (n * (H + r) + 1) := min_le_right _ _
      _ = n * r / (n * (H + r) + 1) := hshort
      _ = (n / (n * (H + r) + 1)) * r := by ring
      _ ≤ b * r := mul_le_mul_of_nonneg_right hnN hr0.le
  -- The interpolated center is at distance `|y-x| * r/(H+r)` from y.
  have hinv : 1 / (H + r) ≤ b := (div_le_iff₀ hT).2 (by nlinarith [hbt])
  have hfr : x + (y - x) * H / (H + r) - y =
      (x - y) * r / (H + r) := by field_simp; ring
  have hfx : |x - y| ≤ 2 * b := by simpa only [abs_sub_comm] using hxy
  have hf : |x + (y - x) * H / (H + r) - y| ≤ 2 * b ^ 2 * r := by
    rw [hfr, abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hT]
    have hquot : |x - y| / (H + r) ≤ 2 * b ^ 2 := by
      calc
        _ ≤ (2 * b) / (H + r) := div_le_div_of_nonneg_right hfx hT.le
        _ = (2 * b) * (1 / (H + r)) := by ring
        _ ≤ (2 * b) * b := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 2 * b ^ 2 := by ring
    calc
      _ = (|x - y| / (H + r)) * r := by ring
      _ ≤ (2 * b ^ 2) * r := mul_le_mul_of_nonneg_right hquot hr0.le
  exact ⟨hD, hnN, heta, hf⟩

/-- The mesh and duration comparisons used in `runs/DL-PUBLIC-SLICE-447/spec.md`:
if `1/n ≤ r ≤ 2*b` and `1 ≤ n`, then
`n^(-2/3) ≤ r^(1/3)` and `r ≤ (2*b)^(2/3)*r^(1/3)`. -/
theorem brownian_slice_coordinate_power_bounds (b n r : ℝ)
    (hn : 1 ≤ n) (hr : 1 / n ≤ r) (hrb : r ≤ 2 * b) :
    n ^ (-(2 : ℝ) / 3) ≤ r ^ ((1 : ℝ) / 3) ∧
      r ≤ (2 * b) ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
  -- The mesh bound compares the inverse cube root to the duration cube root.
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hmesh := Real.rpow_le_rpow (one_div_pos.mpr hn0).le hr
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hinv : (1 / n) ^ ((1 : ℝ) / 3) = n ^ (-(1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow hn0.le]
    convert (Real.rpow_neg hn0.le ((1 : ℝ) / 3)).symm using 1; norm_num
  rw [hinv] at hmesh
  have hncomp : n ^ (-(2 : ℝ) / 3) ≤ n ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  -- Split `r` into its two-thirds and one-third powers and bound the first.
  have hpow := Real.rpow_le_rpow hr0.le hrb (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hsplit : r ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) = r := by
    rw [← Real.rpow_add hr0]
    norm_num
  constructor
  · exact hncomp.trans hmesh
  · calc
      r = r ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := hsplit.symm
      _ ≤ (2 * b) ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr0.le _)

/-- The exact row-center correction of `runs/DL-PUBLIC-SLICE-447/spec.md`
is bounded by `3*b^2*n^(-2/3)` when `D > 0`. -/
theorem brownian_slice_coordinate_center_bound (b n H r x y : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hH : 1 / b ≤ H)
    (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hD : 0 < H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) :
    |x + n ^ ((1 : ℝ) / 3) *
        ((H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) *
          ((n * H + 1) / (n * (H + r) + 1)) - H) / 2 -
      (x + (y - x) * H / (H + r))| ≤ 3 * b ^ 2 * n ^ (-(2 : ℝ) / 3) := by
  let D := H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let T := H + r
  let N := n * T + 1
  have hn0 : 0 < n := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hDr : 0 < D := hD
  have hs := brownian_slice_coordinate_scale_bounds b n H r x y hb hn hH hr hHr hx hy
  dsimp only at hs
  have hratio : r / T ≤ 1 := (div_le_one hT).2 (by dsimp [T]; linarith)
  have hpow : n * n ^ (-(2 : ℝ) / 3) = n ^ ((1 : ℝ) / 3) := by
    calc
      n * n ^ (-(2 : ℝ) / 3) = n ^ (1 : ℝ) * n ^ (-(2 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = n ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hn0]
        congr 1; norm_num
  -- Expand the exact identity and factor the correction into bounded ratios.
  rw [brownian_slice_coordinate_center n H r x y hn0 hT.ne' hN.ne']
  have heq : n ^ ((1 : ℝ) / 3) * D * r / (2 * T * N) =
      (D / 2) * (r / T) * (n / N) * n ^ (-(2 : ℝ) / 3) := by
    rw [← hpow]
    field_simp
  change |x + (y - x) * H / T + n ^ ((1 : ℝ) / 3) * D * r / (2 * T * N) -
    (x + (y - x) * H / T)| ≤ _
  rw [heq]
  have hnonneg : 0 ≤ (D / 2) * (r / T) * (n / N) * n ^ (-(2 : ℝ) / 3) := by positivity
  rw [show x + (y - x) * H / T +
      (D / 2) * (r / T) * (n / N) * n ^ (-(2 : ℝ) / 3) -
      (x + (y - x) * H / T) =
      (D / 2) * (r / T) * (n / N) * n ^ (-(2 : ℝ) / 3) by ring,
    abs_of_nonneg hnonneg]
  -- Apply the duration, row-count, and short-fraction bounds.
  calc
    _ ≤ (3 * b) * 1 * b * n ^ (-(2 : ℝ) / 3) := by
      gcongr
      · dsimp [D]; linarith [hs.1]
      · exact hs.2.1
    _ = 3 * b ^ 2 * n ^ (-(2 : ℝ) / 3) := by ring

/-- The row-center distance to `y` in `runs/DL-PUBLIC-SLICE-447/spec.md`
is at most `(3*b^2 + 2*b^2*(2*b)^(2/3))*r^(1/3)`. -/
theorem brownian_slice_coordinate_center_y (b n H r x y : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hH : 1 / b ≤ H)
    (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hD : 0 < H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) :
    |x + n ^ ((1 : ℝ) / 3) *
        ((H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) *
          ((n * H + 1) / (n * (H + r) + 1)) - H) / 2 - y| ≤
      (3 * b ^ 2 + 2 * b ^ 2 * (2 * b) ^ ((2 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by
  -- Combine the row correction with the distance of the interpolated center.
  have hn0 : 0 < n := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hrb : r ≤ 2 * b := by linarith
  have hs := brownian_slice_coordinate_scale_bounds b n H r x y hb hn hH hr hHr hx hy
  have hp := brownian_slice_coordinate_power_bounds b n r hn hr hrb
  have hc := brownian_slice_coordinate_center_bound b n H r x y hb hn hH hr hHr hx hy hD
  dsimp only at hs
  let z := x + n ^ ((1 : ℝ) / 3) *
    ((H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) *
      ((n * H + 1) / (n * (H + r) + 1)) - H) / 2
  let f := x + (y - x) * H / (H + r)
  change |z - y| ≤ _
  calc
    |z - y| ≤ |z - f| + |f - y| := abs_sub_le z f y
    _ ≤ 3 * b ^ 2 * n ^ (-(2 : ℝ) / 3) + 2 * b ^ 2 * r := add_le_add hc hs.2.2.2
    _ ≤ 3 * b ^ 2 * r ^ ((1 : ℝ) / 3) +
        2 * b ^ 2 * ((2 * b) ^ ((2 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) := by
      gcongr
      · exact hp.1
      · exact hp.2
    _ = (3 * b ^ 2 + 2 * b ^ 2 * (2 * b) ^ ((2 : ℝ) / 3)) * r ^ ((1 : ℝ) / 3) := by ring

/-- The cube-root radius conversion in `runs/DL-PUBLIC-SLICE-447/spec.md`:
if `n/N ≤ b` and `η ≤ b*r`, then
`n^(1/3)*η^(1/3)/N^(1/3) ≤ (b^2)^(1/3)*r^(1/3)`. -/
theorem brownian_slice_coordinate_radius_scale (b n N η r : ℝ)
    (hb : 0 ≤ b) (hn : 0 ≤ n) (hN : 0 < N) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hnN : n / N ≤ b) (hηr : η ≤ b * r) :
    n ^ ((1 : ℝ) / 3) * η ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) ≤
      (b ^ 2) ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
  -- Combine the three powers and bound their common base by `b^2*r`.
  have hbase : (n / N) * η ≤ b ^ 2 * r := by
    calc
      _ ≤ b * (b * r) := mul_le_mul hnN hηr hη (by positivity)
      _ = b ^ 2 * r := by ring
  have hp := Real.rpow_le_rpow (mul_nonneg (div_nonneg hn hN.le) hη) hbase
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (div_nonneg hn hN.le) hη, Real.div_rpow hn hN.le,
    Real.mul_rpow (sq_nonneg b) hr] at hp
  calc
    _ = (n ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) * η ^ ((1 : ℝ) / 3) := by ring
    _ ≤ _ := hp

/-- The spatial localization conversion in `runs/DL-PUBLIC-SLICE-447/spec.md`.
With `D = H+r+2*(y-x)*n^(-1/3)`, `N = n*(H+r)+1`,
`θ = (n*H+1)/N`, `η = min θ (1-θ)`,
`Z(v) = x+n^(1/3)*(D*v-H)/2`, and `F = x+(y-x)*H/(H+r)`,
one constant `K ≥ 1`, depending only on `b`, bounds `|Z(θ)-F|` by
`K*n^(-2/3)`, `|Z(θ)-y|` by `K*r^(1/3)`, and, for
`|v-θ| ≤ m*η^(1/3)/N^(1/3)`, bounds `|Z(v)-y|` by
`K*(m+1)*r^(1/3)`. -/
theorem brownian_slice_coordinate_localization (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n H r x y : ℝ,
      1 ≤ n → 1 / b ≤ H → 1 / n ≤ r → H + r ≤ 2 * b →
      |x| ≤ b → |y| ≤ b →
      0 < H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) →
      let D := H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
      let N := n * (H + r) + 1
      let θ := (n * H + 1) / N
      let η := min θ (1 - θ)
      let Z := fun v : ℝ => x + n ^ ((1 : ℝ) / 3) * (D * v - H) / 2
      let F := x + (y - x) * H / (H + r)
      |Z θ - F| ≤ K * n ^ (-(2 : ℝ) / 3) ∧
      |Z θ - y| ≤ K * r ^ ((1 : ℝ) / 3) ∧
      ∀ m v : ℝ, 0 ≤ m → v ∈ Set.Icc (0 : ℝ) 1 →
        |v - θ| ≤ m * η ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3) →
        |Z v - y| ≤ K * (m + 1) * r ^ ((1 : ℝ) / 3) := by
  let A := 3 * b ^ 2 + 2 * b ^ 2 * (2 * b) ^ ((2 : ℝ) / 3)
  let B := 3 * b * (b ^ 2) ^ ((1 : ℝ) / 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := 1 + A + B
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKA : A ≤ K := by dsimp [K]; linarith
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hKc : 3 * b ^ 2 ≤ K := by
    have ht : 0 ≤ 2 * b ^ 2 * (2 * b) ^ ((2 : ℝ) / 3) := by positivity
    dsimp [K, A]; linarith
  refine ⟨K, hK1, ?_⟩
  intro n H r x y hn hH hr hHr hx hy hD
  let D := H + r + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let N := n * (H + r) + 1
  let θ := (n * H + 1) / N
  let η := min θ (1 - θ)
  let Z := fun v : ℝ => x + n ^ ((1 : ℝ) / 3) * (D * v - H) / 2
  let F := x + (y - x) * H / (H + r)
  have hn0 : 0 < n := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (one_div_pos.mpr hb) hH
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hN : 0 < N := by dsimp [N]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : 0 ≤ 1 - θ := by
    dsimp [θ, N]
    apply sub_nonneg.mpr
    apply (div_le_one hN).2
    nlinarith
  have hη : 0 ≤ η := le_min hθ hθ1
  have hs := brownian_slice_coordinate_scale_bounds b n H r x y hb hn hH hr hHr hx hy
  dsimp only at hs
  have hc := brownian_slice_coordinate_center_bound b n H r x y hb hn hH hr hHr hx hy hD
  have hyc := brownian_slice_coordinate_center_y b n H r x y hb hn hH hr hHr hx hy hD
  have hscale := brownian_slice_coordinate_radius_scale b n N η r hb.le hn0.le hN hη hr0.le
    hs.2.1 hs.2.2.1
  -- The same constant absorbs both deterministic center estimates.
  refine ⟨?_, ?_, ?_⟩
  · exact hc.trans (mul_le_mul_of_nonneg_right hKc (Real.rpow_nonneg hn0.le _))
  · exact hyc.trans (mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hr0.le _))
  · intro m v hm _hv hv
    have hroot : 0 ≤ r ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hr0.le _
    have hnroot : 0 ≤ n ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
    have hdispeq : |Z v - Z θ| = (n ^ ((1 : ℝ) / 3) * D / 2) * |v - θ| := by
      have heq : Z v - Z θ = (n ^ ((1 : ℝ) / 3) * D / 2) * (v - θ) := by
        dsimp [Z]; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ n ^ ((1 : ℝ) / 3) * D / 2)]
    -- The affine slope times the normalized radius is of order `m*r^(1/3)`.
    have hdisp : |Z v - Z θ| ≤ B * m * r ^ ((1 : ℝ) / 3) := by
      rw [hdispeq]
      calc
        _ ≤ (3 * b) * (m * η ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) * n ^ ((1 : ℝ) / 3) := by
          have hD' : D / 2 ≤ 3 * b := by dsimp [D]; linarith [hs.1]
          have hfirst : D / 2 * n ^ ((1 : ℝ) / 3) ≤
              (3 * b) * n ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right hD' hnroot
          have hfactor : 0 ≤ 3 * b * n ^ ((1 : ℝ) / 3) := by positivity
          have hmul := mul_le_mul hfirst hv (abs_nonneg (v - θ)) hfactor
          nlinarith only [hmul]
        _ = (3 * b) * m * (n ^ ((1 : ℝ) / 3) * η ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ (3 * b) * m * ((b ^ 2) ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)) := by
          gcongr
        _ = B * m * r ^ ((1 : ℝ) / 3) := by dsimp [B]; ring
    calc
      |Z v - y| ≤ |Z v - Z θ| + |Z θ - y| := abs_sub_le _ _ _
      _ ≤ B * m * r ^ ((1 : ℝ) / 3) + A * r ^ ((1 : ℝ) / 3) := add_le_add hdisp hyc
      _ ≤ K * m * r ^ ((1 : ℝ) / 3) + K * r ^ ((1 : ℝ) / 3) := by gcongr
      _ = K * (m + 1) * r ^ ((1 : ℝ) / 3) := by ring

end PathLaws.DL
end
