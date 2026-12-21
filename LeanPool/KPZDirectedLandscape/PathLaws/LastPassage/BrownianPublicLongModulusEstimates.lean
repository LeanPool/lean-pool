/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLogTimeCellTail
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicCellOscillation

/-! # Brownian public long modulus estimates -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- The long-prefix duration stays positive on the full spatial window; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_window_duration_lower
    (b n H x y ε w : ℝ) (hb : 0 < b) (hn : 0 < n)
    (hH : 1 / b ≤ H) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hε : ε ≤ 1) (hw : |w - y| ≤ ε)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)) :
    1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3) := by
  -- Bound the distance from the origin by the two compact coordinates and the window radius.
  have hwx : -(2 * b + 1) ≤ w - x := by
    have h₁ := (abs_le.mp hx).2
    have h₂ := (abs_le.mp hy).1
    have h₃ := (abs_le.mp hw).1
    linarith
  -- Apply the explicit lower-scale guarantee to the worst possible duration shift.
  have hp : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn.le _
  have hwx₀ : 0 ≤ w - x + (2 * b + 1) := by linarith
  have hmul := mul_nonneg hwx₀ hp
  have heq : 1 / b = 2 * (1 / (2 * b)) := by field_simp
  linarith

/-- The number of rows divided by the scaling parameter is uniformly bounded;
see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_row_ratio_bound
    (b n H p : ℝ) (hn : 1 ≤ n) (hH : H ≤ 2 * b)
    (hp : p = n * H + 1) : p / n ≤ 2 * b + 1 := by
  -- The row-count correction is at most one after dividing by n.
  have hnpos : 0 < n := by linarith
  apply (div_le_iff₀ hnpos).2
  rw [hp]
  nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hH)]

/-- The duration increment lies in the scale required by
`brownian_bulk_increment_general_strict_tail`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_increment_scale
    (b n H p V d : ℝ) (hb : 0 < b) (hn : 1 ≤ n) (hp0 : 0 < p)
    (hH : H ≤ 2 * b) (hp : p = n * H + 1)
    (hV : 1 / (2 * b) ≤ V) (hd : d ≤ 2) :
    2 * n ^ (-(1 : ℝ) / 3) * d ≤
      (8 * b * (2 * b + 1) ^ ((1 : ℝ) / 3)) * V * p ^ (-(1 : ℝ) / 3) := by
  -- Compare the row count and n at one-third power.
  have hn0 : 0 < n := by linarith
  have hratio := brownian_public_long_row_ratio_bound b n H p hn hH hp
  have hpow := Real.rpow_le_rpow (div_nonneg hp0.le hn0.le) hratio
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  have hpn : n ^ (-(1 : ℝ) / 3) ≤
      (2 * b + 1) ^ ((1 : ℝ) / 3) * p ^ (-(1 : ℝ) / 3) := by
    rw [Real.div_rpow hp0.le hn0.le] at hpow
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hn0.le,
      Real.rpow_neg hp0.le]
    have hpp : 0 < p ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hp0 _
    have hnn : 0 < n ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn0 _
    field_simp at hpow ⊢
    nlinarith
  -- The window has width at most two and V is bounded below.
  have hC : 0 ≤ (2 * b + 1) ^ ((1 : ℝ) / 3) * p ^ (-(1 : ℝ) / 3) := by positivity
  have hq : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hVone : 1 ≤ 2 * b * V := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * b)).1 hV
    nlinarith
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hd),
    mul_nonneg hC (sub_nonneg.mpr hVone)]

/-- Rationalizing square roots bounds a change of slope by the change in their
squares; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_sqrt_difference (a z : ℝ) (ha : 0 ≤ a) (hz : 0 < z) :
    |Real.sqrt a - Real.sqrt z| ≤ |a - z| / Real.sqrt z := by
  -- Factor the difference of squares and discard the nonnegative first root.
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have heq : (Real.sqrt a - Real.sqrt z) * (Real.sqrt a + Real.sqrt z) = a - z := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hz.le]
  have habs : |Real.sqrt a - Real.sqrt z| * (Real.sqrt a + Real.sqrt z) = |a - z| := by
    rw [← heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt z)]
  apply (le_div_iff₀ hsz).2
  nlinarith [mul_nonneg (abs_nonneg (Real.sqrt a - Real.sqrt z)) hsa]

/-- Rescaling a Brownian duration increment gives exactly the spatial square-root
scale; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_stochastic_scale (n d : ℝ) (hn : 0 < n) :
    n ^ ((1 : ℝ) / 6) * Real.sqrt (2 * n ^ (-(1 : ℝ) / 3) * d) =
      Real.sqrt (2 * d) := by
  -- Combine the two powers of n inside the square root.
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * n ^ (-(1 : ℝ) / 3)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : n ^ ((1 : ℝ) / 6) * Real.sqrt (n ^ (-(1 : ℝ) / 3)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    norm_num
  calc
    _ = (n ^ ((1 : ℝ) / 6) * Real.sqrt (n ^ (-(1 : ℝ) / 3))) *
        (Real.sqrt 2 * Real.sqrt d) := by ring
    _ = _ := by rw [hp, one_mul]

/-- The row-count mismatch in the centering correction has its exact spatial
form; see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_centering_identity
    (n H p w x : ℝ) (hn : 0 < n) (hp : p = n * H + 1) :
    p - n * (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)) =
      1 - 2 * (w - x) * n ^ ((2 : ℝ) / 3) := by
  -- Combine the power of n in the duration change with the row-count factor.
  have hpow : n * n ^ (-(1 : ℝ) / 3) = n ^ ((2 : ℝ) / 3) := by
    conv_lhs => lhs; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn]
    congr 1
    norm_num
  rw [hp, ← hpow]
  ring

/-- The centering slope correction is uniformly bounded after the public
scaling; see `brownian_public_long_sqrt_difference` and
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_centering_bound
    (b n H p w x : ℝ) (hb : 0 < b) (hn : 1 ≤ n) (hp0 : 0 ≤ p)
    (hp : p = n * H + 1) (hwx : |w - x| ≤ 2 * b + 1)
    (hV : 1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)) :
    n ^ (-(1 : ℝ) / 6) *
      |Real.sqrt (p / (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3))) - Real.sqrt n| ≤
        2 * b * (4 * b + 3) := by
  let V := H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)
  let q := n ^ ((2 : ℝ) / 3)
  let a := n ^ (-(1 : ℝ) / 6)
  have hn0 : 0 < n := by linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hq : 1 ≤ q := Real.one_le_rpow hn (by norm_num)
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 _
  -- Rationalization reduces the slope difference to the row-count mismatch.
  have hslope := brownian_public_long_sqrt_difference (p / V) n
    (div_nonneg hp0 hV0.le) hn0
  have hmismatch : |p - n * V| ≤ (4 * b + 3) * q := by
    have hid := brownian_public_long_centering_identity n H p w x hn0 hp
    change p - n * V = 1 - 2 * (w - x) * q at hid
    rw [hid]
    calc
      |1 - 2 * (w - x) * q| ≤ |(1 : ℝ)| + |2 * (w - x) * q| := abs_sub _ _
      _ = 1 + 2 * |w - x| * q := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hq)]
        norm_num
      _ ≤ (4 * b + 3) * q := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hwx) (le_trans (by norm_num : (0 : ℝ) ≤ 1) hq)]
  -- The remaining powers of n cancel exactly.
  have hpower : a * q = Real.sqrt n := by
    dsimp [a, q]
    rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hVone : 1 ≤ 2 * b * V := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * b)).1 hV
    dsimp [V]
    nlinarith
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hslopeu2081 : |Real.sqrt (p / V) - Real.sqrt n| * (V * Real.sqrt n) ≤ |p - n * V| := by
    have habs : |p / V - n| = |p - n * V| / V := by
      have heq : p / V - n = (p - n * V) / V := by field_simp
      rw [heq, abs_div, abs_of_pos hV0]
    rw [habs] at hslope
    have h := (le_div_iff₀ hsqrt).1 hslope
    have hu2081 := (le_div_iff₀ hV0).1 h
    nlinarith
  change a * |Real.sqrt (p / V) - Real.sqrt n| ≤ 2 * b * (4 * b + 3)
  have hD : 0 ≤ |Real.sqrt (p / V) - Real.sqrt n| := abs_nonneg _
  have hstep : a * |Real.sqrt (p / V) - Real.sqrt n| * V ≤ 4 * b + 3 := by
    have hqpos : 0 < q := lt_of_lt_of_le (by norm_num) hq
    apply le_of_mul_le_mul_right _ hqpos
    calc
      _ = |Real.sqrt (p / V) - Real.sqrt n| * (V * Real.sqrt n) := by
        conv_rhs => arg 2; arg 2; rw [← hpower]
        ring
      _ ≤ _ := hslopeu2081.trans hmismatch
  have hprod := mul_nonneg (mul_nonneg ha.le hD) (sub_nonneg.mpr hVone)
  nlinarith [mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hstep)]

/-- The centering change across an ordered spatial increment is bounded linearly
in its length; see `brownian_public_long_centering_bound` and
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_centering_increment
    (b n H p w x d : ℝ) (hb : 0 < b) (hn : 1 ≤ n) (hp0 : 0 ≤ p)
    (hp : p = n * H + 1) (hwx : |w - x| ≤ 2 * b + 1)
    (hV : 1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)) (hd : 0 ≤ d) :
    n ^ ((1 : ℝ) / 6) * (2 * n ^ (-(1 : ℝ) / 3) * d) *
      |Real.sqrt (p / (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3))) - Real.sqrt n| ≤
        (4 * b * (4 * b + 3)) * d := by
  -- Combine the scaling powers and apply the uniform slope estimate.
  have hn0 : 0 < n := by linarith
  have hpow : n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 3) = n ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_add hn0]
    congr 1
    norm_num
  have h := brownian_public_long_centering_bound b n H p w x hb hn hp0 hp hwx hV
  calc
    _ = (2 * d) * (n ^ (-(1 : ℝ) / 6) *
        |Real.sqrt (p / (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3))) - Real.sqrt n|) := by
      rw [← hpow]
      ring
    _ ≤ (2 * d) * (2 * b * (4 * b + 3)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The public centered increment is dominated by the increment centered at the
local Brownian slope and a deterministic linear error. This uses
`brownian_public_long_centering_increment`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_increment_domination
    (b n H p w x d L₀ L₁ : ℝ) (hb : 0 < b) (hn : 1 ≤ n) (hp0 : 0 ≤ p)
    (hp : p = n * H + 1) (hwx : |w - x| ≤ 2 * b + 1)
    (hV : 1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)) (hd : 0 ≤ d) :
    |n ^ ((1 : ℝ) / 6) *
        (L₁ - Real.sqrt n * (H + (H + 2 * (w + d - x) * n ^ (-(1 : ℝ) / 3)))) -
      n ^ ((1 : ℝ) / 6) *
        (L₀ - Real.sqrt n * (H + (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3))))| ≤
      n ^ ((1 : ℝ) / 6) *
        |L₁ - L₀ - (2 * n ^ (-(1 : ℝ) / 3) * d) *
          Real.sqrt (p / (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)))| +
        (4 * b * (4 * b + 3)) * d := by
  let a := n ^ ((1 : ℝ) / 6)
  let h := 2 * n ^ (-(1 : ℝ) / 3) * d
  let q := Real.sqrt (p / (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)))
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hh : 0 ≤ h := by dsimp [h]; positivity
  -- Split the accepted Brownian centering from the deterministic slope correction.
  have heq :
      n ^ ((1 : ℝ) / 6) *
        (L₁ - Real.sqrt n * (H + (H + 2 * (w + d - x) * n ^ (-(1 : ℝ) / 3)))) -
      n ^ ((1 : ℝ) / 6) *
        (L₀ - Real.sqrt n * (H + (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)))) =
        a * (L₁ - L₀ - h * q) + a * h * (q - Real.sqrt n) := by
    dsimp [a, h, q]
    ring
  rw [heq]
  have hc := brownian_public_long_centering_increment b n H p w x d hb hn hp0 hp hwx hV hd
  change a * h * |q - Real.sqrt n| ≤ _ at hc
  calc
    _ ≤ |a * (L₁ - L₀ - h * q)| + |a * h * (q - Real.sqrt n)| := abs_add_le _ _
    _ = a * |L₁ - L₀ - h * q| + a * h * |q - Real.sqrt n| := by
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg (mul_nonneg ha hh)]
    _ ≤ _ := add_le_add le_rfl hc

/-- The affine unit-cell parameterization covers the full closed spatial window;
see `runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_window_parameter (y ε w : ℝ) (hε : 0 < ε) :
    |w - y| ≤ ε ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, w = y - ε + 2 * ε * s := by
  constructor
  · intro hw
    -- Invert the affine map, retaining both closed endpoints.
    refine ⟨(w - y + ε) / (2 * ε), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [(abs_le.mp hw).1]) (by positivity)
    · apply (div_le_one (by positivity : 0 < 2 * ε)).2
      linarith [(abs_le.mp hw).2]
    · field_simp
      ring
  · rintro ⟨s, hs, rfl⟩
    -- The image of the unit interval lies between the spatial endpoints.
    apply abs_le.mpr
    constructor <;> nlinarith [hs.1, hs.2]

/-- The normalized reference curve is continuous by
`continuous_shortExitBulkValue`; see `runs/DL-PUBLIC-SLICE-447/spec.md`,
Quantitative estimates. -/
theorem continuous_brownian_public_long_reference_curve
    (p : ℕ+) (n H x y ε : ℝ) (g : Fin (p.val + 1) → C(ℝ≥0, ℝ)) :
    Continuous (fun s : ℝ =>
      (n ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue p 0
          (Real.toNNReal (H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3)))
          zero_le g - Real.sqrt n *
            (H + (H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3))))) /
        Real.sqrt (2 * ε)) := by
  -- Compose endpoint evaluation with the affine spatial duration and normalization.
  have hV : Continuous (fun s : ℝ =>
      H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3)) := by
    fun_prop
  exact (continuous_const.mul
    (((continuous_shortExitBulkValue p g).comp (continuous_real_toNNReal.comp hV)).sub
      (continuous_const.mul (continuous_const.add hV)))).div_const _

/-- On the reference law the spatial increment has the Brownian square-root
tail with an explicit linear centering error. This applies
`brownian_bulk_increment_general_strict_tail` and
`brownian_public_long_increment_domination`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, Quantitative estimates. -/
theorem brownian_public_long_reference_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n H x w d : ℝ) (p : ℕ+),
      1 ≤ n → H ≤ 2 * b → (p.val : ℝ) = n * H + 1 →
      |w - x| ≤ 2 * b + 1 →
      1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3) →
      0 ≤ d → d ≤ 2 →
      ∀ (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel p.val))
        [MeasureTheory.IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      ProbabilityTheory.iIndepFun
        (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
      ∀ m : ℝ, 0 ≤ m →
      let V := H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)
      let h := 2 * n ^ (-(1 : ℝ) / 3) * d
      (rectangleBrownianInputLaw p P).real {g |
        m * Real.sqrt (2 * d) + (4 * b * (4 * b + 3)) * d <
        |n ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue p 0 (V + h).toNNReal zero_le g -
            Real.sqrt n * (H + (V + h))) -
         n ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue p 0 V.toNNReal zero_le g - Real.sqrt n * (H + V))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- Choose the increment-tail constants using only the compact parameter.
  let A := 8 * b * (2 * b + 1) ^ ((1 : ℝ) / 3)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_bulk_increment_general_strict_tail A hA
  refine ⟨K, c, hK, hc, ?_⟩
  intro n H x w d p hn hH hp hwx hV hd hd₂ P _ hP hPi m hm
  dsimp only
  let V := H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)
  let h := 2 * n ^ (-(1 : ℝ) / 3) * d
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.pos
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have htcoe : (V.toNNReal : ℝ) = V := Real.coe_toNNReal V hV0.le
  have hhcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh
  have hsum : V.toNNReal + h.toNNReal = (V + h).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_add, htcoe, hhcoe, Real.coe_toNNReal _ (add_nonneg hV0.le hh)]
  -- The lower duration and row ratio place this exact real increment in the accepted range.
  have hs := brownian_public_long_increment_scale b n H p.val V d hb hn hp0 hH hp hV hd₂
  have htime : 0 < V.toNNReal := by exact_mod_cast (htcoe ▸ hV0)
  have hscale : (h.toNNReal : ℝ) ≤
      A * (V.toNNReal : ℝ) * (p.val : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hhcoe, htcoe]
    exact hs
  have ht := htail p P hP hPi V.toNNReal h.toNNReal htime hscale m hm
  rw [hsum, htcoe, hhcoe] at ht
  have : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw p P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw p P hP hPi
  -- Dominate the centered spatial increment pathwise and cancel the exact stochastic scale.
  refine le_trans (MeasureTheory.measureReal_mono ?_
    (MeasureTheory.measure_ne_top _ _)) ht
  intro g hg
  have hdom := brownian_public_long_increment_domination b n H p.val w x d
    (shortExitBulkValue p 0 V.toNNReal zero_le g)
    (shortExitBulkValue p 0 (V + h).toNNReal zero_le g)
    hb hn hp0.le hp hwx hV hd
  have hVh : H + 2 * (w + d - x) * n ^ (-(1 : ℝ) / 3) = V + h := by
    dsimp [V, h]
    ring
  rw [hVh] at hdom
  have hstoch := brownian_public_long_stochastic_scale n d hn0
  change n ^ ((1 : ℝ) / 6) * Real.sqrt h = Real.sqrt (2 * d) at hstoch
  have ha : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn0 _
  change m * Real.sqrt (2 * d) + _ < _ at hg
  change m * Real.sqrt h < _
  have hstrict : m * Real.sqrt (2 * d) <
      n ^ ((1 : ℝ) / 6) *
        |shortExitBulkValue p 0 (V + h).toNNReal zero_le g -
          shortExitBulkValue p 0 V.toNNReal zero_le g - h * Real.sqrt (p.val / V)| := by
    dsimp only [V, h] at hdom ⊢
    linarith only [hg, hdom]
  rw [← hstoch] at hstrict
  exact (mul_lt_mul_iff_right₀ ha).mp (by nlinarith only [hstrict])

/-- Normalizing the reference increment by the window scale preserves its tail.
This applies `brownian_public_long_reference_increment_tail`. -/
theorem brownian_public_long_normalized_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n H x w d ε : ℝ) (p : ℕ+),
      1 ≤ n → H ≤ 2 * b → (p.val : ℝ) = n * H + 1 →
      |w - x| ≤ 2 * b + 1 →
      1 / (2 * b) ≤ H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3) →
      0 ≤ d → d ≤ 2 → 0 < ε →
      ∀ (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel p.val))
        [MeasureTheory.IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      ProbabilityTheory.iIndepFun
        (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
      ∀ a : ℝ, 0 ≤ a →
      let V := H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)
      let h := 2 * n ^ (-(1 : ℝ) / 3) * d
      (rectangleBrownianInputLaw p P).real {g |
        ((a / Real.sqrt 2) * Real.sqrt (2 * d) + (4 * b * (4 * b + 3)) * d) /
            Real.sqrt (2 * ε) <
        |(n ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue p 0 (V + h).toNNReal zero_le g -
            Real.sqrt n * (H + (V + h)))) / Real.sqrt (2 * ε) -
         (n ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue p 0 V.toNNReal zero_le g - Real.sqrt n * (H + V))) /
            Real.sqrt (2 * ε)|} ≤
        K * Real.exp (-c * a ^ ((3 : ℝ) / 2)) := by
  -- Choose the reference constants before the window and slice parameters.
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_long_reference_increment_tail b hb
  refine ⟨K, c / (Real.sqrt 2) ^ ((3 : ℝ) / 2), hK, by positivity, ?_⟩
  intro n H x w d ε p hn hH hp hwx hV hd hd₂ hε P _ hP hPi a ha
  have hs : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
  have ht := htail n H x w d p hn hH hp hwx hV hd hd₂ P hP hPi
    (a / Real.sqrt 2) (by positivity)
  have hpow := Real.div_rpow ha (Real.sqrt_nonneg 2) ((3 : ℝ) / 2)
  rw [hpow] at ht
  have hexp : -c * (a ^ ((3 : ℝ) / 2) / Real.sqrt 2 ^ ((3 : ℝ) / 2)) =
      -(c / Real.sqrt 2 ^ ((3 : ℝ) / 2)) * a ^ ((3 : ℝ) / 2) := by ring
  rw [hexp] at ht
  -- Multiplication by the positive normalization identifies the strict events.
  dsimp only at ht ⊢
  convert ht using 2
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_div_iff_of_pos_right hs]

/-- The dyadic stochastic scale and linear error fit the cell estimate; this is
the scaling used by `brownian_public_long_normalized_increment_tail`. -/
theorem brownian_public_long_dyadic_scales (ε D : ℝ) (k : ℕ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD : 0 ≤ D) :
    Real.sqrt (2 * (2 * ε / (2 : ℝ) ^ k)) / Real.sqrt 2 / Real.sqrt (2 * ε) =
        (2 : ℝ) ^ (-(k : ℝ) / 2) ∧
    D * (2 * ε / (2 : ℝ) ^ k) / Real.sqrt (2 * ε) ≤
        D * Real.sqrt 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  let q : ℝ := (2 : ℝ) ^ k
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hqpos : 0 < q := by linarith
  have hs : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
  have hqroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Rewrite the dyadic power as the reciprocal square root of the cell count.
  have hr : (2 : ℝ) ^ (-(k : ℝ) / 2) = 1 / Real.sqrt q := by
    rw [show -(k : ℝ) / 2 = (k : ℝ) * (-(1 : ℝ) / 2) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp only [q, one_div]
  have he : Real.sqrt (2 * (2 * ε / q)) =
      Real.sqrt 2 * Real.sqrt (2 * ε) / Real.sqrt q := by
    rw [show 2 * (2 * ε / q) = (2 * (2 * ε)) / q by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : 1 ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt hqpos.le]
  have hse : Real.sqrt (2 * ε) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith
  constructor
  · change Real.sqrt (2 * (2 * ε / q)) / Real.sqrt 2 / Real.sqrt (2 * ε) = _
    rw [he, hr]
    field_simp
  · -- The window radius and cell count control the linear error.
    change D * (2 * ε / q) / Real.sqrt (2 * ε) ≤ _
    rw [hr]
    have hqeq := Real.sq_sqrt hqpos.le
    have hseq := Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)
    have hbound : Real.sqrt (2 * ε) ≤ Real.sqrt 2 * Real.sqrt q := by
      nlinarith [mul_nonneg hroot.le (sub_nonneg.mpr hsq)]
    have hdiv : Real.sqrt (2 * ε) / q ≤ Real.sqrt 2 / Real.sqrt q := by
      apply (div_le_div_iff₀ hqpos hqroot).2
      have hh := mul_nonneg hqroot.le (sub_nonneg.mpr hbound)
      nlinarith
    calc
      D * (2 * ε / q) / Real.sqrt (2 * ε) = D * (Real.sqrt (2 * ε) / q) := by
        field_simp
        nlinarith
      _ ≤ D * (Real.sqrt 2 / Real.sqrt q) := mul_le_mul_of_nonneg_left hdiv hD
      _ = D * Real.sqrt 2 * (1 / Real.sqrt q) := by ring

/-- The normalized reference curve has a measurable all-pairs oscillation tail.
This applies `brownian_public_long_normalized_increment_tail` and
`PathLaws.dyadic_cell_oscillation_tail_with_error`. -/
theorem brownian_public_long_reference_oscillation (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H x y ε : ℝ) (p : ℕ+),
    1 ≤ n → 1 / b ≤ H → H ≤ 2 * b → |x| ≤ b → |y| ≤ b →
    0 < ε → ε ≤ 1 →
    2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b) →
    (p.val : ℝ) = n * H + 1 →
    ∀ (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel p.val))
      [MeasureTheory.IsProbabilityMeasure P],
    (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
    ProbabilityTheory.iIndepFun
      (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
    ∀ u : ℝ, 0 < u →
    let F := fun s : ℝ => fun g : Fin (p.val + 1) → C(ℝ≥0, ℝ) =>
      (n ^ ((1 : ℝ) / 6) * (shortExitBulkValue p 0
        (H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3)).toNNReal
        zero_le g - Real.sqrt n * (H + (H +
          2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3))))) / Real.sqrt (2 * ε)
    MeasurableSet {g | ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, u < |F s g - F t g|} ∧
    (rectangleBrownianInputLaw p P).real {g | ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, u < |F s g - F t g|} ≤
      K * Real.exp (-c * u ^ ((3 : ℝ) / 2)) := by
  -- Fix the cell constants before any slice or window parameters.
  obtain ⟨K, c, hK, hc, hinc⟩ := brownian_public_long_normalized_increment_tail b hb
  let D := 4 * b * (4 * b + 3)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨A, β, hA, hβ, hcell⟩ :=
    PathLaws.dyadic_cell_oscillation_tail_with_error K c (D * Real.sqrt 2)
      hK hc (by positivity)
  refine ⟨A, β, hA, hβ, ?_⟩
  intro n H x y ε p hn hH hH₂ hx hy hε hε₁ hscale hp P _ hP hPi u hu
  let F := fun s : ℝ => fun g : Fin (p.val + 1) → C(ℝ≥0, ℝ) =>
    (n ^ ((1 : ℝ) / 6) * (shortExitBulkValue p 0
      (H + 2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3)).toNNReal
      zero_le g - Real.sqrt n * (H + (H +
        2 * (y - ε + 2 * ε * s - x) * n ^ (-(1 : ℝ) / 3))))) / Real.sqrt (2 * ε)
  have : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw p P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw p P hP hPi
  apply hcell (rectangleBrownianInputLaw p P) F
  · intro s
    exact (((measurable_shortExitBulkValue p 0 _ zero_le).sub_const _).const_mul _).div_const _
  · intro g
    exact continuous_brownian_public_long_reference_curve p n H x y ε g
  · intro k j a ha
    -- The left dyadic endpoint lies in the closed window and its duration is positive.
    let q : ℝ := (2 : ℝ) ^ k
    let s : ℝ := (j.val : ℝ) / q
    let w : ℝ := y - ε + 2 * ε * s
    let d : ℝ := 2 * ε / q
    have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
    have hq0 : 0 < q := by linarith
    have hj : (j.val : ℝ) + 1 ≤ q := by
      dsimp [q]
      exact_mod_cast j.isLt
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hq0.le
      · apply (div_le_one hq0).2
        linarith
    have hw : |w - y| ≤ ε :=
      (brownian_public_long_window_parameter y ε w hε).2 ⟨s, hs, rfl⟩
    have hwx : |w - x| ≤ 2 * b + 1 := by
      have hh : |w - x| ≤ |w - y| + |y| + |x| := by
        have ht := abs_add_le (w - y) (y - x)
        have ht' := abs_sub y x
        have he : w - y + (y - x) = w - x := by ring
        rw [he] at ht
        linarith
      linarith
    have hV := brownian_public_long_window_duration_lower b n H x y ε w hb
      (by linarith) hH hx hy hε₁ hw hscale
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd₂ : d ≤ 2 := by
      dsimp [d]
      apply (div_le_iff₀ hq0).2
      nlinarith
    -- Apply the normalized increment tail at exactly one cell displacement.
    have ht := hinc n H x w d ε p hn hH₂ hp hwx hV hd hd₂ hε P hP hPi a ha
    have hsc := brownian_public_long_dyadic_scales ε D k hε hε₁ hD
    have hthresh : ((a / Real.sqrt 2) * Real.sqrt (2 * d) + D * d) /
        Real.sqrt (2 * ε) ≤ (a + D * Real.sqrt 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      have hh : (a / Real.sqrt 2 * Real.sqrt (2 * d)) / Real.sqrt (2 * ε) =
          a * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
        rw [← hsc.1]
        dsimp [d, q]
        ring
      rw [add_div, hh]
      have hh' := hsc.2
      change D * d / Real.sqrt (2 * ε) ≤ _ at hh'
      nlinarith
    -- Identify the right endpoint and include the cell event in the increment event.
    have hnext : y - ε + 2 * ε * (((j.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) = w + d := by
      dsimp [w, s, d, q]
      push_cast
      ring
    have hVnext : H + 2 * (w + d - x) * n ^ (-(1 : ℝ) / 3) =
        (H + 2 * (w - x) * n ^ (-(1 : ℝ) / 3)) +
          2 * n ^ (-(1 : ℝ) / 3) * d := by ring
    refine le_trans (MeasureTheory.measureReal_mono ?_) ht
    intro g hg
    change (a + D * Real.sqrt 2) * (2 : ℝ) ^ (-(k : ℝ) / 2) < _ at hg
    dsimp only at ht ⊢
    dsimp [F] at hg
    rw [hnext, hVnext] at hg
    exact lt_of_le_of_lt hthresh hg
  · exact hu

end PathLaws.DL
end
