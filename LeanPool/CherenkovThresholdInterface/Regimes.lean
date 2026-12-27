/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Evolution

/-! # Cherenkov threshold interface: regimes

Zero width gives the sharp medium. Width equal to the scale halves the excess;
twice the scale reduces it to one third. At the critical width the load is one,
the signed yield and margin vanish, and the algebraic cone diagnostic is one. Joint scale and
width scaling leaves every readout invariant while
critical and recovered widths scale. Candidate
model only; no added numbers.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
theorem soft_zero {H : Rat} (hH : 0 < H) :
    soft H 0 = 1 := by
  unfold soft
  have h1 : H ≠ 0 := by grind
  grind

theorem hesitance_zero {H : Rat} (_hH : 0 < H) :
    hesitance H 0 = 0 := by
  unfold hesitance
  grind

theorem excess_zero {H e : Rat} (hH : 0 < H) :
    excess H 0 e = e := by
  unfold excess
  rw [soft_zero hH]
  grind

theorem refIndex_zero {H e : Rat} (hH : 0 < H) :
    refIndex H 0 e = sharpIndex e := by
  unfold refIndex sharpIndex
  rw [excess_zero hH]

theorem thresh_zero {H e : Rat} (hH : 0 < H) :
    thresh H 0 e = sharpThresh e := by
  unfold thresh sharpThresh
  rw [refIndex_zero hH]

theorem load_zero {H e beta : Rat} (hH : 0 < H) :
    load H 0 e beta = sharpLoad e beta := by
  unfold load sharpLoad
  rw [refIndex_zero hH]

theorem coneSq_zero {H e beta : Rat} (hH : 0 < H) :
    coneSq H 0 e beta = sharpConeSq e beta := by
  unfold coneSq sharpConeSq
  rw [load_zero hH]

theorem yieldF_zero {H e beta : Rat} (hH : 0 < H) :
    yieldF H 0 e beta = sharpYield e beta := by
  unfold yieldF sharpYield
  rw [coneSq_zero hH]

theorem margin_zero_width {H e beta : Rat}
    (hH : 0 < H) :
    margin H 0 e beta = sharpMargin e beta := by
  unfold margin sharpMargin
  rw [load_zero hH]

theorem soft_half {H : Rat} (hH : 0 < H) :
    soft H H = 1 / 2 := by
  unfold soft
  have h1 : H ≠ 0 := by grind
  grind

theorem hesitance_half {H : Rat} (hH : 0 < H) :
    hesitance H H = 1 / 2 := by
  unfold hesitance
  have h1 : H ≠ 0 := by grind
  grind

theorem excess_half {H e : Rat} (hH : 0 < H) :
    excess H H e = e / 2 := by
  unfold excess
  rw [soft_half hH]
  grind

theorem refIndex_half {H e : Rat} (hH : 0 < H) :
    refIndex H H e = 1 + e / 2 := by
  unfold refIndex
  rw [excess_half hH]

theorem thresh_half {H e : Rat} (hH : 0 < H) (he : 0 < e) :
    thresh H H e = 2 / (2 + e) := by
  unfold thresh
  rw [refIndex_half hH]
  have h1 : (2 : Rat) + e ≠ 0 := by grind
  grind

theorem load_half {H e beta : Rat} (hH : 0 < H) :
    load H H e beta = beta * (1 + e / 2) := by
  unfold load
  rw [refIndex_half hH]

theorem soft_double {H : Rat} (hH : 0 < H) :
    soft H (2 * H) = 1 / 3 := by
  unfold soft
  have h1 : H ≠ 0 := by grind
  grind

theorem excess_double {H e : Rat} (hH : 0 < H) :
    excess H (2 * H) e = e / 3 := by
  unfold excess
  rw [soft_double hH]
  grind

theorem refIndex_double {H e : Rat} (hH : 0 < H) :
    refIndex H (2 * H) e = 1 + e / 3 := by
  unfold refIndex
  rw [excess_double hH]

theorem thresh_double {H e : Rat} (hH : 0 < H) (he : 0 < e) :
    thresh H (2 * H) e = 3 / (3 + e) := by
  unfold thresh
  rw [refIndex_double hH]
  have h1 : (3 : Rat) + e ≠ 0 := by grind
  grind

theorem load_critWidth {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    load H (critWidth H e beta) e beta = 1 := by
  have hcrit : 0 < critWidth H e beta :=
    (critWidth_pos_iff_sharpLoad hH he hb hb1).mpr hsharp
  exact (sigma_eq_critWidth_iff_load hH hcrit he hb
    hb1).mp rfl

theorem thresh_critWidth {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    thresh H (critWidth H e beta) e = beta := by
  have hcrit : 0 < critWidth H e beta :=
    (critWidth_pos_iff_sharpLoad hH he hb hb1).mpr hsharp
  have hload := load_critWidth hH he hb hb1 hsharp
  have e1 := (load_eq_one_iff_beta_eq_thresh hH
    (by grind) he hb).mp hload
  grind

theorem coneSq_critWidth {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    coneSq H (critWidth H e beta) e beta = 1 := by
  unfold coneSq
  rw [load_critWidth hH he hb hb1 hsharp]
  grind

theorem yieldF_critWidth {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    yieldF H (critWidth H e beta) e beta = 0 := by
  unfold yieldF
  rw [coneSq_critWidth hH he hb hb1 hsharp]
  grind

theorem margin_critWidth {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    margin H (critWidth H e beta) e beta = 0 := by
  unfold margin
  rw [load_critWidth hH he hb hb1 hsharp]
  grind

theorem soft_scale {k H sigma : Rat} (hk : k ≠ 0) :
    soft (k * H) (k * sigma) = soft H sigma := by
  unfold soft
  have h1 : k * H + k * sigma = k * (H + sigma) := by
    grind
  rw [h1]
  by_cases hd : H + sigma = 0
  · rw [hd]
    grind
  · grind

theorem hesitance_scale {k H sigma : Rat} (hk : k ≠ 0) :
    hesitance (k * H) (k * sigma)
      = hesitance H sigma := by
  unfold hesitance
  have h1 : k * H + k * sigma = k * (H + sigma) := by
    grind
  rw [h1]
  by_cases hd : H + sigma = 0
  · rw [hd]
    grind
  · grind

theorem excess_scale {k H sigma e : Rat} (hk : k ≠ 0) :
    excess (k * H) (k * sigma) e = excess H sigma e := by
  unfold excess
  rw [soft_scale hk]

theorem refIndex_scale {k H sigma e : Rat}
    (hk : k ≠ 0) :
    refIndex (k * H) (k * sigma) e
      = refIndex H sigma e := by
  unfold refIndex
  rw [excess_scale hk]

theorem thresh_scale {k H sigma e : Rat} (hk : k ≠ 0) :
    thresh (k * H) (k * sigma) e = thresh H sigma e := by
  unfold thresh
  rw [refIndex_scale hk]

theorem load_scale {k H sigma e beta : Rat}
    (hk : k ≠ 0) :
    load (k * H) (k * sigma) e beta
      = load H sigma e beta := by
  unfold load
  rw [refIndex_scale hk]

theorem coneSq_scale {k H sigma e beta : Rat}
    (hk : k ≠ 0) :
    coneSq (k * H) (k * sigma) e beta
      = coneSq H sigma e beta := by
  unfold coneSq
  rw [load_scale hk]

theorem yieldF_scale {k H sigma e beta : Rat}
    (hk : k ≠ 0) :
    yieldF (k * H) (k * sigma) e beta
      = yieldF H sigma e beta := by
  unfold yieldF
  rw [coneSq_scale hk]

theorem margin_scale {k H sigma e beta : Rat}
    (hk : k ≠ 0) :
    margin (k * H) (k * sigma) e beta
      = margin H sigma e beta := by
  unfold margin
  rw [load_scale hk]

theorem critWidth_scale (k H e beta : Rat) :
    critWidth (k * H) e beta = k * critWidth H e beta := by
  unfold critWidth
  grind

theorem recWidth_scale (k H e t : Rat) :
    recWidth (k * H) e t = k * recWidth H e t := by
  unfold recWidth
  grind

theorem recWidthLoad_scale (k H e beta L : Rat) :
    recWidthLoad (k * H) e beta L
      = k * recWidthLoad H e beta L := by
  unfold recWidthLoad
  grind


/-! ## Main results -/

theorem width_regimes {H e beta : Rat}
    (hH : 0 < H) (he : 0 < e)
    (hb : 0 < beta) (hb1 : beta < 1)
    (hsharp : 1 < sharpLoad e beta) :
    soft H 0 = 1
    ∧ hesitance H 0 = 0
    ∧ excess H 0 e = e
    ∧ thresh H 0 e = sharpThresh e
    ∧ load H 0 e beta = sharpLoad e beta
    ∧ yieldF H 0 e beta = sharpYield e beta
    ∧ soft H H = 1 / 2
    ∧ excess H H e = e / 2
    ∧ thresh H H e = 2 / (2 + e)
    ∧ load H H e beta = beta * (1 + e / 2)
    ∧ soft H (2 * H) = 1 / 3
    ∧ excess H (2 * H) e = e / 3
    ∧ thresh H (2 * H) e = 3 / (3 + e)
    ∧ load H (critWidth H e beta) e beta = 1
    ∧ thresh H (critWidth H e beta) e = beta
    ∧ coneSq H (critWidth H e beta) e beta = 1
    ∧ yieldF H (critWidth H e beta) e beta = 0
    ∧ margin H (critWidth H e beta) e beta = 0 := by
  exact ⟨soft_zero hH, hesitance_zero hH, excess_zero hH,
    thresh_zero hH, load_zero hH, yieldF_zero hH,
    soft_half hH, excess_half hH, thresh_half hH he,
    load_half hH, soft_double hH, excess_double hH,
    thresh_double hH he,
    load_critWidth hH he hb hb1 hsharp,
    thresh_critWidth hH he hb hb1 hsharp,
    coneSq_critWidth hH he hb hb1 hsharp,
    yieldF_critWidth hH he hb hb1 hsharp,
    margin_critWidth hH he hb hb1 hsharp⟩

theorem scaling_regimes {k H sigma e beta t L : Rat}
    (hk : 0 < k) (hH : 0 < H)
    (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    soft (k * H) (k * sigma) = soft H sigma
    ∧ hesitance (k * H) (k * sigma) = hesitance H sigma
    ∧ excess (k * H) (k * sigma) e = excess H sigma e
    ∧ refIndex (k * H) (k * sigma) e = refIndex H sigma e
    ∧ thresh (k * H) (k * sigma) e = thresh H sigma e
    ∧ load (k * H) (k * sigma) e beta = load H sigma e beta
    ∧ coneSq (k * H) (k * sigma) e beta = coneSq H sigma e beta
    ∧ yieldF (k * H) (k * sigma) e beta = yieldF H sigma e beta
    ∧ margin (k * H) (k * sigma) e beta = margin H sigma e beta
    ∧ critWidth (k * H) e beta = k * critWidth H e beta
    ∧ recWidth (k * H) e t = k * recWidth H e t
    ∧ recWidthLoad (k * H) e beta L = k * recWidthLoad H e beta L
    ∧ 0 < thresh (k * H) (k * sigma) e
    ∧ thresh (k * H) (k * sigma) e < 1
    ∧ 0 < load (k * H) (k * sigma) e beta := by
  have hkne : k ≠ 0 := by grind
  refine ⟨soft_scale hkne, hesitance_scale hkne,
    excess_scale hkne, refIndex_scale hkne,
    thresh_scale hkne, load_scale hkne, coneSq_scale hkne,
    yieldF_scale hkne, margin_scale hkne,
    critWidth_scale k H e beta, recWidth_scale k H e t,
    recWidthLoad_scale k H e beta L, ?_, ?_, ?_⟩
  · rw [thresh_scale hkne]
    exact thresh_pos hH (by grind) he
  · rw [thresh_scale hkne]
    exact thresh_lt_one hH (by grind) he
  · rw [load_scale hkne]
    exact load_pos hH (by grind) he hb

