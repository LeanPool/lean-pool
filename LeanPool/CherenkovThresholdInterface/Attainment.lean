/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.CherenkovThresholdInterface.Interval
public import LeanPool.CherenkovThresholdInterface.Evolution

/-! # Cherenkov threshold interface: attainment

Every tolerance is attained: wide width makes the
excess and the load gap small and the threshold
close to one; narrow width makes the threshold
close to the sharp threshold; the beta ramp closes
on one. At positive width the algebraic cone stays positive, and the threshold,
load, and signed yield differ from the listed comparison values. Each driven
threshold, load, margin, or excess target in its stated range is individually
attained at a unique positive width.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
theorem exists_excess_lt {H e eps : Rat}
    (hH : 0 < H) (he : 0 < e) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ excess H sigma e < eps := by
  have witness_pos : 0 < H * e / eps := div_pos_of_pos_of_pos (Rat.mul_pos hH he) heps
  have denominator_pos : 0 < H + (H * e / eps + H) := by grind
  refine ⟨H * e / eps + H, by grind, ?_⟩
  rw [excess_eq, div_lt_iff_of_pos denominator_pos]
  have eps_ne : eps ≠ 0 := by grind
  have product_pos : 0 < eps * H := Rat.mul_pos heps hH
  have expanded : eps * (H + (H * e / eps + H)) = H * e + eps * H + eps * H := by grind
  rw [expanded, Rat.mul_comm e H]
  grind

theorem exists_thresh_close_one {H e eps : Rat}
    (hH : 0 < H) (he : 0 < e) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ 1 - eps < thresh H sigma e
      ∧ thresh H sigma e < 1 := by
  obtain ⟨sigma, hs, hex⟩ := exists_excess_lt hH he heps
  refine ⟨sigma, hs, ?_, thresh_lt_one hH (by grind) he⟩
  have hgap : 1 - thresh H sigma e < eps := by
    have e1 : 1 - thresh H sigma e
        = excess H sigma e / refIndex H sigma e := by
      unfold thresh refIndex
      have hne : (1 : Rat) + excess H sigma e ≠ 0 := by
        have hp : 0 < excess H sigma e :=
          excess_pos hH (by grind) he
        grind
      grind
    rw [e1]
    have hle : excess H sigma e / refIndex H sigma e
        ≤ excess H sigma e := by
      rw [div_le_iff_of_pos (refIndex_pos hH (by grind) he)]
      have hp : 0 < excess H sigma e :=
        excess_pos hH (by grind) he
      have hi : 1 < refIndex H sigma e :=
        refIndex_gt_one hH (by grind) he
      have e2 : excess H sigma e * 1
          ≤ excess H sigma e * refIndex H sigma e :=
        Rat.mul_le_mul_of_nonneg_left (by grind)
          (by grind)
      grind
    grind
  grind

theorem exists_load_close_beta {H e beta eps : Rat}
    (hH : 0 < H) (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ load H sigma e beta - beta < eps
      ∧ beta < load H sigma e beta := by
  obtain ⟨sigma, hs, hex⟩ := exists_excess_lt hH he heps
  refine ⟨sigma, hs, ?_,
    beta_lt_load hH (by grind) he hb⟩
  have e1 : load H sigma e beta - beta
      = beta * excess H sigma e := by
    unfold load refIndex
    grind
  rw [e1]
  have hp : 0 < excess H sigma e :=
    excess_pos hH (by grind) he
  have e2 : beta * excess H sigma e
      < 1 * excess H sigma e :=
    Rat.mul_lt_mul_of_pos_right hb1 hp
  grind

theorem thresh_sub_sharp_lt {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e) :
    thresh H sigma e - sharpThresh e < sigma / H := by
  rw [thresh_eq hH (by grind) he]
  unfold sharpThresh sharpIndex
  have key : (H + sigma) / (H + sigma + e * H)
      - 1 / (1 + e)
      = e * sigma
        / ((H + sigma + e * H) * (1 + e)) := by
    have h1 : H + sigma + e * H ≠ 0 := by
      have hp : 0 < e * H := Rat.mul_pos he hH
      grind
    have h2 : (1 : Rat) + e ≠ 0 := by grind
    grind
  rw [key]
  rw [div_lt_div_of_pos
    (Rat.mul_pos (by
      have hp : 0 < e * H := Rat.mul_pos he hH
      grind) (by grind)) hH]
  have e1 : (e * sigma) * H
      < sigma * ((H + sigma + e * H) * (1 + e)) := by
    have hexp : sigma * ((H + sigma + e * H) * (1 + e))
        = e * sigma * H
          + sigma * (H + sigma) * (1 + e)
          + sigma * e * H * e := by grind
    have hpos : 0 < sigma * (H + sigma) * (1 + e) :=
      Rat.mul_pos
        (Rat.mul_pos hs (by grind)) (by grind)
    have hpos2 : 0 < sigma * e * H * e :=
      Rat.mul_pos
        (Rat.mul_pos (Rat.mul_pos hs he) hH) he
    grind
  exact e1

theorem exists_thresh_close_sharp {H e eps : Rat}
    (hH : 0 < H) (he : 0 < e) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ sharpThresh e < thresh H sigma e
      ∧ thresh H sigma e < sharpThresh e + eps := by
  have product_pos : 0 < H * eps := Rat.mul_pos hH heps
  have witness_pos : 0 < H * eps / 2 := by grind
  refine ⟨H * eps / 2, witness_pos, sharpThresh_lt_thresh hH witness_pos he, ?_⟩
  have bound := thresh_sub_sharp_lt hH witness_pos he
  have scale_ne : H ≠ 0 := by grind
  have ratio : (H * eps / 2) / H = eps / 2 := by grind
  rw [ratio] at bound
  grind

theorem thresh_ne_one {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    thresh H sigma e ≠ 1 := by
  have h := thresh_lt_one hH hs he
  grind

theorem thresh_ne_sharp {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e) :
    thresh H sigma e ≠ sharpThresh e := by
  have h := sharpThresh_lt_thresh hH hs he
  grind

theorem load_ne_beta {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    load H sigma e beta ≠ beta := by
  have h := beta_lt_load hH hs he hb
  grind

theorem yieldF_ne_sharp {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) :
    yieldF H sigma e beta ≠ sharpYield e beta := by
  have h := yieldF_lt_sharpYield hH hs he hb
  grind

theorem coneSq_ne_zero {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e)
    (hb : 0 < beta) :
    coneSq H sigma e beta ≠ 0 := by
  have h := coneSq_pos hH hs he hb
  grind

theorem excess_ne_zero {H sigma e : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (he : 0 < e) :
    excess H sigma e ≠ 0 := by
  have h := excess_pos hH hs he
  grind

theorem soft_ne_one {H sigma : Rat} (hH : 0 < H)
    (hs : 0 < sigma) : soft H sigma ≠ 1 := by
  have h := soft_lt_one hH hs
  grind

theorem driven_thresh {H e t : Rat} (hH : 0 < H)
    (he : 0 < e) (h1 : sharpThresh e < t)
    (h2 : t < 1) :
    ∃ sigma : Rat, 0 < sigma
      ∧ thresh H sigma e = t
      ∧ ∀ s : Rat, 0 < s → thresh H s e = t
          → s = sigma := by
  have ht0 : t ≠ 0 := by
    have hp : 0 < sharpThresh e := sharpThresh_pos he
    grind
  have ht1 : t ≠ 1 := by grind
  have hpos : 0 < recWidth H e t := by
    have hle := recWidth_nonneg_of_sharp_le hH he
      (by grind) h2
    by_cases hz : recWidth H e t = 0
    · have e1 := thresh_recWidth hH he ht0 ht1
      rw [hz] at e1
      have e2 : thresh H 0 e = sharpThresh e := by
        unfold thresh refIndex excess soft sharpThresh
          sharpIndex
        have hne : H ≠ 0 := by grind
        grind
      grind
    · grind
  refine ⟨recWidth H e t, hpos, ?_, ?_⟩
  · exact thresh_recWidth hH he ht0 ht1
  · intro s hs hst
    have e1 := recWidth_thresh hH hs he
    rw [hst] at e1
    grind

theorem driven_load {H e beta L : Rat} (hH : 0 < H)
    (he : 0 < e) (hb : 0 < beta)
    (h1 : beta < L) (h2 : L < sharpLoad e beta) :
    ∃ sigma : Rat, 0 < sigma
      ∧ load H sigma e beta = L
      ∧ ∀ s : Rat, 0 < s → load H s e beta = L
          → s = sigma := by
  have hpos : 0 < recWidthLoad H e beta L := by
    unfold recWidthLoad
    have hlt : 1 < e * beta / (L - beta) := by
      rw [lt_div_iff_of_pos (by grind : (0:Rat) < L - beta)]
      unfold sharpLoad sharpIndex at h2
      grind
    have e1 : 0 < e * beta / (L - beta) - 1 := by grind
    exact Rat.mul_pos hH e1
  refine ⟨recWidthLoad H e beta L, hpos, ?_, ?_⟩
  · exact load_recWidthLoad hH he hb (by grind)
  · intro s hs hsl
    have e1 := recWidthLoad_load hH hs he hb
    rw [hsl] at e1
    grind

theorem driven_margin {H e beta m : Rat} (hH : 0 < H)
    (he : 0 < e) (hb : 0 < beta)
    (h1 : beta - 1 < m) (h2 : m < sharpMargin e beta) :
    ∃ sigma : Rat, 0 < sigma
      ∧ margin H sigma e beta = m
      ∧ ∀ s : Rat, 0 < s → margin H s e beta = m
          → s = sigma := by
  have hL1 : beta < m + 1 := by grind
  have hL2 : m + 1 < sharpLoad e beta := by
    unfold sharpMargin at h2
    grind
  obtain ⟨sigma, hs, hload, huniq⟩ :=
    driven_load hH he hb hL1 hL2
  refine ⟨sigma, hs, ?_, ?_⟩
  · unfold margin
    rw [hload]
    grind
  · intro s hs2 hsm
    apply huniq s hs2
    unfold margin at hsm
    grind

theorem driven_excess {H e x : Rat} (hH : 0 < H)
    (he : 0 < e) (h1 : 0 < x) (h2 : x < e) :
    ∃ sigma : Rat, 0 < sigma
      ∧ excess H sigma e = x
      ∧ ∀ s : Rat, 0 < s → excess H s e = x
          → s = sigma := by
  let width := H * (e / x - 1)
  have quotient_gt : 1 < e / x := by
    rw [lt_div_iff_of_pos h1]
    grind
  have width_pos : 0 < width := Rat.mul_pos hH (by grind)
  have readout : excess H width e = x := by
    rw [excess_eq]
    have denominator_pos : 0 < H + width := by grind
    have denominator_ne : H + width ≠ 0 := by grind
    have target_ne : x ≠ 0 := by grind
    dsimp [width] at denominator_ne ⊢
    grind
  refine ⟨width, width_pos, readout, fun s hs same => ?_⟩
  apply sigma_eq_of_refIndex_eq hH hs width_pos he
  rw [refIndex, refIndex, same, readout]


/-! ## Main results -/

theorem tolerance_attainment {H e beta eps : Rat}
    (hH : 0 < H) (he : 0 < e)
    (hb : 0 < beta) (hb1 : beta < 1)
    (heps : 0 < eps) :
    (∃ sigma : Rat, 0 < sigma
    ∧ excess H sigma e < eps)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ 1 - eps < thresh H sigma e
    ∧ thresh H sigma e < 1)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ load H sigma e beta - beta < eps
    ∧ beta < load H sigma e beta)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ sharpThresh e < thresh H sigma e
    ∧ thresh H sigma e < sharpThresh e + eps)
    ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - betaRamp beta n < eps) := by
  exact ⟨exists_excess_lt hH he heps,
    exists_thresh_close_one hH he heps,
    exists_load_close_beta hH he hb hb1 heps,
    exists_thresh_close_sharp hH he heps,
    exists_betaRamp_close_one heps⟩

theorem finite_arrival_obstruction {H sigma e beta : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) :
    thresh H sigma e ≠ 1
    ∧ thresh H sigma e ≠ sharpThresh e
    ∧ load H sigma e beta ≠ beta
    ∧ yieldF H sigma e beta ≠ sharpYield e beta
    ∧ coneSq H sigma e beta ≠ 0
    ∧ excess H sigma e ≠ 0
    ∧ soft H sigma ≠ 1
    ∧ (∀ n : Nat, betaRamp beta n ≠ 1)
    ∧ (margin H sigma e beta = 0 ↔ sigma = critWidth H e beta)
    ∧ yieldF H sigma e beta < 1
    ∧ sharpThresh e < thresh H sigma e := by
  refine ⟨thresh_ne_one hH (by grind) he,
    thresh_ne_sharp hH hs he,
    load_ne_beta hH (by grind) he hb,
    yieldF_ne_sharp hH hs he hb,
    coneSq_ne_zero hH (by grind) he hb,
    excess_ne_zero hH (by grind) he,
    soft_ne_one hH hs,
    fun n => betaRamp_ne_one hb1 n, ?_,
    yieldF_lt_one hH (by grind) he hb,
    sharpThresh_lt_thresh hH hs he⟩
  constructor
  · intro h
    exact (sigma_eq_critWidth_iff_load hH hs hb1).mpr
      (margin_eq_zero_iff_load.mp h)
  · intro h
    exact margin_eq_zero_iff_load.mpr
      ((sigma_eq_critWidth_iff_load hH hs hb1).mp h)

theorem driven_attainment {H e beta t L m x : Rat}
    (hH : 0 < H) (he : 0 < e)
    (hb : 0 < beta) (ht1 : sharpThresh e < t)
    (ht2 : t < 1) (hL1 : beta < L)
    (hL2 : L < sharpLoad e beta) (hm1 : beta - 1 < m)
    (hm2 : m < sharpMargin e beta) (hx1 : 0 < x)
    (hx2 : x < e) :
    (∃ sigma : Rat, 0 < sigma
    ∧ thresh H sigma e = t
    ∧ ∀ s : Rat, 0 < s → thresh H s e = t → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ load H sigma e beta = L
    ∧ ∀ s : Rat, 0 < s → load H s e beta = L → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ margin H sigma e beta = m
    ∧ ∀ s : Rat, 0 < s → margin H s e beta = m → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ excess H sigma e = x
    ∧ ∀ s : Rat, 0 < s → excess H s e = x → s = sigma) := by
  exact ⟨driven_thresh hH he ht1 ht2,
    driven_load hH he hb hL1 hL2,
    driven_margin hH he hb hm1 hm2,
    driven_excess hH he hx1 hx2⟩

