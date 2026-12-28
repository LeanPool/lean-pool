/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional

/-! # Langmuir adsorption interface: interval readouts

An empty-share interval strictly above the sharp value and below one
has sharp inverse bounds with attained endpoints and exact span.
For positive scale and loads, a width interval with a positive lower
endpoint bounds the two coverages, total coverage and empty share by
their endpoint values. The selectivity ratio stays exact. Two load systems share a nonnegative width
exactly when their inverse readout intervals overlap
at a nonnegative width. The endpoints of the clipped
intersection are attained whenever it is nonempty.
A calibrated increment to one load gives an exact joint recovery criterion for
width and total load from two empty-share measurements.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem recWidth_span {H L e1 e2 : Rat}
    (he1 : e1 < 1) (he2 : e2 < 1) :
    recWidth H L e2 - recWidth H L e1
      = H * L * (e2 - e1) / ((1 - e1) * (1 - e2)) := by
  have fraction (e : Rat) (he : e < 1) :
      recWidth H L e = (H * (L + 1) * e + (-H)) / ((-1) * e + 1) := by
    have denominator : 1 - e ≠ 0 := by grind
    unfold recWidth
    grind
  have difference := TauCeti.moebius_sub_moebius (a := H * (L + 1)) (b := -H)
    (c := (-1 : Rat)) (d := 1) (w := e1) (t := e2) (by grind) (by grind)
  rw [fraction e2 he2, fraction e1 he1, difference]
  congr 1 <;> ring

theorem recWidth_le_of_le {H L e1 e2 : Rat}
    (hH : 0 < H) (hL : 0 < L) (h : e1 ≤ e2) (he2 : e2 < 1) :
    recWidth H L e1 ≤ recWidth H L e2 := by
  by_cases he : e1 = e2
  · rw [he]
  · have hlt := recWidth_mono_readout (e1 := e1) hH hL (by grind) he2
    grind

theorem emptyShare_recWidth {H a b e : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (he : sharpEmpty a b < e) (he1 : e < 1) :
    0 < recWidth H (a + b) e
      ∧ emptyShare H (recWidth H (a + b) e) a b
          = e := by
  unfold recWidth emptyShare denom sharpEmpty at *
  have hL : 0 < a + b := by grind
  have hpos : 0 < H * (a + b) := Rat.mul_pos hH hL
  have he0 : 0 < e := by
    have h1 : (0:Rat) < 1 / (1 + a + b) :=
      div_pos_of_pos_of_pos (by grind) (by grind)
    grind
  constructor
  · have h1 : 1 < e * (a + b) / (1 - e) := by
      rw [lt_div_iff_of_pos (by grind)]
      rw [div_lt_iff_of_pos (by grind)] at he
      grind
    have h2 : 0 < e * (a + b) / (1 - e) - 1 := by
      grind
    exact Rat.mul_pos hH h2
  · have hne1 : (1 - e) ≠ 0 := by grind
    have hne2 : H ≠ 0 := by grind
    grind

theorem cover1_le_of_le_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 ≤ s2) :
    cover1 H s2 a b ≤ cover1 H s1 a b := by
  by_cases he : s1 = s2
  · rw [he]
  · have hlt := cover1_antitone_width (s2 := s2) hH hs1 ha hb
      (by grind)
    grind

theorem cover2_le_of_le_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 ≤ s2) :
    cover2 H s2 a b ≤ cover2 H s1 a b := by
  by_cases he : s1 = s2
  · rw [he]
  · have hlt := cover2_antitone_width (s2 := s2) hH hs1 ha hb
      (by grind)
    grind

theorem totalCover_le_of_le_width
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 ≤ s2) :
    totalCover H s2 a b ≤ totalCover H s1 a b := by
  by_cases he : s1 = s2
  · rw [he]
  · have hlt := totalCover_antitone_width (s2 := s2) hH hs1
      ha hb (by grind)
    grind

theorem emptyShare_le_of_le_width
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 ≤ s2) :
    emptyShare H s1 a b ≤ emptyShare H s2 a b := by
  by_cases he : s1 = s2
  · rw [he]
  · have hlt := emptyShare_mono_width (s2 := s2) hH hs1 ha hb
      (by grind)
    grind

theorem interval_readout_bounds
    {H sigma a b e1 e2 : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (he1 : sharpEmpty a b < e1)
    (hlo : e1 ≤ emptyShare H sigma a b)
    (hhi : emptyShare H sigma a b ≤ e2)
    (he2 : e2 < 1) :
    recWidth H (a + b) e1 ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) e2
      ∧ recWidth H (a + b) e2
          - recWidth H (a + b) e1
          = H * (a + b) * (e2 - e1)
            / ((1 - e1) * (1 - e2))
      ∧ emptyShare H (recWidth H (a + b) e1) a b
          = e1
      ∧ emptyShare H (recWidth H (a + b) e2) a b
          = e2 := by
  have hrec := recWidth_emptyShare hH hs ha hb
  have hempty_lt : emptyShare H sigma a b < 1 := emptyShare_lt_one hH hs ha hb
  have hspan := recWidth_span (H := H) (L := a + b)
    (show e1 < 1 by grind) he2
  have hend1 := emptyShare_recWidth hH ha hb he1
    (show e1 < 1 by grind)
  have hend2 := emptyShare_recWidth hH ha hb
    (by
      have h1 : sharpEmpty a b
          < emptyShare H sigma a b :=
        empty_gt_sharpEmpty hH hs ha hb
      grind) he2
  refine ⟨?_, ?_, hspan, hend1.2, hend2.2⟩
  · have hle := recWidth_le_of_le (L := a + b) hH (by grind) hlo hempty_lt
    grind
  · have hle := recWidth_le_of_le (L := a + b) hH (by grind) hhi he2
    grind

theorem interval_width_bounds
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) :
    (∀ s : Rat, s1 ≤ s → s ≤ s2 →
      cover1 H s2 a b ≤ cover1 H s a b
        ∧ cover1 H s a b ≤ cover1 H s1 a b
        ∧ cover2 H s2 a b ≤ cover2 H s a b
        ∧ cover2 H s a b ≤ cover2 H s1 a b
        ∧ totalCover H s2 a b ≤ totalCover H s a b
        ∧ totalCover H s a b ≤ totalCover H s1 a b
        ∧ emptyShare H s1 a b ≤ emptyShare H s a b
        ∧ emptyShare H s a b ≤ emptyShare H s2 a b
        ∧ cover1 H s a b / cover2 H s a b
            = selectivity a b) := by
  intro s hslo hshi
  have hspos : 0 < s := by grind
  exact ⟨cover1_le_of_le_width hH hspos ha hb hshi,
    cover1_le_of_le_width hH hs1 ha hb hslo,
    cover2_le_of_le_width hH hspos ha hb hshi,
    cover2_le_of_le_width hH hs1 ha hb hslo,
    totalCover_le_of_le_width hH hspos ha hb hshi,
    totalCover_le_of_le_width hH hs1 ha hb hslo,
    emptyShare_le_of_le_width hH hs1 ha hb hslo,
    emptyShare_le_of_le_width hH hspos ha hb hshi,
    cover_ratio_eq_selectivity hH hspos ha hb⟩

/-- The measured empty share lies in the closed readout band. -/
@[expose] def emptyShareInBand (H sigma a b low high : Rat) : Prop :=
  low ≤ emptyShare H sigma a b ∧ emptyShare H sigma a b ≤ high

private theorem emptyShare_width_order {H sigma a b e : Rat}
    (hH : 0 < H) (hwidth : 0 ≤ sigma) (ha : 0 < a) (hb : 0 < b) (he : e < 1) :
    (e ≤ emptyShare H sigma a b ↔ recWidth H (a + b) e ≤ sigma) ∧
    (emptyShare H sigma a b ≤ e ↔ sigma ≤ recWidth H (a + b) e) := by
  have denominator := denom_pos_of_nonneg hH hwidth (by grind : 0 ≤ a) (by grind : 0 ≤ b)
  have emptyDenominator : 0 < 1 - e := by grind
  have recovered : (H + recWidth H (a + b) e) * (1 - e) = H * e * (a + b) := by
    unfold recWidth
    have nonzero : 1 - e ≠ 0 := by grind
    grind
  have order (u v : Rat) : u ≤ v ↔ (H + u) * (1 - e) ≤ (H + v) * (1 - e) := by
    constructor
    · intro less
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (by grind : 0 ≤ 1 - e)
    · intro shifted
      by_cases less : u ≤ v
      · exact less
      · have contrary : (H + v) * (1 - e) < (H + u) * (1 - e) :=
          Rat.mul_lt_mul_of_pos_right (by grind) emptyDenominator
        grind
  constructor
  · unfold emptyShare
    rw [le_div_iff_of_pos denominator, order (recWidth H (a + b) e) sigma, recovered]
    unfold denom
    constructor <;> intro bound <;> grind
  · unfold emptyShare
    rw [div_le_iff_of_pos denominator, order sigma (recWidth H (a + b) e), recovered]
    unfold denom
    constructor <;> intro bound <;> grind

private theorem emptyShareInBand_iff_width {H sigma a b low high : Rat}
    (hH : 0 < H) (hwidth : 0 ≤ sigma) (ha : 0 < a) (hb : 0 < b)
    (hlow : low < 1) (hhigh : high < 1) :
    emptyShareInBand H sigma a b low high ↔
      recWidth H (a + b) low ≤ sigma ∧ sigma ≤ recWidth H (a + b) high := by
  simp only [emptyShareInBand, (emptyShare_width_order hH hwidth ha hb hlow).1,
    (emptyShare_width_order hH hwidth ha hb hhigh).2]

/-- The admissible widths are precisely the intersection of the two inverse
width intervals with the nonnegative half-line. A common width exists exactly
when the resulting lower endpoint is at most the upper endpoint. -/
theorem interval_common_width_iff {H a b c d e1 e2 f1 f2 : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he1 : e1 < 1) (he2 : e2 < 1) (hf1 : f1 < 1) (hf2 : f2 < 1) :
    let lower := max 0 (max (recWidth H (a + b) e1) (recWidth H (c + d) f1))
    let upper := min (recWidth H (a + b) e2) (recWidth H (c + d) f2)
    (∀ sigma : Rat, (0 ≤ sigma ∧ emptyShareInBand H sigma a b e1 e2 ∧
      emptyShareInBand H sigma c d f1 f2) ↔ (lower ≤ sigma ∧ sigma ≤ upper)) ∧
    ((∃ sigma : Rat, 0 ≤ sigma ∧ emptyShareInBand H sigma a b e1 e2 ∧
      emptyShareInBand H sigma c d f1 f2) ↔ lower ≤ upper) := by
  intro lower upper
  have exactBounds (sigma : Rat) :
      (0 ≤ sigma ∧ emptyShareInBand H sigma a b e1 e2 ∧
        emptyShareInBand H sigma c d f1 f2) ↔ (lower ≤ sigma ∧ sigma ≤ upper) := by
    constructor
    · rintro ⟨nonnegative, first, second⟩
      rw [emptyShareInBand_iff_width hH nonnegative ha hb he1 he2] at first
      rw [emptyShareInBand_iff_width hH nonnegative hc hd hf1 hf2] at second
      dsimp [lower, upper]
      grind
    · rintro ⟨lowerBound, upperBound⟩
      dsimp [lower, upper] at lowerBound upperBound
      have nonnegative : 0 ≤ sigma := by grind
      refine ⟨nonnegative, ?_, ?_⟩
      · rw [emptyShareInBand_iff_width hH nonnegative ha hb he1 he2]
        grind
      · rw [emptyShareInBand_iff_width hH nonnegative hc hd hf1 hf2]
        grind
  refine ⟨exactBounds, ?_⟩
  constructor
  · rintro ⟨sigma, fits⟩
    have bounds := (exactBounds sigma).mp fits
    grind
  · intro compatible
    exact ⟨lower, (exactBounds lower).mpr ⟨by grind, compatible⟩⟩

theorem interval_common_width
    {H sigma a b c d e1 e2 f1 f2 : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (hlo : e1 ≤ emptyShare H sigma a b)
    (hhi : emptyShare H sigma a b ≤ e2)
    (he2 : e2 < 1)
    (glo : f1 ≤ emptyShare H sigma c d)
    (ghi : emptyShare H sigma c d ≤ f2)
    (hf2 : f2 < 1) :
    ¬ recWidth H (a + b) e2
        < recWidth H (c + d) f1
      ∧ ¬ recWidth H (c + d) f2
          < recWidth H (a + b) e1
      ∧ recWidth H (a + b) e1 ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) e2
      ∧ recWidth H (c + d) f1 ≤ sigma
      ∧ sigma ≤ recWidth H (c + d) f2 := by
  have first := (emptyShareInBand_iff_width hH hs ha hb
    (by grind : e1 < 1) he2).mp ⟨hlo, hhi⟩
  have second := (emptyShareInBand_iff_width hH hs hc hd
    (by grind : f1 < 1) hf2).mp ⟨glo, ghi⟩
  exact ⟨by grind, by grind, first.1, first.2, second.1, second.2⟩

theorem interval_total_readout_bounds
    {H sigma a b t1 t2 : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (ht1 : 0 < t1)
    (hlo : t1 ≤ totalCover H sigma a b)
    (hhi : totalCover H sigma a b ≤ t2) :
    recWidth H (a + b) (1 - t2) ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) (1 - t1) := by
  have hsum := total_add_empty_eq_one hH hs ha hb
  have hrec := recWidth_emptyShare hH hs ha hb
  have hempty_lt : emptyShare H sigma a b < 1 :=
    emptyShare_lt_one hH hs ha hb
  have lower : 1 - t2 ≤ emptyShare H sigma a b := by grind
  have upper : emptyShare H sigma a b ≤ 1 - t1 := by grind
  have load_pos : 0 < a + b := by grind
  rw [← hrec]
  exact ⟨recWidth_le_of_le hH load_pos lower hempty_lt,
    recWidth_le_of_le hH load_pos upper (by grind)⟩

theorem interval_empty_width_traps
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 < s2) :
    emptyShare H s1 a b < emptyShare H s2 a b
      ∧ totalCover H s2 a b < totalCover H s1 a b
      ∧ cover1 H s2 a b < cover1 H s1 a b
      ∧ cover2 H s2 a b < cover2 H s1 a b := by
  exact ⟨emptyShare_mono_width hH hs1 ha hb h,
    totalCover_antitone_width hH hs1 ha hb h,
    cover1_antitone_width hH hs1 ha hb h,
    cover2_antitone_width hH hs1 ha hb h⟩

/-! ## Recovery after a calibrated load increment -/

/-- The occupied-to-empty odds associated with an empty share. -/
@[expose] def emptyOdds (empty : Rat) : Rat :=
  (1 - empty) / empty

private theorem emptyOdds_le_iff {first second : Rat}
    (firstPositive : 0 < first) (secondPositive : 0 < second) :
    emptyOdds first ≤ emptyOdds second ↔ second ≤ first := by
  unfold emptyOdds
  rw [div_le_iff_of_pos firstPositive]
  have rearranged : (1 - second) / second * first = (1 - second) * first / second := by
    have secondNonzero : second ≠ 0 := by grind
    grind
  rw [rearranged, le_div_iff_of_pos secondPositive]
  grind

private theorem emptyOdds_emptyShare {H sigma a b : Rat} (scalePositive : 0 < H)
    (widthNonnegative : 0 ≤ sigma) (firstPositive : 0 < a) (secondPositive : 0 < b) :
    emptyOdds (emptyShare H sigma a b) = soft H sigma * (a + b) := by
  have denominator := denom_pos_of_nonneg scalePositive widthNonnegative
    (by grind : 0 ≤ a) (by grind : 0 ≤ b)
  unfold emptyOdds emptyShare soft
  have widthSum : 0 < H + sigma := by grind
  have denominatorNonzero : denom H sigma a b ≠ 0 := by grind
  have widthSumNonzero : H + sigma ≠ 0 := by grind
  unfold denom at denominatorNonzero ⊢
  grind

private theorem emptyShareInBand_iff_odds {H sigma a b low high : Rat}
    (scalePositive : 0 < H) (widthNonnegative : 0 ≤ sigma)
    (firstPositive : 0 < a) (secondPositive : 0 < b)
    (lowPositive : 0 < low) (highPositive : 0 < high) :
    emptyShareInBand H sigma a b low high ↔
      emptyOdds high ≤ soft H sigma * (a + b) ∧
      soft H sigma * (a + b) ≤ emptyOdds low := by
  have denominator := denom_pos_of_nonneg scalePositive widthNonnegative
    (by grind : 0 ≤ a) (by grind : 0 ≤ b)
  have sharePositive : 0 < emptyShare H sigma a b :=
    div_pos_of_pos_of_pos (by grind : 0 < H + sigma) denominator
  rw [← emptyOdds_emptyShare scalePositive widthNonnegative firstPositive secondPositive]
  unfold emptyShareInBand
  rw [(emptyOdds_le_iff highPositive sharePositive),
    (emptyOdds_le_iff sharePositive lowPositive), and_comm]

/-- For ordered positive readout bands with baseline upper endpoint below one, at positive
scale and increment and nonnegative width, the shifted odds bands give exactly the feasible
attenuated total loads. Every point is realized by positive loads. -/
theorem calibrated_load_width_band_iff {H sigma increment total lower upper raisedLower
    raisedUpper : Rat} (scalePositive : 0 < H) (widthNonnegative : 0 ≤ sigma)
    (incrementPositive : 0 < increment) (lowerPositive : 0 < lower)
    (lowerLeUpper : lower ≤ upper) (upperLtOne : upper < 1)
    (raisedLowerPositive : 0 < raisedLower) (raisedLowerLeUpper : raisedLower ≤ raisedUpper) :
    let factor := soft H sigma
    (∃ a b : Rat, 0 < a ∧ 0 < b ∧ a + b = total ∧
      emptyShareInBand H sigma a b lower upper ∧
      emptyShareInBand H sigma (a + increment) b raisedLower raisedUpper) ↔
    max (emptyOdds upper) (emptyOdds raisedUpper - factor * increment) ≤ factor * total ∧
      factor * total ≤ min (emptyOdds lower) (emptyOdds raisedLower - factor * increment) := by
  have upperPositive : 0 < upper := by grind
  have raisedUpperPositive : 0 < raisedUpper := by grind
  have oddsPositive : 0 < emptyOdds upper :=
    div_pos_of_pos_of_pos (by grind : 0 < 1 - upper) upperPositive
  have firstBand {a b : Rat} (firstPositive : 0 < a) (secondPositive : 0 < b) :=
    emptyShareInBand_iff_odds scalePositive widthNonnegative firstPositive secondPositive
      lowerPositive upperPositive
  have raisedBand {a b : Rat} (firstPositive : 0 < a) (secondPositive : 0 < b) :=
    emptyShareInBand_iff_odds scalePositive widthNonnegative
      (by grind : 0 < a + increment) secondPositive raisedLowerPositive raisedUpperPositive
  dsimp only
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨a, b, ha, hb, totalEq, baselineFits, raisedFits⟩
    have baselineBounds := (firstBand ha hb).mp baselineFits
    have raisedBounds := (raisedBand ha hb).mp raisedFits
    have shifted : soft H sigma * (a + increment + b) =
        soft H sigma * total + soft H sigma * increment := by rw [← totalEq]; ring
    rw [totalEq] at baselineBounds
    rw [shifted] at raisedBounds
    grind
  · intro bounds
    have factorPositive : 0 < soft H sigma :=
      div_pos_of_pos_of_pos scalePositive (by grind : 0 < H + sigma)
    have productPositive : 0 < soft H sigma * total := by grind
    have totalPositive : 0 < total := by
      by_contra! nonpositive
      have productNonpositive : soft H sigma * total ≤ 0 := by
        calc
          soft H sigma * total ≤ soft H sigma * 0 :=
            Rat.mul_le_mul_of_nonneg_left nonpositive (by grind)
          _ = 0 := by simp
      grind
    let half := total / 2
    have halfPositive : 0 < half := div_pos_of_pos_of_pos totalPositive (by decide)
    have totalEq : half + half = total := by dsimp [half]; ring
    have shifted : soft H sigma * (half + increment + half) =
        soft H sigma * total + soft H sigma * increment := by rw [← totalEq]; ring
    refine ⟨half, half, halfPositive, halfPositive, totalEq, ?_, ?_⟩
    · apply (firstBand halfPositive halfPositive).mpr
      rw [totalEq]
      grind
    · apply (raisedBand halfPositive halfPositive).mpr
      rw [shifted]
      grind

/-- With positive scale and loads, two shares measured across a known positive increment
determine width and total load. The positive odds difference is at most the increment. -/
theorem calibrated_load_width_recovery {H sigma a b increment : Rat}
    (scalePositive : 0 < H) (widthNonnegative : 0 ≤ sigma)
    (firstPositive : 0 < a) (secondPositive : 0 < b) (incrementPositive : 0 < increment) :
    let baseline := emptyOdds (emptyShare H sigma a b)
    let change := emptyOdds (emptyShare H sigma (a + increment) b) - baseline
    0 < change ∧ change ≤ increment ∧
      sigma = H * (increment / change - 1) ∧ a + b = increment * baseline / change := by
  dsimp only
  rw [emptyOdds_emptyShare scalePositive widthNonnegative firstPositive secondPositive,
    emptyOdds_emptyShare scalePositive widthNonnegative
      (by grind : 0 < a + increment) secondPositive]
  have change : soft H sigma * (a + increment + b) - soft H sigma * (a + b) =
      soft H sigma * increment := by ring
  rw [change]
  have denominatorPositive : 0 < H + sigma := by grind
  have factorPositive : 0 < soft H sigma :=
    div_pos_of_pos_of_pos scalePositive denominatorPositive
  have factorLeOne : soft H sigma ≤ 1 := by
    unfold soft
    rw [div_le_iff_of_pos denominatorPositive]
    grind
  refine ⟨Rat.mul_pos factorPositive incrementPositive, ?_, ?_, ?_⟩
  · simpa only [one_mul] using
      Rat.mul_le_mul_of_nonneg_right factorLeOne (by grind : 0 ≤ increment)
  · unfold soft
    have denominatorNonzero : H + sigma ≠ 0 := by grind
    have scaleNonzero : H ≠ 0 := by grind
    have incrementNonzero : increment ≠ 0 := by grind
    grind
  · have factorNonzero : soft H sigma ≠ 0 := by grind
    have incrementNonzero : increment ≠ 0 := by grind
    grind

/-- At positive scale and increment, ordered positive bands with baseline upper endpoint below
one fit a nonnegative width exactly when its attenuated increment lies between the odds gaps. -/
theorem calibrated_width_band_iff {H sigma increment lower upper raisedLower
    raisedUpper : Rat} (scalePositive : 0 < H) (widthNonnegative : 0 ≤ sigma)
    (incrementPositive : 0 < increment) (lowerPositive : 0 < lower)
    (lowerLeUpper : lower ≤ upper) (upperLtOne : upper < 1)
    (raisedLowerPositive : 0 < raisedLower) (raisedLowerLeUpper : raisedLower ≤ raisedUpper) :
    let shift := soft H sigma * increment
    (∃ a b : Rat, 0 < a ∧ 0 < b ∧ emptyShareInBand H sigma a b lower upper ∧
      emptyShareInBand H sigma (a + increment) b raisedLower raisedUpper) ↔
    emptyOdds raisedUpper - emptyOdds lower ≤ shift ∧
      shift ≤ emptyOdds raisedLower - emptyOdds upper := by
  let factor := soft H sigma
  let low := max (emptyOdds upper) (emptyOdds raisedUpper - factor * increment)
  let high := min (emptyOdds lower) (emptyOdds raisedLower - factor * increment)
  have joint (total : Rat) :
      (∃ a b : Rat, 0 < a ∧ 0 < b ∧ a + b = total ∧
        emptyShareInBand H sigma a b lower upper ∧
        emptyShareInBand H sigma (a + increment) b raisedLower raisedUpper) ↔
      low ≤ factor * total ∧ factor * total ≤ high :=
    calibrated_load_width_band_iff scalePositive widthNonnegative incrementPositive
      lowerPositive lowerLeUpper upperLtOne raisedLowerPositive raisedLowerLeUpper
  have factorPositive : 0 < factor :=
    div_pos_of_pos_of_pos scalePositive (by grind : 0 < H + sigma)
  have factorNonzero : factor ≠ 0 := by grind
  have baselineOrder : emptyOdds upper ≤ emptyOdds lower :=
    (emptyOdds_le_iff (by grind : 0 < upper) lowerPositive).mpr lowerLeUpper
  have raisedOrder : emptyOdds raisedUpper ≤ emptyOdds raisedLower :=
    (emptyOdds_le_iff (by grind : 0 < raisedUpper) raisedLowerPositive).mpr
      raisedLowerLeUpper
  have overlap : low ≤ high ↔ emptyOdds raisedUpper - emptyOdds lower ≤ factor * increment ∧
      factor * increment ≤ emptyOdds raisedLower - emptyOdds upper := by
    dsimp only [low, high]
    rw [max_le_iff, le_min_iff, le_min_iff]
    grind
  change _ ↔ emptyOdds raisedUpper - emptyOdds lower ≤ factor * increment ∧
    factor * increment ≤ emptyOdds raisedLower - emptyOdds upper
  rw [← overlap]
  constructor
  · rintro ⟨a, b, ha, hb, first, second⟩
    obtain ⟨lowerBound, upperBound⟩ := (joint (a + b)).mp ⟨a, b, ha, hb, rfl, first, second⟩
    exact le_trans lowerBound upperBound
  · intro endpoints
    have loadAttains : factor * (low / factor) = low := by grind
    obtain ⟨a, b, ha, hb, -, first, second⟩ := (joint (low / factor)).mpr
      ⟨by rw [loadAttains], by rwa [loadAttains]⟩
    exact ⟨a, b, ha, hb, first, second⟩

end
end LeanPool.LangmuirAdsorptionInterface
