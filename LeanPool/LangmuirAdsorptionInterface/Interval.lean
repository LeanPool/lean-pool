/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Basic

/-! # Langmuir adsorption interface: interval readouts

Interval empty-share readouts force sharp recovered
width bounds with endpoints attained and exact span.
A width interval traps both coverages, the total,
and the empty share between endpoint values, while
the selectivity ratio stays exact across the whole
interval. Two load systems share a nonnegative width
exactly when their inverse readout intervals overlap
at a nonnegative width. The endpoints of the clipped
intersection are attained whenever it is nonempty.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem recWidth_span {H L e1 e2 : Rat}
    (he1 : e1 < 1) (he2 : e2 < 1) :
    recWidth H L e2 - recWidth H L e1
      = H * L * (e2 - e1) / ((1 - e1) * (1 - e2)) := by
  unfold recWidth
  have h1 : (1 - e1) ≠ 0 := by grind
  have h2 : (1 - e2) ≠ 0 := by grind
  grind

theorem recWidth_le_of_le {H L e1 e2 : Rat}
    (hH : 0 < H) (hL : 0 < L) (he1 : 0 < e1)
    (h : e1 ≤ e2) (he2 : e2 < 1) :
    recWidth H L e1 ≤ recWidth H L e2 := by
  by_cases he : e1 = e2
  · rw [he]; grind
  · have hlt := recWidth_mono_readout hH hL he1
      (by grind) he2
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
  · rw [he]; grind
  · have hlt := cover1_antitone_width (s2 := s2) hH hs1 ha hb
      (by grind)
    grind

theorem cover2_le_of_le_width {H s1 s2 a b : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (ha : 0 < a)
    (hb : 0 < b) (h : s1 ≤ s2) :
    cover2 H s2 a b ≤ cover2 H s1 a b := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have hlt := cover2_antitone_width (s2 := s2) hH hs1 ha hb
      (by grind)
    grind

theorem totalCover_le_of_le_width
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 ≤ s2) :
    totalCover H s2 a b ≤ totalCover H s1 a b := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have hlt := totalCover_antitone_width (s2 := s2) hH hs1
      ha hb (by grind)
    grind

theorem emptyShare_le_of_le_width
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (h : s1 ≤ s2) :
    emptyShare H s1 a b ≤ emptyShare H s2 a b := by
  by_cases he : s1 = s2
  · rw [he]; grind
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
  have he0 : 0 < e1 := by
    unfold sharpEmpty at he1
    have h1 : (0:Rat) < 1 / (1 + a + b) :=
      div_pos_of_pos_of_pos (by grind) (by grind)
    grind
  have hempty_lt : emptyShare H sigma a b < 1 :=
    emptyShare_lt_one hH hs ha hb
  have hempty_pos : 0 < emptyShare H sigma a b :=
    emptyShare_pos hH hs ha hb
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
  · have hle := recWidth_le_of_le (L := a + b) hH (by grind) he0
      hlo hempty_lt
    grind
  · have hle := recWidth_le_of_le (L := a + b) hH (by grind)
      hempty_pos hhi he2
    grind

theorem interval_width_bounds
    {H s1 s2 a b : Rat} (hH : 0 < H) (hs1 : 0 < s1)
    (ha : 0 < a) (hb : 0 < b) (_h : s1 ≤ s2) :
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
    (hhi : totalCover H sigma a b ≤ t2)
    (ht2 : t2 < 1) :
    recWidth H (a + b) (1 - t2) ≤ sigma
      ∧ sigma ≤ recWidth H (a + b) (1 - t1) := by
  have hsum := total_add_empty_eq_one hH hs ha hb
  have hrec := recWidth_emptyShare hH hs ha hb
  have hempty_pos : 0 < emptyShare H sigma a b :=
    emptyShare_pos hH hs ha hb
  have hempty_lt : emptyShare H sigma a b < 1 :=
    emptyShare_lt_one hH hs ha hb
  constructor
  · have hle := recWidth_le_of_le (L := a + b) hH (by grind)
      (by grind : (0:Rat) < 1 - t2)
      (by grind) hempty_lt
    grind
  · have hle := recWidth_le_of_le (L := a + b) (e2 := 1 - t1) hH (by grind)
      hempty_pos (by grind) (by grind)
    grind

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
