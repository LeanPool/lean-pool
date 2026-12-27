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
interval. Two systems sharing one width have
overlapping recovered intervals; disjoint intervals
falsify with errors included.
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

theorem interval_common_width
    {H sigma a b c d e1 e2 f1 f2 : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (he1 : 0 < e1) (hf1 : 0 < f1)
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
  have hrec1 := recWidth_emptyShare hH hs ha hb
  have hrec2 := recWidth_emptyShare hH hs hc hd
  have hempty1_lt : emptyShare H sigma a b < 1 :=
    emptyShare_lt_one hH hs ha hb
  have hempty1_pos : 0 < emptyShare H sigma a b :=
    emptyShare_pos hH hs ha hb
  have hempty2_lt : emptyShare H sigma c d < 1 :=
    emptyShare_lt_one hH hs hc hd
  have hempty2_pos : 0 < emptyShare H sigma c d :=
    emptyShare_pos hH hs hc hd
  have hb1 : recWidth H (a + b) e1 ≤ sigma := by
    have hle := recWidth_le_of_le (L := a + b) hH (by grind) he1
      hlo hempty1_lt
    grind
  have hb2 : sigma ≤ recWidth H (a + b) e2 := by
    have hle := recWidth_le_of_le (L := a + b) hH (by grind)
      hempty1_pos hhi he2
    grind
  have hb3 : recWidth H (c + d) f1 ≤ sigma := by
    have hle := recWidth_le_of_le (L := c + d) hH (by grind) hf1
      glo hempty2_lt
    grind
  have hb4 : sigma ≤ recWidth H (c + d) f2 := by
    have hle := recWidth_le_of_le (L := c + d) hH (by grind)
      hempty2_pos ghi hf2
    grind
  exact ⟨by grind, by grind, hb1, hb2, hb3, hb4⟩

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
