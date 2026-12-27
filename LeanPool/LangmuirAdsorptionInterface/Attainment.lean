/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Interval

/-! # Langmuir adsorption interface: attainment

Wide width drives total coverage and each species
coverage below every tolerance and the empty share
above one minus every tolerance. Narrow width
recovers sharp total coverage to every tolerance,
with the exact gap formula. Driven width attains
every total, empty-share, and species-one target
below its sharp value, uniquely. Exact sharp
arrival at positive width, empty share zero, and
total coverage one are obstructed at finite width.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem sharpTotal_sub_totalCover
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    sharpTotal a b - totalCover H sigma a b
      = (a + b) * sigma
        / ((1 + a + b) * denom H sigma a b) := by
  unfold sharpTotal totalCover denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  grind

theorem wide_width_total_below
    {H a b eps : Rat} (hH : 0 < H) (ha : 0 < a)
    (hb : 0 < b) (heps : 0 < eps) :
    ∃ s : Rat, 0 < s
      ∧ totalCover H s a b < eps := by
  refine ⟨H * (a + b) / eps, ?_, ?_⟩
  · exact div_pos_of_pos_of_pos
      (Rat.mul_pos hH (by grind)) heps
  · have hs : 0 < H * (a + b) / eps :=
      div_pos_of_pos_of_pos
        (Rat.mul_pos hH (by grind)) heps
    unfold totalCover denom
    have hd := denom_pos hH hs ha hb
    unfold denom at hd
    rw [div_lt_iff_of_pos hd]
    have h1 : eps * (H * (a + b) / eps)
        = H * (a + b) := by
      have hne : eps ≠ 0 := by grind
      grind
    have h2 : 0 < eps * (H + H * (a + b)) :=
      Rat.mul_pos heps (by
        have h3 : 0 < H * (a + b) :=
          Rat.mul_pos hH (by grind)
        grind)
    grind

theorem wide_width_cover1_below
    {H a b eps : Rat} (hH : 0 < H) (ha : 0 < a)
    (hb : 0 < b) (heps : 0 < eps) :
    ∃ s : Rat, 0 < s
      ∧ cover1 H s a b < eps := by
  obtain ⟨s, hs, htot⟩ :=
    wide_width_total_below hH ha hb heps
  refine ⟨s, hs, ?_⟩
  have h1 : cover1 H s a b ≤ totalCover H s a b := by
    have h2 := total_eq_cover_add hH hs ha hb
    have h3 := cover2_pos hH hs ha hb
    grind
  grind

theorem wide_width_empty_above
    {H a b eps : Rat} (hH : 0 < H) (ha : 0 < a)
    (hb : 0 < b) (heps : 0 < eps) :
    ∃ s : Rat, 0 < s
      ∧ 1 - eps < emptyShare H s a b := by
  obtain ⟨s, hs, htot⟩ :=
    wide_width_total_below hH ha hb heps
  refine ⟨s, hs, ?_⟩
  have h1 := total_add_empty_eq_one hH hs ha hb
  grind

theorem finite_arrival_obstruction
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    emptyShare H sigma a b ≠ 0
      ∧ totalCover H sigma a b ≠ 1
      ∧ cover1 H sigma a b ≠ sharp1 a b
      ∧ totalCover H sigma a b ≠ sharpTotal a b
      ∧ emptyShare H sigma a b ≠ sharpEmpty a b
      ∧ cover1 H sigma a b ≠ 0
      ∧ cover2 H sigma a b ≠ 0 := by
  have h1 := emptyShare_pos hH hs ha hb
  have h2 := totalCover_lt_one hH hs ha hb
  have h3 := cover1_lt_sharp1 hH hs ha hb
  have h4 := total_lt_sharpTotal hH hs ha hb
  have h5 := empty_gt_sharpEmpty hH hs ha hb
  have h6 := cover1_pos hH hs ha hb
  have h7 := cover2_pos hH hs ha hb
  refine ⟨by grind, by grind, by grind, by grind,
    by grind, by grind, by grind⟩

theorem driven_empty_target {H a b e : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (he : sharpEmpty a b < e) (he1 : e < 1) :
    ∃ s : Rat, 0 < s
      ∧ emptyShare H s a b = e
      ∧ ∀ s2 : Rat, 0 < s2 →
          emptyShare H s2 a b = e → s2 = s := by
  have hend := emptyShare_recWidth hH ha hb he he1
  refine ⟨recWidth H (a + b) e, hend.1, hend.2, ?_⟩
  intro s2 hs2 h2
  have h3 : emptyShare H s2 a b
      = emptyShare H (recWidth H (a + b) e) a b := by
    rw [h2, hend.2]
  exact emptyShare_inj_width hH hs2 hend.1 ha hb h3

theorem driven_total_target {H a b t : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hsharp : t < sharpTotal a b) :
    ∃ s : Rat, 0 < s
      ∧ totalCover H s a b = t
      ∧ ∀ s2 : Rat, 0 < s2 →
          totalCover H s2 a b = t → s2 = s := by
  have sharp_sum : sharpEmpty a b + sharpTotal a b = 1 := by
    unfold sharpEmpty sharpTotal
    have denominator : 1 + a + b ≠ 0 := by grind
    grind
  obtain ⟨s, hs, readout, -⟩ := driven_empty_target hH ha hb
    (e := 1 - t) (by grind) (by grind)
  have total_at : totalCover H s a b = t := by
    have sum := total_add_empty_eq_one hH hs ha hb
    grind
  exact ⟨s, hs, total_at, fun s2 hs2 h2 =>
    totalCover_inj_width hH hs2 hs ha hb (h2.trans total_at.symm)⟩

private theorem cover1_eq_fraction_of_total {H s a b : Rat}
    (hH : 0 < H) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    cover1 H s a b = a / (a + b) * totalCover H s a b := by
  have positive := totalCover_pos hH hs ha hb
  have ratio := cover1_div_total hH hs ha hb
  have scaled := congrArg (fun value => value * totalCover H s a b) ratio
  rwa [Rat.div_mul_cancel (by grind : totalCover H s a b ≠ 0)] at scaled

theorem driven_cover1_target {H a b t : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hsharp : t < sharp1 a b) :
    ∃ s : Rat, 0 < s
      ∧ cover1 H s a b = t
      ∧ ∀ s2 : Rat, 0 < s2 →
          cover1 H s2 a b = t → s2 = s := by
  let share := a / (a + b)
  have share_pos : 0 < share := div_pos_of_pos_of_pos ha (by grind)
  have sharp_share : sharp1 a b = sharpTotal a b * share := by
    unfold sharp1 sharpTotal share
    have load_ne : a + b ≠ 0 := by grind
    have denominator : 1 + a + b ≠ 0 := by grind
    grind
  have total_target_pos : 0 < t / share := div_pos_of_pos_of_pos ht share_pos
  have total_target_lt : t / share < sharpTotal a b := by
    rw [Rat.div_lt_iff share_pos, ← sharp_share]
    exact hsharp
  obtain ⟨s, hs, total_at, -⟩ := driven_total_target hH ha hb total_target_pos total_target_lt
  have cover_at : cover1 H s a b = t := by
    rw [cover1_eq_fraction_of_total hH hs ha hb, total_at]
    have cancel := Rat.div_mul_cancel (a := t) (by grind : share ≠ 0)
    grind
  exact ⟨s, hs, cover_at, fun s2 hs2 h2 =>
    cover1_inj_width hH hs2 hs ha hb (h2.trans cover_at.symm)⟩

theorem narrow_width_total_near_sharp
    {H a b eps : Rat} (hH : 0 < H) (ha : 0 < a)
    (hb : 0 < b) (heps : 0 < eps) :
    ∃ s : Rat, 0 < s ∧ sharpTotal a b - eps < totalCover H s a b := by
  let delta := min (sharpTotal a b / 2) (eps / 2)
  have positive : 0 < sharpTotal a b := by
    unfold sharpTotal
    exact div_pos_of_pos_of_pos (by grind) (by grind)
  have delta_pos : 0 < delta := by dsimp [delta]; grind
  have delta_lt : delta < sharpTotal a b := by dsimp [delta]; grind
  have tolerance : delta < eps := by dsimp [delta]; grind
  obtain ⟨s, hs, readout, -⟩ := driven_total_target hH ha hb
    (t := sharpTotal a b - delta) (by grind) (by grind)
  exact ⟨s, hs, by rw [readout]; grind⟩

theorem tolerance_attainment {H a b : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) :
    (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
      ∧ totalCover H s a b < eps)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ cover1 H s a b < eps)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ 1 - eps < emptyShare H s a b)
      ∧ (∀ eps : Rat, 0 < eps → ∃ s : Rat, 0 < s
          ∧ sharpTotal a b - eps
              < totalCover H s a b) := by
  exact ⟨fun eps heps =>
      wide_width_total_below hH ha hb heps,
    fun eps heps =>
      wide_width_cover1_below hH ha hb heps,
    fun eps heps =>
      wide_width_empty_above hH ha hb heps,
    fun eps heps =>
      narrow_width_total_near_sharp hH ha hb heps⟩

theorem driven_attainment {H a b : Rat}
    (hH : 0 < H) (ha : 0 < a) (hb : 0 < b) :
    (∀ t : Rat, 0 < t → t < sharpTotal a b →
      ∃ s : Rat, 0 < s ∧ totalCover H s a b = t
        ∧ ∀ s2 : Rat, 0 < s2 →
            totalCover H s2 a b = t → s2 = s)
      ∧ (∀ e : Rat, sharpEmpty a b < e → e < 1 →
          ∃ s : Rat, 0 < s ∧ emptyShare H s a b = e
            ∧ ∀ s2 : Rat, 0 < s2 →
                emptyShare H s2 a b = e → s2 = s)
      ∧ (∀ t : Rat, 0 < t → t < sharp1 a b →
          ∃ s : Rat, 0 < s ∧ cover1 H s a b = t
            ∧ ∀ s2 : Rat, 0 < s2 →
                cover1 H s2 a b = t → s2 = s) := by
  exact ⟨fun t ht hsharp =>
      driven_total_target hH ha hb ht hsharp,
    fun e he he1 =>
      driven_empty_target hH ha hb he he1,
    fun t ht hsharp =>
      driven_cover1_target hH ha hb ht hsharp⟩
