/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import Mathlib.Data.Finset.Sort
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.ReflectionGrid

/-! The first sampled Brownian visit to the left-hand hypograph. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The first crossing of the leftward Gaussian walk against the wedge heights. -/
noncomputable def rootLeftFirstHit (h : FiniteWedge) (z : ℝ) (w : h.sites → ℝ) :
    Option (ℝ × ℝ) := by
  classical
  let X := fun y : h.sites => z + gridBrownian h.sites w y
  let hit := ((Finset.univ.filter fun y : h.sites =>
    y.val ≤ 0 ∧ X y ≤ h.height y).sort (· ≥ ·)).head?
  exact hit.map fun y => (-y.val, X y)

/-- The bijection from the packed labels to the spatial sites of the reflected wedge. -/
noncomputable def packedReflectedLabel {k : ℕ} (h : TASEP.PackedWedge k) :
    Fin (k + 1) ≃ (packedReflectionWedge h (h.time 0)).sites := by
  classical
  let f (i : Fin (k + 1)) : (packedReflectionWedge h (h.time 0)).sites :=
    ⟨h.time 0 - h.time i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply h.time_strictMono.injective
    have he := congrArg Subtype.val hij
    change h.time 0 - h.time i = h.time 0 - h.time j at he
    linarith
  · intro x
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩

theorem packedReflectedLabel_val {k : ℕ} (h : TASEP.PackedWedge k) (i : Fin (k + 1)) :
    (packedReflectedLabel h i).val = h.time 0 - h.time i := rfl

theorem packedReflectedLabel_height {k : ℕ} (h : TASEP.PackedWedge k) (i : Fin (k + 1)) :
    (packedReflectionWedge h (h.time 0)).height (packedReflectedLabel h i) = h.height i := by
  classical
  change (∑ j, if h.time 0 - h.time j = h.time 0 - h.time i then h.height j else 0) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : h.time 0 - h.time j ≠ h.time 0 - h.time i := by
      intro he
      exact hj (h.time_strictMono.injective (by linarith))
    rw [ite_eq_right hne]
  · simp

/-- The preceding wedge label, using zero when the input label is zero. -/
def hitPreviousLabel {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨i.val - 1, (Nat.sub_le ..).trans_lt i.isLt⟩

theorem packedReflectedLabel_variance {k : ℕ} (h : TASEP.PackedWedge k) (i : Fin (k + 1)) :
    gridIncrementVariance (packedReflectionWedge h (h.time 0)).sites (packedReflectedLabel h i) =
      Real.toNNReal (2 * (h.time i - h.time (hitPreviousLabel i))) := by
  classical
  let g := packedReflectionWedge h (h.time 0)
  let e := packedReflectedLabel h
  have he (j : Fin (k + 1)) : (e j).val = h.time 0 - h.time j := rfl
  have hnonpos (j : Fin (k + 1)) : (e j).val ≤ 0 := by
    rw [he]
    exact sub_nonpos.mpr (h.time_strictMono.monotone (Fin.zero_le j))
  have habs (j : Fin (k + 1)) : |(e j).val| = h.time j - h.time 0 := by
    rw [abs_of_nonpos (hnonpos j), he]
    ring
  change gridIncrementVariance g.sites (e i) = _
  unfold gridIncrementVariance
  let S := insert (0 : ℝ)
    ((g.sites.filter fun y => 0 < (e i).val * y ∧ |y| < |(e i).val|).image abs)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hx : S.max' hS = h.time (hitPreviousLabel i) - h.time 0 := by
    have hP : h.time 0 ≤ h.time (hitPreviousLabel i) :=
      h.time_strictMono.monotone (Fin.zero_le _)
    apply le_antisymm
    · apply Finset.max'_le
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact sub_nonneg.mpr hP
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hyS, _, hyi⟩ := Finset.mem_filter.mp hy
      obtain ⟨j, hj⟩ := e.surjective ⟨y, hyS⟩
      have hj' : (e j).val = y := congrArg Subtype.val hj
      rw [← hj', habs, habs] at hyi
      have hji : j < i := h.time_strictMono.lt_iff_lt.mp (by linarith)
      have hprev : j ≤ hitPreviousLabel i := by
        change j.val ≤ i.val - 1
        exact Nat.le_sub_one_of_lt hji
      rw [← hj', habs]
      exact sub_le_sub_right (h.time_strictMono.monotone hprev) _
    · apply Finset.le_max'
      by_cases hp : hitPreviousLabel i = 0
      · exact Finset.mem_insert.mpr (Or.inl (by rw [hp, sub_self]))
      have hprev : hitPreviousLabel i < i := by
        change i.val - 1 < i.val
        have hpos : i.val ≠ 0 := fun hi => hp (Fin.ext (by simp [hitPreviousLabel, hi]))
        omega
      have hp0 : 0 < hitPreviousLabel i := Fin.pos_iff_ne_zero.mpr hp
      have hneg : (e (hitPreviousLabel i)).val < 0 := by
        rw [he]
        exact sub_neg.mpr (h.time_strictMono hp0)
      have hineg : (e i).val < 0 := by
        rw [he]
        exact sub_neg.mpr (h.time_strictMono (hp0.trans hprev))
      apply Finset.mem_insert_of_mem
      rw [← habs]
      apply Finset.mem_image_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨(e (hitPreviousLabel i)).property, mul_pos_of_neg_of_neg hineg hneg, ?_⟩
      rw [habs, habs]
      exact sub_lt_sub_right (h.time_strictMono hprev) _
  change Real.toNNReal (2 * (|(e i).val| - S.max' hS)) = _
  rw [hx, habs]
  congr 1
  ring

theorem packedReflectedLabel_brownian {k : ℕ} (h : TASEP.PackedWedge k)
    (w : (packedReflectionWedge h (h.time 0)).sites → ℝ) (i : Fin (k + 1)) :
    gridBrownian (packedReflectionWedge h (h.time 0)).sites w (packedReflectedLabel h i) =
      ∑ j : Fin (k + 1), if 0 < j ∧ j ≤ i then w (packedReflectedLabel h j) else 0 := by
  classical
  let e := packedReflectedLabel h
  unfold gridBrownian
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  have hn (a : Fin (k + 1)) : (e a).val ≤ 0 :=
    sub_nonpos.mpr (h.time_strictMono.monotone (Fin.zero_le a))
  have he (a : Fin (k + 1)) : (e a).val = h.time 0 - h.time a := rfl
  have hneg (a : Fin (k + 1)) : (e a).val < 0 ↔ 0 < a := by
    rw [he, sub_neg, h.time_strictMono.lt_iff_lt]
  have hle : |(e j).val| ≤ |(e i).val| ↔ j ≤ i := by
    rw [abs_of_nonpos (hn _), abs_of_nonpos (hn _), neg_le_neg_iff, he, he,
      sub_le_sub_iff_left, h.time_strictMono.le_iff_le]
  have hp : (0 < (e i).val * (e j).val ∧ |(e j).val| ≤ |(e i).val|) ↔
      0 < j ∧ j ≤ i := by
    rw [hle]
    constructor
    · rintro ⟨hh, hji⟩
      refine ⟨(hneg j).mp ?_, hji⟩
      by_contra! hnj
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (hn i) hnj)) hh
    · rintro ⟨hj, hji⟩
      exact ⟨mul_pos_of_neg_of_neg ((hneg i).mpr (hj.trans_le hji)) ((hneg j).mpr hj), hji⟩
  exact if_congr hp rfl rfl

end KPZDirectedLandscape.KPZFixedPoint
