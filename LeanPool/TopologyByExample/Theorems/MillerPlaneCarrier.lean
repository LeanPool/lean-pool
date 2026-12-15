/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCantorCenters
public import LeanPool.TopologyByExample.Theorems.MillerPlaneArches

/-!
# The compact plane carrier with a rectangular Cantor strip

Reflected Cantor coordinates form the vertical strip. Above it lie arches
with a common center; below it lie arches in disjoint shrinking horizontal
intervals, with a retained exceptional vertical segment. The actual continuous
parametrization has compact image and its intersection with the specified
rectangle is exactly the Cantor set times a nondegenerate interval.
Identification with the tent inverse limit is established separately.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerPlane

open MillerCantor

/-- The lower arches, including the exceptional vertical end segment. -/
def lower (p : (ℕ → Bool) × I) : ℝ × ℝ :=
  let z := arch (center p.1) (coordinate p.1) (1 - 4 * (p.2 : ℝ))
  (z.1, -1 - z.2)

/-- The middle vertical Cantor strip. -/
def middle (p : (ℕ → Bool) × I) : ℝ × ℝ := (coordinate p.1, 4 * (p.2 : ℝ) - 2)

/-- The upper arches pair reflected Cantor coordinates. -/
def upper (p : (ℕ → Bool) × I) : ℝ × ℝ :=
  let z := arch (1 / 2) (coordinate p.1) (4 * (p.2 : ℝ) - 3)
  (z.1, 1 + z.2)

/-- The lower-arch parametrization is continuous. -/
theorem continuous_lower : Continuous lower := by
  have hc := continuous_center.comp (continuous_fst : Continuous (Prod.fst : (ℕ → Bool) × I → _))
  have hx := coordinate.continuous.comp
    (continuous_fst : Continuous (Prod.fst : (ℕ → Bool) × I → _))
  unfold lower arch
  fun_prop

/-- The middle-strip parametrization is continuous. -/
theorem continuous_middle : Continuous middle := by
  unfold middle
  fun_prop

/-- The upper-arch parametrization is continuous. -/
theorem continuous_upper : Continuous upper := by
  unfold upper arch
  fun_prop

/-- The lower arches agree with the strip at its lower edge. -/
theorem lower_eq_middle {p : (ℕ → Bool) × I} (hp : (p.2 : ℝ) = 1 / 4) :
    lower p = middle p := by
  unfold lower middle
  rw [hp]
  norm_num [arch]

/-- The upper arches agree with the strip at its upper edge. -/
theorem middle_eq_upper {p : (ℕ → Bool) × I} (hp : (p.2 : ℝ) = 3 / 4) :
    middle p = upper p := by
  unfold middle upper
  rw [hp]
  norm_num [arch]

/-- The complete continuous plane parametrization. -/
def parameterMap : C((ℕ → Bool) × I, ℝ × ℝ) where
  toFun p := if (p.2 : ℝ) ≤ 1 / 4 then lower p
    else if (p.2 : ℝ) ≤ 3 / 4 then middle p else upper p
  continuous_toFun := by
    apply continuous_lower.if_le
      (continuous_middle.if_le continuous_upper
        (continuous_subtype_val.comp continuous_snd) continuous_const
        (fun _ hp ↦ middle_eq_upper hp))
      (continuous_subtype_val.comp continuous_snd) continuous_const
    intro p hp
    change (p.2 : ℝ) = 1 / 4 at hp
    change lower p = if (p.2 : ℝ) ≤ 3 / 4 then middle p else upper p
    rw [ite_eq_left (by linarith : (p.2 : ℝ) ≤ 3 / 4)]
    exact lower_eq_middle hp

/-- In the middle time interval the parametrization is the vertical strip. -/
theorem parameterMap_of_middle {p : (ℕ → Bool) × I}
    (hp : (p.2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4)) : parameterMap p = middle p := by
  change (if (p.2 : ℝ) ≤ 1 / 4 then lower p
    else if (p.2 : ℝ) ≤ 3 / 4 then middle p else upper p) = _
  by_cases he : (p.2 : ℝ) ≤ 1 / 4
  · rw [ite_eq_left he]
    exact lower_eq_middle (le_antisymm he hp.1)
  · rw [ite_eq_right he, ite_eq_left hp.2]

/-- The actual compact plane carrier. -/
def carrier : Set (ℝ × ℝ) := range parameterMap

/-- The carrier is compact as the image of a compact binary product. -/
theorem isCompact_carrier : IsCompact carrier := isCompact_range parameterMap.continuous

/-- A parameter whose image lies in the vertical band is in the middle time interval. -/
theorem middle_time_of_image_band (p : (ℕ → Bool) × I)
    (hp : (parameterMap p).2 ∈ Icc (-1 : ℝ) 1) :
    (p.2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  by_cases hl : (p.2 : ℝ) ≤ 1 / 4
  · have he : parameterMap p = lower p := by
      change (if (p.2 : ℝ) ≤ 1 / 4 then _ else _) = _
      exact ite_eq_left hl
    rw [he] at hp
    change -1 ≤ -1 - (1 + |coordinate p.1 - center p.1|) * (1 - 4 * (p.2 : ℝ)) ∧
      -1 - (1 + |coordinate p.1 - center p.1|) * (1 - 4 * (p.2 : ℝ)) ≤ 1 at hp
    have hab := abs_nonneg (coordinate p.1 - center p.1)
    have hprod := mul_nonneg hab (show 0 ≤ 1 - 4 * (p.2 : ℝ) by linarith)
    constructor <;> nlinarith [hp.1]
  · have hl' : 1 / 4 < (p.2 : ℝ) := lt_of_not_ge hl
    by_cases hu : (p.2 : ℝ) ≤ 3 / 4
    · exact ⟨hl'.le, hu⟩
    · have he : parameterMap p = upper p := by
        change (if (p.2 : ℝ) ≤ 1 / 4 then _ else if (p.2 : ℝ) ≤ 3 / 4 then _ else _) = _
        rw [ite_eq_right hl, ite_eq_right hu]
      rw [he] at hp
      change -1 ≤ 1 + (1 + |coordinate p.1 - 1 / 2|) * (4 * (p.2 : ℝ) - 3) ∧
        1 + (1 + |coordinate p.1 - 1 / 2|) * (4 * (p.2 : ℝ) - 3) ≤ 1 at hp
      have hab := abs_nonneg (coordinate p.1 - 1 / 2)
      have hprod := mul_nonneg hab (show 0 ≤ 4 * (p.2 : ℝ) - 3 by linarith)
      exact False.elim (by nlinarith [hp.2])

/-- The plane carrier meets the specified rectangle in exactly a literal Cantor strip. -/
theorem carrier_inter_rectangle :
    carrier ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = cantorSet ×ˢ Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro z ⟨⟨p, rfl⟩, hp⟩
    have ht := middle_time_of_image_band p hp.2
    rw [parameterMap_of_middle ht]
    exact ⟨(coordinateHomeomorph p.1).property, by
      simpa [parameterMap_of_middle ht, middle] using hp.2⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨s, hs⟩ := range_coordinate.symm ▸ hx
    let t : I := ⟨(y + 2) / 4, by constructor <;> linarith [hy.1, hy.2]⟩
    have ht : (t : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      dsimp [t]
      constructor <;> linarith [hy.1, hy.2]
    refine ⟨⟨(s, t), ?_⟩, cantorSet_subset_unitInterval hx, hy⟩
    rw [parameterMap_of_middle ht]
    apply Prod.ext hs
    change 4 * ((y + 2) / 4) - 2 = y
    ring

end TopologyByExample.MillerPlane
