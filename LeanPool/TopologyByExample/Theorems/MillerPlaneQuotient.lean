/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerPlaneKernel

/-!
# The plane parametrization and tent coding have the same fibres

Vertical height distinguishes the lower arches, middle strip and upper
arches. Within each region, the exact arch calculations show that equality
in the plane is precisely equality in the tent inverse limit. Conversely,
interior codes are unique and the two endpoint pairings coincide with the
actual arch apices.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerPlane

open MillerCantor BucketHandle

/-- On the lower time interval the complete parametrization uses the lower arches. -/
theorem parameterMap_of_lower {p : (ℕ → Bool) × I} (hp : (p.2 : ℝ) ≤ 1 / 4) :
    parameterMap p = lower p := by
  change (if (p.2 : ℝ) ≤ 1 / 4 then _ else _) = _
  exact ite_eq_left hp

/-- On the upper time interval the complete parametrization uses the upper arches. -/
theorem parameterMap_of_upper {p : (ℕ → Bool) × I} (hp : 3 / 4 ≤ (p.2 : ℝ)) :
    parameterMap p = upper p := by
  change (if (p.2 : ℝ) ≤ 1 / 4 then _ else if (p.2 : ℝ) ≤ 3 / 4 then _ else _) = _
  rw [ite_eq_right (show ¬(p.2 : ℝ) ≤ 1 / 4 by linarith)]
  by_cases he : (p.2 : ℝ) ≤ 3 / 4
  · rw [ite_eq_left he]
    exact middle_eq_upper (le_antisymm he hp)
  · exact ite_eq_right he

/-- The lower open band corresponds exactly to times below the strip. -/
theorem parameterMap_snd_lt_iff (p : (ℕ → Bool) × I) :
    (parameterMap p).2 < -1 ↔ (p.2 : ℝ) < 1 / 4 := by
  by_cases hl : (p.2 : ℝ) ≤ 1 / 4
  · rw [parameterMap_of_lower hl]
    change -1 - (1 + |coordinate p.1 - center p.1|) * (1 - 4 * (p.2 : ℝ)) < -1 ↔ _
    have ha := abs_nonneg (coordinate p.1 - center p.1)
    constructor
    · intro h
      by_contra hn
      have he : (p.2 : ℝ) = 1 / 4 := le_antisymm hl (le_of_not_gt hn)
      rw [he] at h
      norm_num at h
    · intro h
      have hm := mul_pos (by linarith : 0 < 1 + |coordinate p.1 - center p.1|)
        (by linarith : 0 < 1 - 4 * (p.2 : ℝ))
      linarith
  · have hnl : ¬(p.2 : ℝ) < 1 / 4 := fun h ↦ hl h.le
    rw [iff_false_right hnl]
    by_cases hu : (p.2 : ℝ) ≤ 3 / 4
    · rw [parameterMap_of_middle ⟨(lt_of_not_ge hl).le, hu⟩]
      change ¬4 * (p.2 : ℝ) - 2 < -1
      linarith
    · rw [parameterMap_of_upper (lt_of_not_ge hu).le]
      change ¬1 + (1 + |coordinate p.1 - 1 / 2|) * (4 * (p.2 : ℝ) - 3) < -1
      have hm := mul_nonneg (show 0 ≤ 1 + |coordinate p.1 - 1 / 2| by positivity)
        (show 0 ≤ 4 * (p.2 : ℝ) - 3 by linarith)
      linarith

/-- The upper open band corresponds exactly to times above the strip. -/
theorem parameterMap_snd_gt_iff (p : (ℕ → Bool) × I) :
    1 < (parameterMap p).2 ↔ 3 / 4 < (p.2 : ℝ) := by
  by_cases hu : 3 / 4 ≤ (p.2 : ℝ)
  · rw [parameterMap_of_upper hu]
    change 1 < 1 + (1 + |coordinate p.1 - 1 / 2|) * (4 * (p.2 : ℝ) - 3) ↔ _
    have ha := abs_nonneg (coordinate p.1 - 1 / 2)
    constructor
    · intro h
      by_contra hn
      have he : (p.2 : ℝ) = 3 / 4 := le_antisymm (le_of_not_gt hn) hu
      rw [he] at h
      norm_num at h
    · intro h
      have hm := mul_pos (by linarith : 0 < 1 + |coordinate p.1 - 1 / 2|)
        (by linarith : 0 < 4 * (p.2 : ℝ) - 3)
      linarith
  · have hnu : ¬3 / 4 < (p.2 : ℝ) := fun h ↦ hu h.le
    rw [iff_false_right hnu]
    by_cases hl : (p.2 : ℝ) ≤ 1 / 4
    · rw [parameterMap_of_lower hl]
      change ¬1 < -1 - (1 + |coordinate p.1 - center p.1|) * (1 - 4 * (p.2 : ℝ))
      have hm := mul_nonneg (show 0 ≤ 1 + |coordinate p.1 - center p.1| by positivity)
        (show 0 ≤ 1 - 4 * (p.2 : ℝ) by linarith)
      linarith
    · rw [parameterMap_of_middle ⟨(lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩]
      change ¬1 < 4 * (p.2 : ℝ) - 2
      linarith

/-- Plane equality implies equality of the actual inverse-limit codes. -/
theorem binaryCoding_eq_of_parameterMap_eq {p q : (ℕ → Bool) × I}
    (he : parameterMap p = parameterMap q) : binaryCoding p = binaryCoding q := by
  rcases p with ⟨s, t⟩
  rcases q with ⟨r, u⟩
  by_cases hl : (t : ℝ) < 1 / 4
  · have hu : (u : ℝ) < 1 / 4 := (parameterMap_snd_lt_iff (r, u)).mp (by
      rw [← he]
      exact (parameterMap_snd_lt_iff (s, t)).mpr hl)
    apply binaryCoding_eq_of_lower_eq hl.le hu.le
    simpa only [parameterMap_of_lower (p := (s, t)) hl.le,
      parameterMap_of_lower (p := (r, u)) hu.le] using he
  · by_cases hh : 3 / 4 < (t : ℝ)
    · have hu : 3 / 4 < (u : ℝ) := (parameterMap_snd_gt_iff (r, u)).mp (by
        rw [← he]
        exact (parameterMap_snd_gt_iff (s, t)).mpr hh)
      apply binaryCoding_eq_of_upper_eq hh.le hu.le
      simpa only [parameterMap_of_upper (p := (s, t)) hh.le,
        parameterMap_of_upper (p := (r, u)) hu.le] using he
    · have ht : (t : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨le_of_not_gt hl, le_of_not_gt hh⟩
      have hu : (u : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
        apply middle_time_of_image_band (r, u)
        rw [← he, parameterMap_of_middle ht]
        change -1 ≤ 4 * (t : ℝ) - 2 ∧ 4 * (t : ℝ) - 2 ≤ 1
        constructor <;> linarith [ht.1, ht.2]
      rw [parameterMap_of_middle ht, parameterMap_of_middle hu] at he
      have hsr : s = r := injective_coordinate (congrArg Prod.fst he)
      have htu : t = u := Subtype.ext (by
        have hh := congrArg Prod.snd he
        change 4 * (t : ℝ) - 2 = 4 * (u : ℝ) - 2 at hh
        linarith)
      rw [hsr, htu]

/-- Equal tent codes have the same plane image, including both endpoint pairings. -/
theorem parameterMap_eq_of_binaryCoding_eq {p q : (ℕ → Bool) × I}
    (he : binaryCoding p = binaryCoding q) : parameterMap p = parameterMap q := by
  rcases p with ⟨s, t⟩
  rcases q with ⟨r, u⟩
  have htu : t = u := congrArg (fun x : Space ↦ x.val 0) he
  subst u
  by_cases ht0 : t = 0
  · subst t
    rw [parameterMap_of_lower (by norm_num), parameterMap_of_lower (by norm_num)]
    exact lower_eq_of_binaryCoding_zero_eq he
  · by_cases ht1 : t = 1
    · subst t
      rw [parameterMap_of_upper (by norm_num), parameterMap_of_upper (by norm_num)]
      exact upper_eq_of_binaryCoding_one_eq he
    · have ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
        constructor
        · exact lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        · exact lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))
      rw [binaryCoding_injective_interior ht he]

/-- The plane parametrization and the inverse-limit coding have exactly the same fibres. -/
theorem parameterMap_eq_iff {p q : (ℕ → Bool) × I} :
    parameterMap p = parameterMap q ↔ binaryCoding p = binaryCoding q :=
  ⟨binaryCoding_eq_of_parameterMap_eq, parameterMap_eq_of_binaryCoding_eq⟩

end TopologyByExample.MillerPlane
