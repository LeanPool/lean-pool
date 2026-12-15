/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerPlaneCarrier
public import LeanPool.TopologyByExample.Theorems.MillerReflections

/-!
# Exact identifications in the plane arches

The upper arches identify the first branch bit at height one. The lower
arches identify the corresponding pair after the first true bit at height
zero. Distinct lower levels have disjoint horizontal intervals, and the
exceptional vertical segment has horizontal coordinate zero. Thus each
arch identification is exactly an identification of the tent coding.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.MillerPlane

open MillerCantor BucketHandle

/-- Equality of upper arches gives equality of the coded inverse-limit points. -/
theorem binaryCoding_eq_of_upper_eq {s r : ℕ → Bool} {t u : I}
    (ht : 3 / 4 ≤ (t : ℝ)) (hu : 3 / 4 ≤ (u : ℝ))
    (he : upper (s, t) = upper (r, u)) : binaryCoding (s, t) = binaryCoding (r, u) := by
  have ha : arch (1 / 2) (coordinate s) (4 * (t : ℝ) - 3) =
      arch (1 / 2) (coordinate r) (4 * (u : ℝ) - 3) := by
    apply Prod.ext
    · simpa only [upper] using congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    change 1 + _ = 1 + _ at hh
    exact add_left_cancel hh
  obtain ⟨htu, hsr | ⟨ht1, hsr⟩⟩ := (arch_eq_iff
    (by constructor <;> linarith [t.property.2])
    (by constructor <;> linarith [u.property.2])).mp ha
  · have htu' : t = u := Subtype.ext (by linarith)
    rw [injective_coordinate hsr, htu']
  · have ht' : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith)
    have hu' : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith)
    rw [ht', hu', binaryCoding_one_eq_iff_reflected]
    exact Or.inr (by linarith)

/-- Equality of the upper-endpoint codes gives equality of the upper apices. -/
theorem upper_eq_of_binaryCoding_one_eq {s r : ℕ → Bool}
    (he : binaryCoding (s, 1) = binaryCoding (r, 1)) : upper (s, 1) = upper (r, 1) := by
  have ha : arch (1 / 2) (coordinate s) 1 = arch (1 / 2) (coordinate r) 1 := by
    apply (arch_eq_iff (by norm_num) (by norm_num)).mpr
    refine ⟨rfl, ?_⟩
    rcases (binaryCoding_one_eq_iff_reflected s r).mp he with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by linarith⟩
  convert congrArg (fun z : ℝ × ℝ ↦ (z.1, 1 + z.2)) ha using 1 <;> norm_num [upper]


/-- Every lower-arch point stays in its first-true horizontal interval. -/
theorem lower_fst_mem_interval {s : ℕ → Bool} {n : ℕ} {t : I}
    (hs : FirstTrue s n) (ht : (t : ℝ) ≤ 1 / 4) :
    (lower (s, t)).1 ∈ Icc ((2 / 3) * (1 / 3 : ℝ) ^ n) ((1 / 3 : ℝ) ^ n) := by
  exact arch_fst_mem_interval (center_firstTrue_bounds hs) (coordinate_firstTrue_bounds hs)
    (by constructor <;> linarith [t.property.1])

/-- The exceptional sequence parametrizes a vertical segment on the axis. -/
theorem lower_zero (t : I) : lower ((fun _ ↦ false), t) = (0, 4 * (t : ℝ) - 2) := by
  simp only [lower, coordinate_zero, center_zero, arch_center]
  apply Prod.ext
  · rfl
  · dsimp
    ring

/-- A nonexceptional lower arch has positive horizontal coordinate. -/
theorem lower_fst_pos {s : ℕ → Bool} {t : I} (hs : s ≠ fun _ ↦ false)
    (ht : (t : ℝ) ≤ 1 / 4) : 0 < (lower (s, t)).1 := by
  obtain ⟨n, hn⟩ := exists_firstTrue hs
  exact lt_of_lt_of_le (by positivity) (lower_fst_mem_interval hn ht).1

/-- Equal nonexceptional lower arches belong to the same first-true level. -/
theorem firstTrue_eq_of_lower_eq {s r : ℕ → Bool} {n m : ℕ} {t u : I}
    (hs : FirstTrue s n) (hr : FirstTrue r m)
    (ht : (t : ℝ) ≤ 1 / 4) (hu : (u : ℝ) ≤ 1 / 4)
    (he : lower (s, t) = lower (r, u)) : n = m := by
  have hsn := lower_fst_mem_interval hs ht
  have hrm := lower_fst_mem_interval hr hu
  rw [← he] at hrm
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((disjoint_firstTrue_intervals h).le_bot ⟨hsn, hrm⟩)
  · exact h
  · exact False.elim ((disjoint_firstTrue_intervals h).le_bot ⟨hrm, hsn⟩)

/-- Equality of lower arches gives equality of the coded inverse-limit points. -/
theorem binaryCoding_eq_of_lower_eq {s r : ℕ → Bool} {t u : I}
    (ht : (t : ℝ) ≤ 1 / 4) (hu : (u : ℝ) ≤ 1 / 4)
    (he : lower (s, t) = lower (r, u)) : binaryCoding (s, t) = binaryCoding (r, u) := by
  by_cases hs0 : s = fun _ ↦ false
  · by_cases hr0 : r = fun _ ↦ false
    · subst s
      subst r
      rw [lower_zero, lower_zero] at he
      have htu : t = u := Subtype.ext (by
        have hh := congrArg Prod.snd he
        dsimp at hh
        linarith)
      rw [htu]
    · have hx := lower_fst_pos hr0 hu
      rw [← he, hs0, lower_zero] at hx
      exact False.elim (lt_irrefl _ hx)
  · by_cases hr0 : r = fun _ ↦ false
    · have hx := lower_fst_pos hs0 ht
      rw [he, hr0, lower_zero] at hx
      exact False.elim (lt_irrefl _ hx)
    obtain ⟨n, hsn⟩ := exists_firstTrue hs0
    obtain ⟨m, hrm⟩ := exists_firstTrue hr0
    have hnm := firstTrue_eq_of_lower_eq hsn hrm ht hu he
    subst m
    have hc : center r = center s := (center_of_firstTrue hrm).trans
      (center_of_firstTrue hsn).symm
    have ha : arch (center s) (coordinate s) (1 - 4 * (t : ℝ)) =
        arch (center s) (coordinate r) (1 - 4 * (u : ℝ)) := by
      rw [← hc]
      apply Prod.ext
      · simpa only [lower, hc] using congrArg Prod.fst he
      · have hh := congrArg Prod.snd he
        change -1 - _ = -1 - _ at hh
        have hh' := sub_right_inj.mp hh
        simpa only [hc] using hh'
    obtain ⟨htu, hsr | ⟨ht0, hsr⟩⟩ := (arch_eq_iff
      (by constructor <;> linarith [t.property.1])
      (by constructor <;> linarith [u.property.1])).mp ha
    · have htu' : t = u := Subtype.ext (by linarith)
      rw [injective_coordinate hsr, htu']
    · have ht' : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
      have hu' : u = 0 := Subtype.ext (by change (u : ℝ) = 0; linarith)
      rw [ht', hu']
      exact (binaryCoding_zero_eq_iff_reflected hsn hrm).mpr (Or.inr hsr)

/-- Equality of the lower-endpoint codes gives equality of the lower apices. -/
theorem lower_eq_of_binaryCoding_zero_eq {s r : ℕ → Bool}
    (he : binaryCoding (s, 0) = binaryCoding (r, 0)) : lower (s, 0) = lower (r, 0) := by
  by_cases hs0 : s = fun _ ↦ false
  · by_cases hr0 : r = fun _ ↦ false
    · rw [hs0, hr0]
    · obtain ⟨n, hn⟩ := exists_firstTrue hr0
      exact False.elim (binaryCoding_zero_ne_exceptional hn (by simpa only [hs0] using he.symm))
  · by_cases hr0 : r = fun _ ↦ false
    · obtain ⟨n, hn⟩ := exists_firstTrue hs0
      exact False.elim (binaryCoding_zero_ne_exceptional hn (by rwa [hr0] at he))
    obtain ⟨n, hsn⟩ := exists_firstTrue hs0
    obtain ⟨m, hrm⟩ := exists_firstTrue hr0
    have hnm := firstTrue_eq_of_binaryCoding_zero_eq hsn hrm he
    subst m
    have hc : center r = center s := (center_of_firstTrue hrm).trans
      (center_of_firstTrue hsn).symm
    have ha : arch (center s) (coordinate s) 1 = arch (center s) (coordinate r) 1 := by
      apply (arch_eq_iff (by norm_num) (by norm_num)).mpr
      refine ⟨rfl, ?_⟩
      rcases (binaryCoding_zero_eq_iff_reflected hsn hrm).mp he with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
    simpa [lower, hc] using congrArg (fun z : ℝ × ℝ ↦ (z.1, -1 - z.2)) ha

end TopologyByExample.MillerPlane
