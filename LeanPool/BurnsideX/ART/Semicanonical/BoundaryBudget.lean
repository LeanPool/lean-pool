/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.FiniteBudget
public import Mathlib.Tactic.NormNum

/-! # The 280 bound for uncredited boundary contributions -/

@[expose] public section

namespace ART

/-- After traces of measure at least 78 have been credited, the two
uncredited outside pieces are shorter than 78 each. A 46-free middle gives
the total bound 202, improved to 140 if one outside trace is shorter than 16. -/
theorem boundary_surcharge_bounds (x y z cx cz : ℚ)
    (hcx : cx < 78) (hcz : cz < 78) (hcxTrace : cx ≤ x) (hczTrace : cz ≤ z)
    (hy : y < 46) :
    cx + y + cz < 202 ∧ (x < 16 ∨ z < 16 → cx + y + cz < 140) := by
  constructor
  · calc
      cx + y + cz < (78 : ℚ) + 46 + 78 := add_lt_add (add_lt_add hcx hy) hcz
      _ = 202 := by norm_num
  · intro hshort
    rcases hshort with hx | hz
    · calc
        cx + y + cz < (16 : ℚ) + 46 + 78 :=
          add_lt_add (add_lt_add (hcxTrace.trans_lt hx) hy) hcz
        _ = 140 := by norm_num
    · calc
        cx + y + cz < (78 : ℚ) + 46 + 16 :=
          add_lt_add (add_lt_add hcx hy) (hczTrace.trans_lt hz)
        _ = 140 := by norm_num

/-- Boundary uniqueness gives the paper's total surcharge bound. If one
occurrence has sixteen periods on both sides, it is the only affected
occurrence and costs less than 202. Otherwise each costs less than 140 and
there are at most two. -/
theorem sum_boundary_surcharges_lt_280 {α : Type*} (s : Finset α)
    (left right charge : α → ℚ)
    (hcard : s.card ≤ 2)
    (hcover : ∀ p ∈ s, 16 ≤ left p ∨ 16 ≤ right p)
    (hleft : ∀ p ∈ s, ∀ q ∈ s, 16 ≤ left p → 16 ≤ left q → p = q)
    (hright : ∀ p ∈ s, ∀ q ∈ s, 16 ≤ right p → 16 ≤ right q → p = q)
    (h202 : ∀ p ∈ s, charge p < 202)
    (h140 : ∀ p ∈ s, left p < 16 ∨ right p < 16 → charge p < 140) :
    (∑ p ∈ s, charge p) < 280 := by
  classical
  by_cases hboth : ∃ p ∈ s, 16 ≤ left p ∧ 16 ≤ right p
  · obtain ⟨p, hp, hpl, hpr⟩ := hboth
    have hs : s = {p} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hp, ?_⟩
      intro q hq
      rcases hcover q hq with hql | hqr
      · exact hleft q hq p hp hql hpl
      · exact hright q hq p hp hqr hpr
    rw [hs, Finset.sum_singleton]
    exact (h202 p hp).trans (by norm_num)
  · by_cases hs : s.Nonempty
    · have hbound : (∑ p ∈ s, charge p) < ∑ _p ∈ s, (140 : ℚ) := by
        apply Finset.sum_lt_sum_of_nonempty hs
        intro p hp
        apply h140 p hp
        by_cases hl : 16 ≤ left p
        · right
          apply lt_of_not_ge
          intro hr
          exact hboth ⟨p, hp, hl, hr⟩
        · exact Or.inl (lt_of_not_ge hl)
      calc
        (∑ p ∈ s, charge p) < ∑ _p ∈ s, (140 : ℚ) := hbound
        _ = (s.card : ℚ) * 140 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * 140 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
        _ = 280 := by norm_num
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      rw [hempty, Finset.sum_empty]
      norm_num

end ART
