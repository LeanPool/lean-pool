/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.Cubic

/-!
# Eleven exclusions by cubic divisibility

The middle entry in each triple is a lower bound on the proposed dimension.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General

/-- Each listed triple (n, k, t) excludes all dimensions at least k. -/
theorem ruledOut (n k t : ℕ)
    (par : (n, k, t) ∈ ([(120, 12, 24), (160, 13, 16), (168, 13, 24), (192, 12, 24),
      (192, 14, 16), (216, 13, 24), (24, 12, 8), (32, 11, 8), (64, 14, 16), (72, 12, 24),
      (96, 13, 16)] : List (ℕ × ℕ × ℕ)))
    (C : Space n) (dim : k ≤ Module.finrank (ZMod 2) C)
    (hw : ∀ x : C, x ≠ 0 → wt x.val = (n - t) / 2 ∨ wt x.val = n / 2 ∨ wt x.val = (n + t) / 2) :
    False := by
  have dv : (2 : ℤ) * 2 ^ k ∣ 2 * 2 ^ Module.finrank (ZMod 2) C :=
    mul_dvd_mul_left _ (pow_dvd_pow _ dim)
  have ev (m : ℤ) (h : m % 2 = 0) : Even m := ⟨m / 2, by omega⟩
  have rules : Even (n : ℤ) ∧ 2 * ((t : ℤ) ^ 2 / 2) = (t : ℤ) ^ 2 ∧
      ((n : ℤ) - 2 * (((n - t) / 2 : ℕ) : ℤ)) = t ∧ ((n : ℤ) - 2 * ((n / 2 : ℕ) : ℤ)) = 0 ∧
      ((n : ℤ) - 2 * (((n + t) / 2 : ℕ) : ℤ)) = -t ∧
      ¬ (2 : ℤ) * 2 ^ k ∣ (n : ℤ) ^ 3 - t ^ 2 * (n : ℤ) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at par
    rcases par with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num <;> apply ev <;> decide
  obtain ⟨he, hb, lo, md, hi, no⟩ := rules
  apply no
  rw [← hb]
  apply dv.trans
  apply cubic_divisibility C _ he
  intro x hx
  rw [hb]
  rcases hw x hx with a | a | a
  · exact Or.inr (by rw [a, lo])
  · exact Or.inl (by rw [a, md])
  · exact Or.inr (by rw [a, hi, neg_sq])

end LeanPool.ShortBinaryCodes.General
