/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Example
public import LeanPool.FourTranslations.Lower
public import LeanPool.FourTranslations.Similarity

/-! # Classification by the number of distinct translations -/

@[expose] public section

namespace FourTranslations

variable {m n k : ℕ} {A : ℝ}

/-- The construction scales to every positive area. -/
theorem square_hexagon (ha : 0 < A) : Admits 4 6 A 4 :=
  Cert.Example.realization.rescale Cert.Example.area_pos ha

/-- At a budget of at most four vectors, the pair and the budget are both forced.
For each area, the placements on the two sides are chosen independently. -/
theorem classification (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n)
    (ha : 0 < A) (hk : k ≤ 4) :
    Admits m n A k ↔ ((m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4)) ∧ k = 4 := by
  refine ⟨fun h => obstruction hm hn ne h hk, ?_⟩
  rintro ⟨(⟨rfl, rfl⟩|⟨rfl, rfl⟩), rfl⟩
  · exact square_hexagon ha
  exact (square_hexagon ha).symm

theorem four_translations (hm : 3 ≤ m) (hn : 3 ≤ n) (ne : m ≠ n) (ha : 0 < A) :
    Admits m n A 4 ↔ (m = 4 ∧ n = 6) ∨ (m = 6 ∧ n = 4) := by
  rw [classification hm hn ne ha le_rfl, and_iff_left rfl]

theorem least_four (ha : 0 < A) : IsLeast {k : ℕ | Admits 4 6 A k} 4 :=
  ⟨square_hexagon ha, fun _ h => at_least_four (by decide : 3 ≤ 4) (by decide : 3 ≤ 6)
    (by decide) h⟩

end FourTranslations
