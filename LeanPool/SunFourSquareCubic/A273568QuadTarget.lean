/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCoverage
public import LeanPool.SunFourSquareCubic.A273568AllTriples

/-! # Quad Target -/

@[expose] public section

namespace Sun273568.Quad
open Mark Sun273568.Field



theorem inc17 : Increasing dirs17 := by unfold Increasing; decide +kernel
theorem inc19 : Increasing dirs19 := by unfold Increasing; decide +kernel
theorem inc23 : Increasing dirs23 := by unfold Increasing; decide +kernel
theorem inc29 : Increasing dirs29 := by unfold Increasing; decide +kernel

theorem shape1 : Shape set1 17 19 dirs17 dirs19 :=
  ⟨rfl, rfl, rfl, ⟨7776, rfl⟩, ⟨8, -7, by decide⟩, ⟨-7, 94, by decide⟩, by decide, inc17, inc19⟩

theorem shape2 : Shape set2 17 23 dirs17 dirs23 :=
  ⟨rfl, rfl, rfl, ⟨7776, rfl⟩, ⟨8, -7, by decide⟩, ⟨-11, 122, by decide⟩, by decide, inc17, inc23⟩

theorem shape3 : Shape set3 17 29 dirs17 dirs29 :=
  ⟨rfl, rfl, rfl, ⟨7776, rfl⟩, ⟨8, -7, by decide⟩, ⟨-5, 44, by decide⟩, by decide, inc17, inc29⟩

theorem shape5 : Shape set5 19 23 dirs19 dirs23 :=
  ⟨rfl, rfl, rfl, ⟨9600, rfl⟩, ⟨-5, 4, by decide⟩, ⟨-5, 62, by decide⟩, by decide, inc19, inc23⟩

theorem shape6 : Shape set6 19 29 dirs19 dirs29 :=
  ⟨rfl, rfl, rfl, ⟨9600, rfl⟩, ⟨-5, 4, by decide⟩, ⟨-6, 59, by decide⟩, by decide, inc19, inc29⟩

theorem shape8 : Shape set8 23 29 dirs23 dirs29 :=
  ⟨rfl, rfl, rfl, ⟨13824, rfl⟩, ⟨-3, 2, by decide⟩, ⟨-10, 119, by decide⟩, by decide, inc23, inc29⟩

theorem conditional
    (h1 : DataFor set1 17 19 dirs17 dirs19)
    (h2 : DataFor set2 17 23 dirs17 dirs23)
    (h3 : DataFor set3 17 29 dirs17 dirs29)
    (h5 : DataFor set5 19 23 dirs19 dirs23)
    (h6 : DataFor set6 19 29 dirs19 dirs29)
    (h8 : DataFor set8 23 29 dirs23 dirs29) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  apply AllTriples.conditional
  intro F h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact solve shape1 h1
  · exact solve shape2 h2
  · exact solve shape3 h3
  · exact solve shape5 h5
  · exact solve shape6 h6
  · exact solve shape8 h8

end Sun273568.Quad
