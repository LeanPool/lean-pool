/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Odd17
public import LeanPool.SunFourSquareCubic.A273568Prune19
public import LeanPool.SunFourSquareCubic.A273568Prune23
public import LeanPool.SunFourSquareCubic.A273568Prune29

/-! # All Triples -/

@[expose] public section

namespace Sun273568.AllTriples
open Mark Prune17 Sun273568.Field


/-- The quads condition used in the all triples argument. -/
def Quads : Prop := ∀ F ∈ [set1, set2, set3, set5, set6, set8], Solved F

theorem reduce (h : Quads) : Remaining := by
  intro F hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h _ (List.mem_cons_self)
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  · exact Prune19.family_done
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self))))
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  · exact Prune23.family_done
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  · exact Prune29.family_done

theorem supported {n m N : ℕ} (eq : N + 4 * m ^ 6 = 22 * n)
    (ha : Root n m 3 true) (hb : Root n m 5 true)
    (hc : Root n m 17 true ∨ Root n m 19 true ∨ Root n m 23 true ∨ Root n m 29 true) :
    ∃ F ∈ allFamilies, Solved F ∧ Ready N F := by
  rcases hc with hc|hc|hc|hc
  · refine ⟨set0, (List.mem_cons_self), first_family, ?_⟩
    refine ⟨⟨(by decide : Nat.Prime 3), Field.ok3, .inr rfl, of_root ha eq⟩, ?_⟩
    intro a h
    simp only [set0, book0, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨(by decide : Nat.Prime 5), Field.ok5, .inr rfl, of_root hb eq⟩
    · exact ⟨(by decide : Nat.Prime 17), Field.ok17, .inr rfl, of_root hc eq⟩
  · refine ⟨set4, (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self))))), Prune19.family_done, ?_⟩
    refine ⟨⟨(by decide : Nat.Prime 3), Field.ok3, .inr rfl, of_root ha eq⟩, ?_⟩
    intro a h
    simp only [set4, book4, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨(by decide : Nat.Prime 5), Field.ok5, .inr rfl, of_root hb eq⟩
    · exact ⟨(by decide : Nat.Prime 19), Field.ok19, .inr rfl, of_root hc eq⟩
  · refine ⟨set7, (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
    _ (List.mem_cons_self)))))))), Prune23.family_done, ?_⟩
    refine ⟨⟨(by decide : Nat.Prime 3), Field.ok3, .inr rfl, of_root ha eq⟩, ?_⟩
    intro a h
    simp only [set7, book7, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨(by decide : Nat.Prime 5), Field.ok5, .inr rfl, of_root hb eq⟩
    · exact ⟨(by decide : Nat.Prime 23), Field.ok23, .inr rfl, of_root hc eq⟩
  · refine ⟨set9, (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem
    _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))),
    Prune29.family_done, ?_⟩
    refine ⟨⟨(by decide : Nat.Prime 3), Field.ok3, .inr rfl, of_root ha eq⟩, ?_⟩
    intro a h
    simp only [set9, book9, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl
    · exact ⟨(by decide : Nat.Prime 5), Field.ok5, .inr rfl, of_root hb eq⟩
    · exact ⟨(by decide : Nat.Prime 29), Field.ok29, .inr rfl, of_root hc eq⟩

theorem odd (n m : ℕ) (ho : n % 2 = 1) (hl : 131205 + 4 * m ^ 6 < 22 * n)
    (hb : 260 * m ^ 6 ≤ 22 * n) (hu : m % 11 ≠ 0)
    (h3 : Root n m 3 true) (h5 : Root n m 5 true)
    (hp : Root n m 17 true ∨ Root n m 19 true ∨ Root n m 23 true ∨ Root n m 29 true) :
    Rotation273568.Good n := by
  let N := 22 * n - 4 * m ^ 6
  have eq : N + 4 * m ^ 6 = 22 * n := by unfold N;omega
  have he : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by exact_mod_cast eq
  have hL : 256 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by
    exact_mod_cast (show 256 * m ^ 6 ≤ N by omega)
  obtain ⟨F, hf, h, hr⟩ := supported eq h3 h5 hp
  refine apply_family hf h hr hu (by omega) ?_ ?_ (by omega)
  · convert hL using 1; ring
  · linear_combination he

theorem conditional (h : Quads) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Prune17.conditional (reduce h)

end Sun273568.AllTriples
