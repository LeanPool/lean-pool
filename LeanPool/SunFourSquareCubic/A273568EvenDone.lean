/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GroupA
public import LeanPool.SunFourSquareCubic.A273568GroupB
public import LeanPool.SunFourSquareCubic.A273568GroupC
public import LeanPool.SunFourSquareCubic.A273568Tables

/-! # Even Done -/

@[expose] public section

namespace Sun273568.Panels

theorem all_rotations : Grid.RotationTables := by
  intro p s hc
  by_cases h7 : p = 7
  · subst p; exact done7 s
  by_cases h47 : p = 47
  · subst p; exact done47 s
  by_cases h53 : p = 53
  · subst p; exact done53 s
  by_cases h61 : p = 61
  · subst p; exact done61 s
  by_cases h73 : p = 73
  · subst p; exact done73 s
  by_cases h79 : p = 79
  · subst p; exact done79 s
  by_cases h83 : p = 83
  · subst p; exact done83 s
  by_cases h137 : p = 137
  · subst p; exact done137 s
  by_cases h149 : p = 149
  · subst p; exact done149 s
  by_cases h181 : p = 181
  · subst p; exact done181 s
  by_cases h241 : p = 241
  · subst p; exact done241 s
  unfold Strips.cost at hc
  split at hc <;> contradiction

theorem even_case : EvenOne := Grid.even all_rotations

theorem all_even_unscaled (n : ℕ) (hd : ¬64 ∣ n) (ho : n % 2 = 0) :
    Rotation273568.Good n := by
  by_cases h : n ≤ 36000000 ∨ Extra n
  · exact direct_good (D.direct_coverage n hd h)
  by_cases he : n ∈ records.map wn
  · exact provided_witness n he
  by_cases h3 : n % 3 = 1
  · exact even_case n (by omega) (by omega) hd (fun e => h (.inr e)) he
  exact even_two_classes n hd ho h3

/-- The class 64^k times any even input free of a factor 64. -/
theorem scaled (n k : ℕ) (hd : ¬64 ∣ n) (ho : n % 2 = 0) :
    Rotation273568.Good (64 ^ k * n) := by
  induction k with
  | zero => rw [pow_zero,one_mul]; exact all_even_unscaled n hd ho
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact Rotation273568.scale _ ih

/-- A global version. For positive n, the hypothesis says that the exponent
    of 2 in n is not a multiple of six. -/
theorem outside_odd_orbits (n : ℕ)
    (h : ¬ ∃ k u : ℕ, n = 64 ^ k * u ∧ u % 2 = 1) : Rotation273568.Good n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,0,by decide⟩
    by_cases hd : 64 ∣ n
    · have e : n = 64 * (n / 64) := by omega
      have h' : ¬ ∃ k u : ℕ, n / 64 = 64 ^ k * u ∧ u % 2 = 1 := by
        rintro ⟨k,u,eq,hu⟩
        apply h
        exact ⟨k + 1,u,by rw [pow_succ',mul_assoc,← eq];exact e,hu⟩
      have r := Rotation273568.scale _ (ih (n / 64) (by omega) h')
      rwa [← e] at r
    · apply all_even_unscaled n hd
      by_contra ho
      exact h ⟨0,n,by simp,by omega⟩

theorem conditional (odd : OddGrid.OddTables) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  OddGrid.conditional all_rotations odd

end Sun273568.Panels
