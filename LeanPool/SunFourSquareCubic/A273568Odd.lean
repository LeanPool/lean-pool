/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Range

/-! # Odd -/

@[expose] public section

namespace Sun273568.D

/- Relative offsets keep the masks short. The windows overlap at 74 million. -/
/-- The odd window data for the odd construction. -/
def oddWindow (l u : ℕ) := tile 2 2 25 &&& span l u


theorem low_checked :
    tree base1 11 4096 &&& oddWindow 2445569 40445569 = oddWindow 2445569 40445569 := by
  decide +kernel


theorem high_checked :
    tree base1 11 6000 &&& oddWindow 2000001 28000001 = oddWindow 2000001 28000001 := by
  decide +kernel

lemma from_window (n i l u : ℕ) (ho : n % 2 = 1)
    (hl : 2 * i ^ 2 + l ≤ n) (hu : n < 2 * i ^ 2 + u) (hmax : u ≤ 67108864)
    (ok : tree base1 11 i &&& oddWindow l u = oddWindow l u) : Direct n := by
  let j := n - 2 * i ^ 2
  have el : l ≤ j := by dsimp [j]; omega
  have eu : j < u := by dsimp [j]; omega
  have hj : j % 2 = 1 := by dsimp [j]; omega
  have need : (oddWindow l u).testBit j = true := by
    rw [oddWindow,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · apply tile_complete _ _ _ _ (by norm_num; omega)
      rw [hj]
      decide
    · rw [span,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,low_bit]
      exact ⟨el,by omega⟩
  have hit := apply_mask _ _ _ ok need
  obtain ⟨b,d,hb,he⟩ := tree_sound base1 11 i j hit
  exact direct_one n b d hb (by dsimp [j] at he; omega)

theorem odd_to_100M (n : ℕ) (ho : n % 2 = 1) (hn : n ≤ 100000000) : Direct n := by
  by_cases sm : n ≤ 36000000
  · exact small_unscaled n sm (by omega)
  by_cases midway : n ≤ 74000000
  · exact from_window n 4096 2445569 40445569 ho (by norm_num; omega)
      (by norm_num; omega) (by decide) low_checked
  · exact from_window n 6000 2000001 28000001 ho (by norm_num; omega)
      (by norm_num; omega) (by decide) high_checked

end Sun273568.D
