/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568RangeScaled

/-! # Coverage of the finite range -/

@[expose] public section

namespace Sun273568.D

theorem direct_coverage : DirectCoverage := by
  intro n hd hn
  by_cases h16 : 16 ∣ n
  · obtain ⟨a,rfl⟩ := h16
    obtain ⟨h,hmax⟩ := need_two a (hn.imp_left (by omega)) (by omega)
    by_cases h0 : a < 9306112
    · exact range_two a 0 9306112 0 2048 7 8388608 h check0 (by decide) (by omega) h0
    by_cases h1 : a < 34471936
    · exact range_two a 9306112 34471936 2048 4096 7 33554432 h check1 (by decide) (by omega) h1
    by_cases h2 : a < 76414976
    · exact range_two a 34471936 76414976 4096 6144 7 75497472 h check2 (by decide) (by omega) h2
    have hend : end2 = tree base2 8 8192 <<< 134217728 := rfl
    have hc : ((shift2 6144 ||| (tree base2 8 8192 <<< 134217728) ||| extra2) &&&
        (need2 &&& span 76414976 142000001)) = (need2 &&& span 76414976 142000001) := by
      rw [← hend]
      exact check3
    exact range_two a 76414976 142000001 6144 8192 8 134217728 h hc (by norm_num) (by omega) hmax
  · rcases hn with hn|⟨a,ha,_⟩
    · exact small_unscaled n hn h16
    · exact (h16 ⟨a,ha⟩).elim

end Sun273568.D
