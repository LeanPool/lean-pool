/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x9a
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x9b
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x9c

/-! # Quad Cut8r0x9 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut8r0x9_cuts_r0_x9` for the quad cut8r0x9 case. -/
noncomputable def quadCut8r0x9_cuts_r0_x9 : List (List Nat) :=
  [cuts_r0_x9_t0, cuts_r0_x9_t1, cuts_r0_x9_t2, cuts_r0_x9_t3, cuts_r0_x9_t4, cuts_r0_x9_t5,
    cuts_r0_x9_t6, cuts_r0_x9_t7, cuts_r0_x9_t8, cuts_r0_x9_t9, cuts_r0_x9_t10, cuts_r0_x9_t11,
    cuts_r0_x9_t12, cuts_r0_x9_t13, cuts_r0_x9_t14, cuts_r0_x9_t15, cuts_r0_x9_t16,
    cuts_r0_x9_t17, cuts_r0_x9_t18, cuts_r0_x9_t19, cuts_r0_x9_t20, cuts_r0_x9_t21,
    cuts_r0_x9_t22, cuts_r0_x9_t23]

theorem cut_r0_x9 : validRepRound 24 30 moves L0 L1 9 quadCut8r0x9_cuts_r0_x9 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x9_t0
  · exact ok_r0_x9_t1
  · exact ok_r0_x9_t2
  · exact ok_r0_x9_t3
  · exact ok_r0_x9_t4
  · exact ok_r0_x9_t5
  · exact ok_r0_x9_t6
  · exact ok_r0_x9_t7
  · exact ok_r0_x9_t8
  · exact ok_r0_x9_t9
  · exact ok_r0_x9_t10
  · exact ok_r0_x9_t11
  · exact ok_r0_x9_t12
  · exact ok_r0_x9_t13
  · exact ok_r0_x9_t14
  · exact ok_r0_x9_t15
  · exact ok_r0_x9_t16
  · exact ok_r0_x9_t17
  · exact ok_r0_x9_t18
  · exact ok_r0_x9_t19
  · exact ok_r0_x9_t20
  · exact ok_r0_x9_t21
  · exact ok_r0_x9_t22
  · exact ok_r0_x9_t23

end Sun273568.Quad.Prune8
