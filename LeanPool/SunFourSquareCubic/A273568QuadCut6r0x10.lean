/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x10a
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x10b
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x10c

/-! # Quad Cut6r0x10 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut6r0x10_cuts_r0_x10` for the quad cut6r0x10 case. -/
noncomputable def quadCut6r0x10_cuts_r0_x10 : List (List Nat) :=
  [cuts_r0_x10_t0, cuts_r0_x10_t1, cuts_r0_x10_t2, cuts_r0_x10_t3, cuts_r0_x10_t4, cuts_r0_x10_t5,
    cuts_r0_x10_t6, cuts_r0_x10_t7, cuts_r0_x10_t8, cuts_r0_x10_t9, cuts_r0_x10_t10,
    cuts_r0_x10_t11, cuts_r0_x10_t12, cuts_r0_x10_t13, cuts_r0_x10_t14, cuts_r0_x10_t15,
    cuts_r0_x10_t16, cuts_r0_x10_t17, cuts_r0_x10_t18, cuts_r0_x10_t19, cuts_r0_x10_t20,
    cuts_r0_x10_t21, cuts_r0_x10_t22, cuts_r0_x10_t23]

theorem cut_r0_x10 : validRepRound 20 30 moves L0 L1 10 quadCut6r0x10_cuts_r0_x10 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x10_t0
  · exact ok_r0_x10_t1
  · exact ok_r0_x10_t2
  · exact ok_r0_x10_t3
  · exact ok_r0_x10_t4
  · exact ok_r0_x10_t5
  · exact ok_r0_x10_t6
  · exact ok_r0_x10_t7
  · exact ok_r0_x10_t8
  · exact ok_r0_x10_t9
  · exact ok_r0_x10_t10
  · exact ok_r0_x10_t11
  · exact ok_r0_x10_t12
  · exact ok_r0_x10_t13
  · exact ok_r0_x10_t14
  · exact ok_r0_x10_t15
  · exact ok_r0_x10_t16
  · exact ok_r0_x10_t17
  · exact ok_r0_x10_t18
  · exact ok_r0_x10_t19
  · exact ok_r0_x10_t20
  · exact ok_r0_x10_t21
  · exact ok_r0_x10_t22
  · exact ok_r0_x10_t23

end Sun273568.Quad.Prune6
