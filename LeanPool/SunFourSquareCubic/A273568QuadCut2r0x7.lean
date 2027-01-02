/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x7a
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x7b
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x7c

/-! # Quad Cut2r0x7 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut2r0x7CutsR0X7` for the quad cut2r0x7 case. -/
noncomputable def quadCut2r0x7CutsR0X7 : List (List Nat) :=
  [cutsR0X7T0, cutsR0X7T1, cutsR0X7T2, cutsR0X7T3, cutsR0X7T4, cutsR0X7T5,
    cutsR0X7T6, cutsR0X7T7, cutsR0X7T8, cutsR0X7T9, cutsR0X7T10, cutsR0X7T11,
    cutsR0X7T12, cutsR0X7T13, cutsR0X7T14, cutsR0X7T15, cutsR0X7T16,
    cutsR0X7T17, cutsR0X7T18, cutsR0X7T19, cutsR0X7T20, cutsR0X7T21,
    cutsR0X7T22, cutsR0X7T23]

theorem cut_r0_x7 : validRepRound 18 24 moves L0 L1 7 quadCut2r0x7CutsR0X7 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x7_t0
  · exact ok_r0_x7_t1
  · exact ok_r0_x7_t2
  · exact ok_r0_x7_t3
  · exact ok_r0_x7_t4
  · exact ok_r0_x7_t5
  · exact ok_r0_x7_t6
  · exact ok_r0_x7_t7
  · exact ok_r0_x7_t8
  · exact ok_r0_x7_t9
  · exact ok_r0_x7_t10
  · exact ok_r0_x7_t11
  · exact ok_r0_x7_t12
  · exact ok_r0_x7_t13
  · exact ok_r0_x7_t14
  · exact ok_r0_x7_t15
  · exact ok_r0_x7_t16
  · exact ok_r0_x7_t17
  · exact ok_r0_x7_t18
  · exact ok_r0_x7_t19
  · exact ok_r0_x7_t20
  · exact ok_r0_x7_t21
  · exact ok_r0_x7_t22
  · exact ok_r0_x7_t23

end Sun273568.Quad.Prune2
