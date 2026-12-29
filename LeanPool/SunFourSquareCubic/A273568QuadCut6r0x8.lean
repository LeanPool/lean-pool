/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x8a
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x8b
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x8c

/-! # Quad Cut6r0x8 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut6r0x8CutsR0X8` for the quad cut6r0x8 case. -/
noncomputable def quadCut6r0x8CutsR0X8 : List (List Nat) :=
  [cutsR0X8T0, cutsR0X8T1, cutsR0X8T2, cutsR0X8T3, cutsR0X8T4, cutsR0X8T5,
    cutsR0X8T6, cutsR0X8T7, cutsR0X8T8, cutsR0X8T9, cutsR0X8T10, cutsR0X8T11,
    cutsR0X8T12, cutsR0X8T13, cutsR0X8T14, cutsR0X8T15, cutsR0X8T16,
    cutsR0X8T17, cutsR0X8T18, cutsR0X8T19, cutsR0X8T20, cutsR0X8T21,
    cutsR0X8T22, cutsR0X8T23]

theorem cut_r0_x8 : validRepRound 20 30 moves L0 L1 8 quadCut6r0x8CutsR0X8 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x8_t0
  · exact ok_r0_x8_t1
  · exact ok_r0_x8_t2
  · exact ok_r0_x8_t3
  · exact ok_r0_x8_t4
  · exact ok_r0_x8_t5
  · exact ok_r0_x8_t6
  · exact ok_r0_x8_t7
  · exact ok_r0_x8_t8
  · exact ok_r0_x8_t9
  · exact ok_r0_x8_t10
  · exact ok_r0_x8_t11
  · exact ok_r0_x8_t12
  · exact ok_r0_x8_t13
  · exact ok_r0_x8_t14
  · exact ok_r0_x8_t15
  · exact ok_r0_x8_t16
  · exact ok_r0_x8_t17
  · exact ok_r0_x8_t18
  · exact ok_r0_x8_t19
  · exact ok_r0_x8_t20
  · exact ok_r0_x8_t21
  · exact ok_r0_x8_t22
  · exact ok_r0_x8_t23

end Sun273568.Quad.Prune6
