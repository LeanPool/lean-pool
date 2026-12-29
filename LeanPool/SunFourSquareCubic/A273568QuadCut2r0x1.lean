/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x1a
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x1b
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x1c

/-! # Quad Cut2r0x1 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut2r0x1CutsR0X1` for the quad cut2r0x1 case. -/
noncomputable def quadCut2r0x1CutsR0X1 : List (List Nat) :=
  [cutsR0X1T0, cutsR0X1T1, cutsR0X1T2, cutsR0X1T3, cutsR0X1T4, cutsR0X1T5,
    cutsR0X1T6, cutsR0X1T7, cutsR0X1T8, cutsR0X1T9, cutsR0X1T10, cutsR0X1T11,
    cutsR0X1T12, cutsR0X1T13, cutsR0X1T14, cutsR0X1T15, cutsR0X1T16,
    cutsR0X1T17, cutsR0X1T18, cutsR0X1T19, cutsR0X1T20, cutsR0X1T21,
    cutsR0X1T22, cutsR0X1T23]

theorem cut_r0_x1 : validRepRound 18 24 moves L0 L1 1 quadCut2r0x1CutsR0X1 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x1_t0
  · exact ok_r0_x1_t1
  · exact ok_r0_x1_t2
  · exact ok_r0_x1_t3
  · exact ok_r0_x1_t4
  · exact ok_r0_x1_t5
  · exact ok_r0_x1_t6
  · exact ok_r0_x1_t7
  · exact ok_r0_x1_t8
  · exact ok_r0_x1_t9
  · exact ok_r0_x1_t10
  · exact ok_r0_x1_t11
  · exact ok_r0_x1_t12
  · exact ok_r0_x1_t13
  · exact ok_r0_x1_t14
  · exact ok_r0_x1_t15
  · exact ok_r0_x1_t16
  · exact ok_r0_x1_t17
  · exact ok_r0_x1_t18
  · exact ok_r0_x1_t19
  · exact ok_r0_x1_t20
  · exact ok_r0_x1_t21
  · exact ok_r0_x1_t22
  · exact ok_r0_x1_t23

end Sun273568.Quad.Prune2
