/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x2a
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x2b
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x2c

/-! # Quad Cut1r0x2 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut1r0x2CutsR0X2` for the quad cut1r0x2 case. -/
noncomputable def quadCut1r0x2CutsR0X2 : List (List Nat) :=
  [cutsR0X2T0, cutsR0X2T1, cutsR0X2T2, cutsR0X2T3, cutsR0X2T4, cutsR0X2T5,
    cutsR0X2T6, cutsR0X2T7, cutsR0X2T8, cutsR0X2T9, cutsR0X2T10, cutsR0X2T11,
    cutsR0X2T12, cutsR0X2T13, cutsR0X2T14, cutsR0X2T15, cutsR0X2T16,
    cutsR0X2T17, cutsR0X2T18, cutsR0X2T19, cutsR0X2T20, cutsR0X2T21,
    cutsR0X2T22, cutsR0X2T23]

theorem cut_r0_x2 : validRepRound 18 20 moves L0 L1 2 quadCut1r0x2CutsR0X2 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x2_t0
  · exact ok_r0_x2_t1
  · exact ok_r0_x2_t2
  · exact ok_r0_x2_t3
  · exact ok_r0_x2_t4
  · exact ok_r0_x2_t5
  · exact ok_r0_x2_t6
  · exact ok_r0_x2_t7
  · exact ok_r0_x2_t8
  · exact ok_r0_x2_t9
  · exact ok_r0_x2_t10
  · exact ok_r0_x2_t11
  · exact ok_r0_x2_t12
  · exact ok_r0_x2_t13
  · exact ok_r0_x2_t14
  · exact ok_r0_x2_t15
  · exact ok_r0_x2_t16
  · exact ok_r0_x2_t17
  · exact ok_r0_x2_t18
  · exact ok_r0_x2_t19
  · exact ok_r0_x2_t20
  · exact ok_r0_x2_t21
  · exact ok_r0_x2_t22
  · exact ok_r0_x2_t23

end Sun273568.Quad.Prune1
