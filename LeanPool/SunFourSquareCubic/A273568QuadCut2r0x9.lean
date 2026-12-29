/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x9a
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x9b
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x9c

/-! # Quad Cut2r0x9 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut2r0x9CutsR0X9` for the quad cut2r0x9 case. -/
noncomputable def quadCut2r0x9CutsR0X9 : List (List Nat) :=
  [cutsR0X9T0, cutsR0X9T1, cutsR0X9T2, cutsR0X9T3, cutsR0X9T4, cutsR0X9T5,
    cutsR0X9T6, cutsR0X9T7, cutsR0X9T8, cutsR0X9T9, cutsR0X9T10, cutsR0X9T11,
    cutsR0X9T12, cutsR0X9T13, cutsR0X9T14, cutsR0X9T15, cutsR0X9T16,
    cutsR0X9T17, cutsR0X9T18, cutsR0X9T19, cutsR0X9T20, cutsR0X9T21,
    cutsR0X9T22, cutsR0X9T23]

theorem cut_r0_x9 : validRepRound 18 24 moves L0 L1 9 quadCut2r0x9CutsR0X9 = true := by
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

end Sun273568.Quad.Prune2
