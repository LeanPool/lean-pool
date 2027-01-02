/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x0a
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x0b
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x0c

/-! # Quad Cut8r0x0 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite


/-- Ordered certificate data `quadCut8r0x0CutsR0X0` for the quad cut8r0x0 case. -/
noncomputable def quadCut8r0x0CutsR0X0 : List (List Nat) :=
  [cutsR0X0T0, cutsR0X0T1, cutsR0X0T2, cutsR0X0T3, cutsR0X0T4, cutsR0X0T5,
    cutsR0X0T6, cutsR0X0T7, cutsR0X0T8, cutsR0X0T9, cutsR0X0T10, cutsR0X0T11,
    cutsR0X0T12, cutsR0X0T13, cutsR0X0T14, cutsR0X0T15, cutsR0X0T16,
    cutsR0X0T17, cutsR0X0T18, cutsR0X0T19, cutsR0X0T20, cutsR0X0T21,
    cutsR0X0T22, cutsR0X0T23]

theorem cut_r0_x0 : validRepRound 24 30 moves L0 L1 0 quadCut8r0x0CutsR0X0 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_r0_x0_t0
  · exact ok_r0_x0_t1
  · exact ok_r0_x0_t2
  · exact ok_r0_x0_t3
  · exact ok_r0_x0_t4
  · exact ok_r0_x0_t5
  · exact ok_r0_x0_t6
  · exact ok_r0_x0_t7
  · exact ok_r0_x0_t8
  · exact ok_r0_x0_t9
  · exact ok_r0_x0_t10
  · exact ok_r0_x0_t11
  · exact ok_r0_x0_t12
  · exact ok_r0_x0_t13
  · exact ok_r0_x0_t14
  · exact ok_r0_x0_t15
  · exact ok_r0_x0_t16
  · exact ok_r0_x0_t17
  · exact ok_r0_x0_t18
  · exact ok_r0_x0_t19
  · exact ok_r0_x0_t20
  · exact ok_r0_x0_t21
  · exact ok_r0_x0_t22
  · exact ok_r0_x0_t23

end Sun273568.Quad.Prune8
