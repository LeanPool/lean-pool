/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily6
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r5
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Initial0
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Initial1
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Initial2
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Initial3
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Kept
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Final0
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Final1
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Final2
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Final3

/-! # Quad Done6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_ok : checkInitial 20 30 exception6 L0 = true := by
  unfold checkInitial
  rw [List.all_eq_true]
  intro ix hix
  rw [List.mem_range] at hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact init_x0
  · exact init_x1
  · exact init_x2
  · exact init_x3
  · exact init_x4
  · exact init_x5
  · exact init_x6
  · exact init_x7
  · exact init_x8
  · exact init_x9
  · exact init_x10
  · exact init_x11

theorem round0_ok : RoundOk 20 30 moves L0 L1 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r0_x0⟩
  · exact ⟨_, cut_r0_x1⟩
  · exact ⟨_, cut_r0_x2⟩
  · exact ⟨_, cut_r0_x3⟩
  · exact ⟨_, cut_r0_x4⟩
  · exact ⟨_, cut_r0_x5⟩
  · exact ⟨_, cut_r0_x6⟩
  · exact ⟨_, cut_r0_x7⟩
  · exact ⟨_, cut_r0_x8⟩
  · exact ⟨_, cut_r0_x9⟩
  · exact ⟨_, cut_r0_x10⟩
  · exact ⟨_, cut_r0_x11⟩

theorem round1_ok : RoundOk 20 30 moves L1 L2 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r1_x0⟩
  · exact ⟨_, cut_r1_x1⟩
  · exact ⟨_, cut_r1_x2⟩
  · exact ⟨_, cut_r1_x3⟩
  · exact ⟨_, cut_r1_x4⟩
  · exact ⟨_, cut_r1_x5⟩
  · exact ⟨_, cut_r1_x6⟩
  · exact ⟨_, cut_r1_x7⟩
  · exact ⟨_, cut_r1_x8⟩
  · exact ⟨_, cut_r1_x9⟩
  · exact ⟨_, cut_r1_x10⟩
  · exact ⟨_, cut_r1_x11⟩

theorem round2_ok : RoundOk 20 30 moves L2 L3 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r2_x0⟩
  · exact ⟨_, cut_r2_x1⟩
  · exact ⟨_, cut_r2_x2⟩
  · exact ⟨_, cut_r2_x3⟩
  · exact ⟨_, cut_r2_x4⟩
  · exact ⟨_, cut_r2_x5⟩
  · exact ⟨_, cut_r2_x6⟩
  · exact ⟨_, cut_r2_x7⟩
  · exact ⟨_, cut_r2_x8⟩
  · exact ⟨_, cut_r2_x9⟩
  · exact ⟨_, cut_r2_x10⟩
  · exact ⟨_, cut_r2_x11⟩

theorem round3_ok : RoundOk 20 30 moves L3 L4 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r3_x0⟩
  · exact ⟨_, cut_r3_x1⟩
  · exact ⟨_, cut_r3_x2⟩
  · exact ⟨_, cut_r3_x3⟩
  · exact ⟨_, cut_r3_x4⟩
  · exact ⟨_, cut_r3_x5⟩
  · exact ⟨_, cut_r3_x6⟩
  · exact ⟨_, cut_r3_x7⟩
  · exact ⟨_, cut_r3_x8⟩
  · exact ⟨_, cut_r3_x9⟩
  · exact ⟨_, cut_r3_x10⟩
  · exact ⟨_, cut_r3_x11⟩

theorem round4_ok : RoundOk 20 30 moves L4 L5 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r4_x0⟩
  · exact ⟨_, cut_r4_x1⟩
  · exact ⟨_, cut_r4_x2⟩
  · exact ⟨_, cut_r4_x3⟩
  · exact ⟨_, cut_r4_x4⟩
  · exact ⟨_, cut_r4_x5⟩
  · exact ⟨_, cut_r4_x6⟩
  · exact ⟨_, cut_r4_x7⟩
  · exact ⟨_, cut_r4_x8⟩
  · exact ⟨_, cut_r4_x9⟩
  · exact ⟨_, cut_r4_x10⟩
  · exact ⟨_, cut_r4_x11⟩

theorem round5_ok : RoundOk 20 30 moves L5 L6 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r5_x0⟩
  · exact ⟨_, cut_r5_x1⟩
  · exact ⟨_, cut_r5_x2⟩
  · exact ⟨_, cut_r5_x3⟩
  · exact ⟨_, cut_r5_x4⟩
  · exact ⟨_, cut_r5_x5⟩
  · exact ⟨_, cut_r5_x6⟩
  · exact ⟨_, cut_r5_x7⟩
  · exact ⟨_, cut_r5_x8⟩
  · exact ⟨_, cut_r5_x9⟩
  · exact ⟨_, cut_r5_x10⟩
  · exact ⟨_, cut_r5_x11⟩

theorem final_ok : checkFinal set6 29 dirs19 dirs29 L6 quadDone6KeptAll = true := by
  change (List.range 12).all (checkFinalRow set6 29 dirs19 dirs29 L6 quadDone6KeptAll) = true
  rw [List.all_eq_true]
  intro ix hix
  have hix12 : ix < 12 := List.mem_range.mp hix
  have cases : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨
      ix = 7 ∨ ix = 8 ∨ ix = 9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact final_x0
  · exact final_x1
  · exact final_x2
  · exact final_x3
  · exact final_x4
  · exact final_x5
  · exact final_x6
  · exact final_x7
  · exact final_x8
  · exact final_x9
  · exact final_x10
  · exact final_x11

theorem data_done : DataFor set6 19 29 dirs19 dirs29 := by
  have s0 : SafeQuad set6 19 29 dirs19 dirs29 L0 := initialSafe shape6 faces6 init_ok
  have s1 : SafeQuad set6 19 29 dirs19 dirs29 L1 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s0 round0_ok
  have s2 : SafeQuad set6 19 29 dirs19 dirs29 L2 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s1 round1_ok
  have s3 : SafeQuad set6 19 29 dirs19 dirs29 L3 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s2 round2_ok
  have s4 : SafeQuad set6 19 29 dirs19 dirs29 L4 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s3 round3_ok
  have s5 : SafeQuad set6 19 29 dirs19 dirs29 L5 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s4 round4_ok
  have s6 : SafeQuad set6 19 29 dirs19 dirs29 L6 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s5 round5_ok
  exact dataForOfFinal shape6 faces6 s6 final_ok

end Sun273568.Quad.Prune6
