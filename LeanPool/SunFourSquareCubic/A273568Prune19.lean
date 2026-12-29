/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Proof
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x0
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x1
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x2
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x3
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x4
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x5
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x6
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x7
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x8
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x9
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x10
public import LeanPool.SunFourSquareCubic.A273568Tripleq19x11
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x0
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x1
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x2
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x3
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x4
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x5
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x6
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x7
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x8
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x9
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x10
public import LeanPool.SunFourSquareCubic.A273568Prune19r0x11
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x0
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x1
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x2
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x3
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x4
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x5
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x6
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x7
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x8
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x9
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x10
public import LeanPool.SunFourSquareCubic.A273568Prune19r1x11
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x0
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x1
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x2
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x3
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x4
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x5
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x6
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x7
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x8
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x9
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x10
public import LeanPool.SunFourSquareCubic.A273568Prune19r2x11

/-! # Prune19 -/

@[expose] public section

namespace Sun273568.Prune19
open Mark Triples



theorem geometry : FaceData layer0 := by
  intro x hx
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨_,_,okq19x0f0,by decide +kernel⟩,
      ⟨_,_,okq19x0f1,by decide +kernel⟩,
      ⟨_,_,okq19x0f2,by decide +kernel⟩,
      ⟨_,_,okq19x0f3,by decide +kernel⟩,
      ⟨_,_,okq19x0f4,by decide +kernel⟩,
      ⟨_,_,okq19x0f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x1f0,by decide +kernel⟩,
      ⟨_,_,okq19x1f1,by decide +kernel⟩,
      ⟨_,_,okq19x1f2,by decide +kernel⟩,
      ⟨_,_,okq19x1f3,by decide +kernel⟩,
      ⟨_,_,okq19x1f4,by decide +kernel⟩,
      ⟨_,_,okq19x1f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x2f0,by decide +kernel⟩,
      ⟨_,_,okq19x2f1,by decide +kernel⟩,
      ⟨_,_,okq19x2f2,by decide +kernel⟩,
      ⟨_,_,okq19x2f3,by decide +kernel⟩,
      ⟨_,_,okq19x2f4,by decide +kernel⟩,
      ⟨_,_,okq19x2f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x3f0,by decide +kernel⟩,
      ⟨_,_,okq19x3f1,by decide +kernel⟩,
      ⟨_,_,okq19x3f2,by decide +kernel⟩,
      ⟨_,_,okq19x3f3,by decide +kernel⟩,
      ⟨_,_,okq19x3f4,by decide +kernel⟩,
      ⟨_,_,okq19x3f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x4f0,by decide +kernel⟩,
      ⟨_,_,okq19x4f1,by decide +kernel⟩,
      ⟨_,_,okq19x4f2,by decide +kernel⟩,
      ⟨_,_,okq19x4f3,by decide +kernel⟩,
      ⟨_,_,okq19x4f4,by decide +kernel⟩,
      ⟨_,_,okq19x4f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x5f0,by decide +kernel⟩,
      ⟨_,_,okq19x5f1,by decide +kernel⟩,
      ⟨_,_,okq19x5f2,by decide +kernel⟩,
      ⟨_,_,okq19x5f3,by decide +kernel⟩,
      ⟨_,_,okq19x5f4,by decide +kernel⟩,
      ⟨_,_,okq19x5f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x6f0,by decide +kernel⟩,
      ⟨_,_,okq19x6f1,by decide +kernel⟩,
      ⟨_,_,okq19x6f2,by decide +kernel⟩,
      ⟨_,_,okq19x6f3,by decide +kernel⟩,
      ⟨_,_,okq19x6f4,by decide +kernel⟩,
      ⟨_,_,okq19x6f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x7f0,by decide +kernel⟩,
      ⟨_,_,okq19x7f1,by decide +kernel⟩,
      ⟨_,_,okq19x7f2,by decide +kernel⟩,
      ⟨_,_,okq19x7f3,by decide +kernel⟩,
      ⟨_,_,okq19x7f4,by decide +kernel⟩,
      ⟨_,_,okq19x7f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x8f0,by decide +kernel⟩,
      ⟨_,_,okq19x8f1,by decide +kernel⟩,
      ⟨_,_,okq19x8f2,by decide +kernel⟩,
      ⟨_,_,okq19x8f3,by decide +kernel⟩,
      ⟨_,_,okq19x8f4,by decide +kernel⟩,
      ⟨_,_,okq19x8f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x9f0,by decide +kernel⟩,
      ⟨_,_,okq19x9f1,by decide +kernel⟩,
      ⟨_,_,okq19x9f2,by decide +kernel⟩,
      ⟨_,_,okq19x9f3,by decide +kernel⟩,
      ⟨_,_,okq19x9f4,by decide +kernel⟩,
      ⟨_,_,okq19x9f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x10f0,by decide +kernel⟩,
      ⟨_,_,okq19x10f1,by decide +kernel⟩,
      ⟨_,_,okq19x10f2,by decide +kernel⟩,
      ⟨_,_,okq19x10f3,by decide +kernel⟩,
      ⟨_,_,okq19x10f4,by decide +kernel⟩,
      ⟨_,_,okq19x10f5,by decide +kernel⟩⟩
  · exact ⟨⟨_,_,okq19x11f0,by decide +kernel⟩,
      ⟨_,_,okq19x11f1,by decide +kernel⟩,
      ⟨_,_,okq19x11f2,by decide +kernel⟩,
      ⟨_,_,okq19x11f3,by decide +kernel⟩,
      ⟨_,_,okq19x11f4,by decide +kernel⟩,
      ⟨_,_,okq19x11f5,by decide +kernel⟩⟩

theorem sweep0 : Round layer0 layer1 := by
  intro x hx
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,okr0x0⟩
  · exact ⟨_,okr0x1⟩
  · exact ⟨_,okr0x2⟩
  · exact ⟨_,okr0x3⟩
  · exact ⟨_,okr0x4⟩
  · exact ⟨_,okr0x5⟩
  · exact ⟨_,okr0x6⟩
  · exact ⟨_,okr0x7⟩
  · exact ⟨_,okr0x8⟩
  · exact ⟨_,okr0x9⟩
  · exact ⟨_,okr0x10⟩
  · exact ⟨_,okr0x11⟩

theorem sweep1 : Round layer1 layer2 := by
  intro x hx
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,okr1x0⟩
  · exact ⟨_,okr1x1⟩
  · exact ⟨_,okr1x2⟩
  · exact ⟨_,okr1x3⟩
  · exact ⟨_,okr1x4⟩
  · exact ⟨_,okr1x5⟩
  · exact ⟨_,okr1x6⟩
  · exact ⟨_,okr1x7⟩
  · exact ⟨_,okr1x8⟩
  · exact ⟨_,okr1x9⟩
  · exact ⟨_,okr1x10⟩
  · exact ⟨_,okr1x11⟩

theorem sweep2 : Round layer2 layer3 := by
  intro x hx
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,okr2x0⟩
  · exact ⟨_,okr2x1⟩
  · exact ⟨_,okr2x2⟩
  · exact ⟨_,okr2x3⟩
  · exact ⟨_,okr2x4⟩
  · exact ⟨_,okr2x5⟩
  · exact ⟨_,okr2x6⟩
  · exact ⟨_,okr2x7⟩
  · exact ⟨_,okr2x8⟩
  · exact ⟨_,okr2x9⟩
  · exact ⟨_,okr2x10⟩
  · exact ⟨_,okr2x11⟩

theorem stored : Final layer3 := by
  intro x hx
  simp only [book0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,saved0⟩
  · exact ⟨_,saved1⟩
  · exact ⟨_,saved2⟩
  · exact ⟨_,saved3⟩
  · exact ⟨_,saved4⟩
  · exact ⟨_,saved5⟩
  · exact ⟨_,saved6⟩
  · exact ⟨_,saved7⟩
  · exact ⟨_,saved8⟩
  · exact ⟨_,saved9⟩
  · exact ⟨_,saved10⟩
  · exact ⟨_,saved11⟩

theorem family_done : Solved set4 :=
  finish (advance (advance (advance (initial geometry) sweep0) sweep1) sweep2) stored

end Sun273568.Prune19
