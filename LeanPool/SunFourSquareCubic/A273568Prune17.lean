/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneProof
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x0
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x1
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x2
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x3
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x4
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x5
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x6
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x7
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x8
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x9
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x10
public import LeanPool.SunFourSquareCubic.A273568Tripleq17x11
public import LeanPool.SunFourSquareCubic.A273568Pruner0x0
public import LeanPool.SunFourSquareCubic.A273568Pruner0x1
public import LeanPool.SunFourSquareCubic.A273568Pruner0x2
public import LeanPool.SunFourSquareCubic.A273568Pruner0x3
public import LeanPool.SunFourSquareCubic.A273568Pruner0x4
public import LeanPool.SunFourSquareCubic.A273568Pruner0x5
public import LeanPool.SunFourSquareCubic.A273568Pruner0x6
public import LeanPool.SunFourSquareCubic.A273568Pruner0x7
public import LeanPool.SunFourSquareCubic.A273568Pruner0x8
public import LeanPool.SunFourSquareCubic.A273568Pruner0x9
public import LeanPool.SunFourSquareCubic.A273568Pruner0x10
public import LeanPool.SunFourSquareCubic.A273568Pruner0x11
public import LeanPool.SunFourSquareCubic.A273568Pruner1x0
public import LeanPool.SunFourSquareCubic.A273568Pruner1x1
public import LeanPool.SunFourSquareCubic.A273568Pruner1x2
public import LeanPool.SunFourSquareCubic.A273568Pruner1x3
public import LeanPool.SunFourSquareCubic.A273568Pruner1x4
public import LeanPool.SunFourSquareCubic.A273568Pruner1x5
public import LeanPool.SunFourSquareCubic.A273568Pruner1x6
public import LeanPool.SunFourSquareCubic.A273568Pruner1x7
public import LeanPool.SunFourSquareCubic.A273568Pruner1x8
public import LeanPool.SunFourSquareCubic.A273568Pruner1x9
public import LeanPool.SunFourSquareCubic.A273568Pruner1x10
public import LeanPool.SunFourSquareCubic.A273568Pruner1x11

/-! # Prune17 -/

@[expose] public section

namespace Sun273568.Prune17
open Mark Triples



theorem geometry : FaceData layer0 := by
  intro x hx
  simp only [book0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨_, _, okq17x0f0, by decide +kernel⟩,
      ⟨_, _, okq17x0f1, by decide +kernel⟩,
      ⟨_, _, okq17x0f2, by decide +kernel⟩,
      ⟨_, _, okq17x0f3, by decide +kernel⟩,
      ⟨_, _, okq17x0f4, by decide +kernel⟩,
      ⟨_, _, okq17x0f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x1f0, by decide +kernel⟩,
      ⟨_, _, okq17x1f1, by decide +kernel⟩,
      ⟨_, _, okq17x1f2, by decide +kernel⟩,
      ⟨_, _, okq17x1f3, by decide +kernel⟩,
      ⟨_, _, okq17x1f4, by decide +kernel⟩,
      ⟨_, _, okq17x1f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x2f0, by decide +kernel⟩,
      ⟨_, _, okq17x2f1, by decide +kernel⟩,
      ⟨_, _, okq17x2f2, by decide +kernel⟩,
      ⟨_, _, okq17x2f3, by decide +kernel⟩,
      ⟨_, _, okq17x2f4, by decide +kernel⟩,
      ⟨_, _, okq17x2f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x3f0, by decide +kernel⟩,
      ⟨_, _, okq17x3f1, by decide +kernel⟩,
      ⟨_, _, okq17x3f2, by decide +kernel⟩,
      ⟨_, _, okq17x3f3, by decide +kernel⟩,
      ⟨_, _, okq17x3f4, by decide +kernel⟩,
      ⟨_, _, okq17x3f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x4f0, by decide +kernel⟩,
      ⟨_, _, okq17x4f1, by decide +kernel⟩,
      ⟨_, _, okq17x4f2, by decide +kernel⟩,
      ⟨_, _, okq17x4f3, by decide +kernel⟩,
      ⟨_, _, okq17x4f4, by decide +kernel⟩,
      ⟨_, _, okq17x4f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x5f0, by decide +kernel⟩,
      ⟨_, _, okq17x5f1, by decide +kernel⟩,
      ⟨_, _, okq17x5f2, by decide +kernel⟩,
      ⟨_, _, okq17x5f3, by decide +kernel⟩,
      ⟨_, _, okq17x5f4, by decide +kernel⟩,
      ⟨_, _, okq17x5f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x6f0, by decide +kernel⟩,
      ⟨_, _, okq17x6f1, by decide +kernel⟩,
      ⟨_, _, okq17x6f2, by decide +kernel⟩,
      ⟨_, _, okq17x6f3, by decide +kernel⟩,
      ⟨_, _, okq17x6f4, by decide +kernel⟩,
      ⟨_, _, okq17x6f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x7f0, by decide +kernel⟩,
      ⟨_, _, okq17x7f1, by decide +kernel⟩,
      ⟨_, _, okq17x7f2, by decide +kernel⟩,
      ⟨_, _, okq17x7f3, by decide +kernel⟩,
      ⟨_, _, okq17x7f4, by decide +kernel⟩,
      ⟨_, _, okq17x7f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x8f0, by decide +kernel⟩,
      ⟨_, _, okq17x8f1, by decide +kernel⟩,
      ⟨_, _, okq17x8f2, by decide +kernel⟩,
      ⟨_, _, okq17x8f3, by decide +kernel⟩,
      ⟨_, _, okq17x8f4, by decide +kernel⟩,
      ⟨_, _, okq17x8f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x9f0, by decide +kernel⟩,
      ⟨_, _, okq17x9f1, by decide +kernel⟩,
      ⟨_, _, okq17x9f2, by decide +kernel⟩,
      ⟨_, _, okq17x9f3, by decide +kernel⟩,
      ⟨_, _, okq17x9f4, by decide +kernel⟩,
      ⟨_, _, okq17x9f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x10f0, by decide +kernel⟩,
      ⟨_, _, okq17x10f1, by decide +kernel⟩,
      ⟨_, _, okq17x10f2, by decide +kernel⟩,
      ⟨_, _, okq17x10f3, by decide +kernel⟩,
      ⟨_, _, okq17x10f4, by decide +kernel⟩,
      ⟨_, _, okq17x10f5, by decide +kernel⟩⟩
  · exact ⟨⟨_, _, okq17x11f0, by decide +kernel⟩,
      ⟨_, _, okq17x11f1, by decide +kernel⟩,
      ⟨_, _, okq17x11f2, by decide +kernel⟩,
      ⟨_, _, okq17x11f3, by decide +kernel⟩,
      ⟨_, _, okq17x11f4, by decide +kernel⟩,
      ⟨_, _, okq17x11f5, by decide +kernel⟩⟩

theorem sweep0 : Round layer0 layer1 := by
  intro x hx
  simp only [book0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, okr0x0⟩
  · exact ⟨_, okr0x1⟩
  · exact ⟨_, okr0x2⟩
  · exact ⟨_, okr0x3⟩
  · exact ⟨_, okr0x4⟩
  · exact ⟨_, okr0x5⟩
  · exact ⟨_, okr0x6⟩
  · exact ⟨_, okr0x7⟩
  · exact ⟨_, okr0x8⟩
  · exact ⟨_, okr0x9⟩
  · exact ⟨_, okr0x10⟩
  · exact ⟨_, okr0x11⟩

theorem sweep1 : Round layer1 layer2 := by
  intro x hx
  simp only [book0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, okr1x0⟩
  · exact ⟨_, okr1x1⟩
  · exact ⟨_, okr1x2⟩
  · exact ⟨_, okr1x3⟩
  · exact ⟨_, okr1x4⟩
  · exact ⟨_, okr1x5⟩
  · exact ⟨_, okr1x6⟩
  · exact ⟨_, okr1x7⟩
  · exact ⟨_, okr1x8⟩
  · exact ⟨_, okr1x9⟩
  · exact ⟨_, okr1x10⟩
  · exact ⟨_, okr1x11⟩

theorem stored : Final layer2 := by
  intro x hx
  simp only [book0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, saved0⟩
  · exact ⟨_, saved1⟩
  · exact ⟨_, saved2⟩
  · exact ⟨_, saved3⟩
  · exact ⟨_, saved4⟩
  · exact ⟨_, saved5⟩
  · exact ⟨_, saved6⟩
  · exact ⟨_, saved7⟩
  · exact ⟨_, saved8⟩
  · exact ⟨_, saved9⟩
  · exact ⟨_, saved10⟩
  · exact ⟨_, saved11⟩

theorem first_family : Solved set0 :=
  finish (advance (advance (initial geometry) sweep0) sweep1) stored

/-- The remaining condition used in the prune17 argument. -/
def Remaining : Prop :=
  ∀ F ∈ [set1, set2, set3, set4, set5, set6, set7, set8, set9], Solved F

theorem combine (h : Remaining) : Lines.LineTables := by
  intro F hf
  rcases List.mem_cons.mp hf with rfl|hf
  · exact first_family
  · exact h F hf

end Sun273568.Prune17
