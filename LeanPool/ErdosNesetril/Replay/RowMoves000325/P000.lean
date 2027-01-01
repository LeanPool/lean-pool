/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check pattern relabelings used in the degree rows for blocks 0 through 325. -/

@[expose] public section

/- ENReplay.RowMoves000325.P000 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 0 in the degree row witness data. -/
noncomputable def m0 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 1 in the degree row witness data. -/
noncomputable def m1 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2 in the degree row witness data. -/
noncomputable def m2 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3 in the degree row witness data. -/
noncomputable def m3 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 4 in the degree row witness data. -/
noncomputable def m4 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 5 in the degree row witness data. -/
noncomputable def m5 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6 in the degree row witness data. -/
noncomputable def m6 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7 in the degree row witness data. -/
noncomputable def m7 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 8 in the degree row witness data. -/
noncomputable def m8 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 9 in the degree row witness data. -/
noncomputable def m9 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10 in the degree row witness data. -/
noncomputable def m10 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 11 in the degree row witness data. -/
noncomputable def m11 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 12 in the degree row witness data. -/
noncomputable def m12 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 13 in the degree row witness data. -/
noncomputable def m13 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 14 in the degree row witness data. -/
noncomputable def m14 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 15 in the degree row witness data. -/
noncomputable def m15 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 16 in the degree row witness data. -/
noncomputable def m16 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 17 in the degree row witness data. -/
noncomputable def m17 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 18 in the degree row witness data. -/
noncomputable def m18 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 19 in the degree row witness data. -/
noncomputable def m19 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 20 in the degree row witness data. -/
noncomputable def m20 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 21 in the degree row witness data. -/
noncomputable def m21 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 22 in the degree row witness data. -/
noncomputable def m22 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 23 in the degree row witness data. -/
noncomputable def m23 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 24 in the degree row witness data. -/
noncomputable def m24 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 25 in the degree row witness data. -/
noncomputable def m25 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 26 in the degree row witness data. -/
noncomputable def m26 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 27 in the degree row witness data. -/
noncomputable def m27 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 28 in the degree row witness data. -/
noncomputable def m28 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 29 in the degree row witness data. -/
noncomputable def m29 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 30 in the degree row witness data. -/
noncomputable def m30 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 31 in the degree row witness data. -/
noncomputable def m31 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 32 in the degree row witness data. -/
noncomputable def m32 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 33 in the degree row witness data. -/
noncomputable def m33 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 34 in the degree row witness data. -/
noncomputable def m34 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 35 in the degree row witness data. -/
noncomputable def m35 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 36 in the degree row witness data. -/
noncomputable def m36 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 37 in the degree row witness data. -/
noncomputable def m37 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 38 in the degree row witness data. -/
noncomputable def m38 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 39 in the degree row witness data. -/
noncomputable def m39 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 40 in the degree row witness data. -/
noncomputable def m40 : CheckedMaskMove where
  level := 3
  source := 43
  destination := 29
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 41 in the degree row witness data. -/
noncomputable def m41 : CheckedMaskMove where
  level := 3
  source := 43
  destination := 29
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 42 in the degree row witness data. -/
noncomputable def m42 : CheckedMaskMove where
  level := 3
  source := 47
  destination := 31
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 43 in the degree row witness data. -/
noncomputable def m43 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 44 in the degree row witness data. -/
noncomputable def m44 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 45 in the degree row witness data. -/
noncomputable def m45 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 46 in the degree row witness data. -/
noncomputable def m46 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 47 in the degree row witness data. -/
noncomputable def m47 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 48 in the degree row witness data. -/
noncomputable def m48 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 49 in the degree row witness data. -/
noncomputable def m49 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 50 in the degree row witness data. -/
noncomputable def m50 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 51 in the degree row witness data. -/
noncomputable def m51 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 52 in the degree row witness data. -/
noncomputable def m52 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 53 in the degree row witness data. -/
noncomputable def m53 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 54 in the degree row witness data. -/
noncomputable def m54 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 55 in the degree row witness data. -/
noncomputable def m55 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 56 in the degree row witness data. -/
noncomputable def m56 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 57 in the degree row witness data. -/
noncomputable def m57 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 58 in the degree row witness data. -/
noncomputable def m58 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 59 in the degree row witness data. -/
noncomputable def m59 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 60 in the degree row witness data. -/
noncomputable def m60 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 61 in the degree row witness data. -/
noncomputable def m61 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 62 in the degree row witness data. -/
noncomputable def m62 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 63 in the degree row witness data. -/
noncomputable def m63 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 64 in the degree row witness data. -/
noncomputable def m64 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 65 in the degree row witness data. -/
noncomputable def m65 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 66 in the degree row witness data. -/
noncomputable def m66 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 67 in the degree row witness data. -/
noncomputable def m67 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 68 in the degree row witness data. -/
noncomputable def m68 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 69 in the degree row witness data. -/
noncomputable def m69 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 70 in the degree row witness data. -/
noncomputable def m70 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 71 in the degree row witness data. -/
noncomputable def m71 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 72 in the degree row witness data. -/
noncomputable def m72 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 73 in the degree row witness data. -/
noncomputable def m73 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 74 in the degree row witness data. -/
noncomputable def m74 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 75 in the degree row witness data. -/
noncomputable def m75 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 76 in the degree row witness data. -/
noncomputable def m76 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 77 in the degree row witness data. -/
noncomputable def m77 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 78 in the degree row witness data. -/
noncomputable def m78 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 79 in the degree row witness data. -/
noncomputable def m79 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 80 in the degree row witness data. -/
noncomputable def m80 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 81 in the degree row witness data. -/
noncomputable def m81 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 82 in the degree row witness data. -/
noncomputable def m82 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 83 in the degree row witness data. -/
noncomputable def m83 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 84 in the degree row witness data. -/
noncomputable def m84 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 85 in the degree row witness data. -/
noncomputable def m85 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 86 in the degree row witness data. -/
noncomputable def m86 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 87 in the degree row witness data. -/
noncomputable def m87 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 88 in the degree row witness data. -/
noncomputable def m88 : CheckedMaskMove where
  level := 4
  source := 151
  destination := 61
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 89 in the degree row witness data. -/
noncomputable def m89 : CheckedMaskMove where
  level := 4
  source := 151
  destination := 61
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 90 in the degree row witness data. -/
noncomputable def m90 : CheckedMaskMove where
  level := 4
  source := 151
  destination := 61
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 91 in the degree row witness data. -/
noncomputable def m91 : CheckedMaskMove where
  level := 4
  source := 151
  destination := 61
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 92 in the degree row witness data. -/
noncomputable def m92 : CheckedMaskMove where
  level := 4
  source := 151
  destination := 61
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 93 in the degree row witness data. -/
noncomputable def m93 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 94 in the degree row witness data. -/
noncomputable def m94 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 95 in the degree row witness data. -/
noncomputable def m95 : CheckedMaskMove where
  level := 4
  source := 4127
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 96 in the degree row witness data. -/
noncomputable def m96 : CheckedMaskMove where
  level := 4
  source := 4127
  destination := 63
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 97 in the degree row witness data. -/
noncomputable def m97 : CheckedMaskMove where
  level := 4
  source := 4127
  destination := 63
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 98 in the degree row witness data. -/
noncomputable def m98 : CheckedMaskMove where
  level := 4
  source := 4127
  destination := 63
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 99 in the degree row witness data. -/
noncomputable def m99 : CheckedMaskMove where
  level := 4
  source := 4247
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 100 in the degree row witness data. -/
noncomputable def m100 : CheckedMaskMove where
  level := 4
  source := 4247
  destination := 126
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 101 in the degree row witness data. -/
noncomputable def m101 : CheckedMaskMove where
  level := 4
  source := 4247
  destination := 126
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 102 in the degree row witness data. -/
noncomputable def m102 : CheckedMaskMove where
  level := 4
  source := 4247
  destination := 126
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 103 in the degree row witness data. -/
noncomputable def m103 : CheckedMaskMove where
  level := 4
  source := 4255
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 104 in the degree row witness data. -/
noncomputable def m104 : CheckedMaskMove where
  level := 4
  source := 4255
  destination := 127
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 105 in the degree row witness data. -/
noncomputable def m105 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 106 in the degree row witness data. -/
noncomputable def m106 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 107 in the degree row witness data. -/
noncomputable def m107 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 108 in the degree row witness data. -/
noncomputable def m108 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 109 in the degree row witness data. -/
noncomputable def m109 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 110 in the degree row witness data. -/
noncomputable def m110 : CheckedMaskMove where
  level := 4
  source := 8343
  destination := 663
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 111 in the degree row witness data. -/
noncomputable def m111 : CheckedMaskMove where
  level := 4
  source := 8343
  destination := 663
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 112 in the degree row witness data. -/
noncomputable def m112 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 113 in the degree row witness data. -/
noncomputable def m113 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 114 in the degree row witness data. -/
noncomputable def m114 : CheckedMaskMove where
  level := 4
  source := 12319
  destination := 127
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 115 in the degree row witness data. -/
noncomputable def m115 : CheckedMaskMove where
  level := 4
  source := 12319
  destination := 127
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 116 in the degree row witness data. -/
noncomputable def m116 : CheckedMaskMove where
  level := 4
  source := 12439
  destination := 701
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 117 in the degree row witness data. -/
noncomputable def m117 : CheckedMaskMove where
  level := 4
  source := 12447
  destination := 703
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 118 in the degree row witness data. -/
noncomputable def m118 : CheckedMaskMove where
  level := 4
  source := 12447
  destination := 703
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 119 in the degree row witness data. -/
noncomputable def m119 : CheckedMaskMove where
  level := 3
  source := 47
  destination := 31
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 120 in the degree row witness data. -/
noncomputable def m120 : CheckedMaskMove where
  level := 3
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 121 in the degree row witness data. -/
noncomputable def m121 : CheckedMaskMove where
  level := 3
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 122 in the degree row witness data. -/
noncomputable def m122 : CheckedMaskMove where
  level := 3
  source := 99
  destination := 29
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 123 in the degree row witness data. -/
noncomputable def m123 : CheckedMaskMove where
  level := 3
  source := 99
  destination := 29
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 124 in the degree row witness data. -/
noncomputable def m124 : CheckedMaskMove where
  level := 3
  source := 103
  destination := 59
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 125 in the degree row witness data. -/
noncomputable def m125 : CheckedMaskMove where
  level := 3
  source := 103
  destination := 59
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 126 in the degree row witness data. -/
noncomputable def m126 : CheckedMaskMove where
  level := 3
  source := 107
  destination := 59
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 127 in the degree row witness data. -/
noncomputable def m127 : CheckedMaskMove where
  level := 3
  source := 107
  destination := 59
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 128 in the degree row witness data. -/
noncomputable def m128 : CheckedMaskMove where
  level := 3
  source := 111
  destination := 63
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 129 in the degree row witness data. -/
noncomputable def m129 : CheckedMaskMove where
  level := 3
  source := 111
  destination := 63
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 130 in the degree row witness data. -/
noncomputable def m130 : CheckedMaskMove where
  level := 3
  source := 291
  destination := 58
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 131 in the degree row witness data. -/
noncomputable def m131 : CheckedMaskMove where
  level := 3
  source := 291
  destination := 58
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 132 in the degree row witness data. -/
noncomputable def m132 : CheckedMaskMove where
  level := 3
  source := 295
  destination := 185
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 133 in the degree row witness data. -/
noncomputable def m133 : CheckedMaskMove where
  level := 3
  source := 295
  destination := 185
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 134 in the degree row witness data. -/
noncomputable def m134 : CheckedMaskMove where
  level := 3
  source := 299
  destination := 185
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 135 in the degree row witness data. -/
noncomputable def m135 : CheckedMaskMove where
  level := 3
  source := 299
  destination := 185
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 136 in the degree row witness data. -/
noncomputable def m136 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 137 in the degree row witness data. -/
noncomputable def m137 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 138 in the degree row witness data. -/
noncomputable def m138 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 139 in the degree row witness data. -/
noncomputable def m139 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 140 in the degree row witness data. -/
noncomputable def m140 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 141 in the degree row witness data. -/
noncomputable def m141 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 142 in the degree row witness data. -/
noncomputable def m142 : CheckedMaskMove where
  level := 3
  source := 303
  destination := 207
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 143 in the degree row witness data. -/
noncomputable def m143 : CheckedMaskMove where
  level := 3
  source := 355
  destination := 62
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 144 in the degree row witness data. -/
noncomputable def m144 : CheckedMaskMove where
  level := 3
  source := 355
  destination := 62
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 145 in the degree row witness data. -/
noncomputable def m145 : CheckedMaskMove where
  level := 3
  source := 359
  destination := 221
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 146 in the degree row witness data. -/
noncomputable def m146 : CheckedMaskMove where
  level := 3
  source := 359
  destination := 221
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 147 in the degree row witness data. -/
noncomputable def m147 : CheckedMaskMove where
  level := 3
  source := 363
  destination := 187
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 148 in the degree row witness data. -/
noncomputable def m148 : CheckedMaskMove where
  level := 3
  source := 363
  destination := 187
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 149 in the degree row witness data. -/
noncomputable def m149 : CheckedMaskMove where
  level := 3
  source := 367
  destination := 223
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 150 in the degree row witness data. -/
noncomputable def m150 : CheckedMaskMove where
  level := 3
  source := 367
  destination := 223
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 151 in the degree row witness data. -/
noncomputable def m151 : CheckedMaskMove where
  level := 3
  source := 555
  destination := 62
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 152 in the degree row witness data. -/
noncomputable def m152 : CheckedMaskMove where
  level := 3
  source := 555
  destination := 62
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 153 in the degree row witness data. -/
noncomputable def m153 : CheckedMaskMove where
  level := 3
  source := 559
  destination := 63
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 154 in the degree row witness data. -/
noncomputable def m154 : CheckedMaskMove where
  level := 3
  source := 559
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 155 in the degree row witness data. -/
noncomputable def m155 : CheckedMaskMove where
  level := 3
  source := 611
  destination := 185
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 156 in the degree row witness data. -/
noncomputable def m156 : CheckedMaskMove where
  level := 3
  source := 611
  destination := 185
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 157 in the degree row witness data. -/
noncomputable def m157 : CheckedMaskMove where
  level := 3
  source := 615
  destination := 187
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 158 in the degree row witness data. -/
noncomputable def m158 : CheckedMaskMove where
  level := 3
  source := 615
  destination := 187
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 159 in the degree row witness data. -/
noncomputable def m159 : CheckedMaskMove where
  level := 3
  source := 619
  destination := 187
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 160 in the degree row witness data. -/
noncomputable def m160 : CheckedMaskMove where
  level := 3
  source := 619
  destination := 187
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 161 in the degree row witness data. -/
noncomputable def m161 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 162 in the degree row witness data. -/
noncomputable def m162 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 163 in the degree row witness data. -/
noncomputable def m163 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 164 in the degree row witness data. -/
noncomputable def m164 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 165 in the degree row witness data. -/
noncomputable def m165 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 166 in the degree row witness data. -/
noncomputable def m166 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 167 in the degree row witness data. -/
noncomputable def m167 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 168 in the degree row witness data. -/
noncomputable def m168 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 169 in the degree row witness data. -/
noncomputable def m169 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 170 in the degree row witness data. -/
noncomputable def m170 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 171 in the degree row witness data. -/
noncomputable def m171 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 172 in the degree row witness data. -/
noncomputable def m172 : CheckedMaskMove where
  level := 3
  source := 803
  destination := 220
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 173 in the degree row witness data. -/
noncomputable def m173 : CheckedMaskMove where
  level := 3
  source := 807
  destination := 221
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 174 in the degree row witness data. -/
noncomputable def m174 : CheckedMaskMove where
  level := 3
  source := 807
  destination := 221
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 175 in the degree row witness data. -/
noncomputable def m175 : CheckedMaskMove where
  level := 3
  source := 811
  destination := 221
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 176 in the degree row witness data. -/
noncomputable def m176 : CheckedMaskMove where
  level := 3
  source := 811
  destination := 221
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 177 in the degree row witness data. -/
noncomputable def m177 : CheckedMaskMove where
  level := 3
  source := 815
  destination := 223
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 178 in the degree row witness data. -/
noncomputable def m178 : CheckedMaskMove where
  level := 3
  source := 815
  destination := 223
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 179 in the degree row witness data. -/
noncomputable def m179 : CheckedMaskMove where
  level := 3
  source := 867
  destination := 221
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 180 in the degree row witness data. -/
noncomputable def m180 : CheckedMaskMove where
  level := 3
  source := 867
  destination := 221
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 181 in the degree row witness data. -/
noncomputable def m181 : CheckedMaskMove where
  level := 3
  source := 871
  destination := 254
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 182 in the degree row witness data. -/
noncomputable def m182 : CheckedMaskMove where
  level := 3
  source := 871
  destination := 254
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 183 in the degree row witness data. -/
noncomputable def m183 : CheckedMaskMove where
  level := 3
  source := 871
  destination := 254
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 184 in the degree row witness data. -/
noncomputable def m184 : CheckedMaskMove where
  level := 3
  source := 875
  destination := 223
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 185 in the degree row witness data. -/
noncomputable def m185 : CheckedMaskMove where
  level := 3
  source := 875
  destination := 223
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 186 in the degree row witness data. -/
noncomputable def m186 : CheckedMaskMove where
  level := 3
  source := 879
  destination := 255
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 187 in the degree row witness data. -/
noncomputable def m187 : CheckedMaskMove where
  level := 3
  source := 879
  destination := 255
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 188 in the degree row witness data. -/
noncomputable def m188 : CheckedMaskMove where
  level := 3
  source := 879
  destination := 255
  witness := ⟨#[1, 2, 4, 3, 0], #[4, 0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 189 in the degree row witness data. -/
noncomputable def m189 : CheckedMaskMove where
  level := 4
  source := 91
  destination := 61
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 190 in the degree row witness data. -/
noncomputable def m190 : CheckedMaskMove where
  level := 4
  source := 91
  destination := 61
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 191 in the degree row witness data. -/
noncomputable def m191 : CheckedMaskMove where
  level := 4
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 192 in the degree row witness data. -/
noncomputable def m192 : CheckedMaskMove where
  level := 4
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 193 in the degree row witness data. -/
noncomputable def m193 : CheckedMaskMove where
  level := 4
  source := 95
  destination := 63
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 194 in the degree row witness data. -/
noncomputable def m194 : CheckedMaskMove where
  level := 4
  source := 95
  destination := 63
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 195 in the degree row witness data. -/
noncomputable def m195 : CheckedMaskMove where
  level := 4
  source := 211
  destination := 121
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 196 in the degree row witness data. -/
noncomputable def m196 : CheckedMaskMove where
  level := 4
  source := 211
  destination := 121
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 197 in the degree row witness data. -/
noncomputable def m197 : CheckedMaskMove where
  level := 4
  source := 211
  destination := 121
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 198 in the degree row witness data. -/
noncomputable def m198 : CheckedMaskMove where
  level := 4
  source := 211
  destination := 121
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 199 in the degree row witness data. -/
noncomputable def m199 : CheckedMaskMove where
  level := 4
  source := 211
  destination := 121
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 200 in the degree row witness data. -/
noncomputable def m200 : CheckedMaskMove where
  level := 4
  source := 215
  destination := 123
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 201 in the degree row witness data. -/
noncomputable def m201 : CheckedMaskMove where
  level := 4
  source := 215
  destination := 123
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 202 in the degree row witness data. -/
noncomputable def m202 : CheckedMaskMove where
  level := 4
  source := 219
  destination := 123
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 203 in the degree row witness data. -/
noncomputable def m203 : CheckedMaskMove where
  level := 4
  source := 223
  destination := 127
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 204 in the degree row witness data. -/
noncomputable def m204 : CheckedMaskMove where
  level := 4
  source := 4187
  destination := 126
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 205 in the degree row witness data. -/
noncomputable def m205 : CheckedMaskMove where
  level := 4
  source := 4187
  destination := 126
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 206 in the degree row witness data. -/
noncomputable def m206 : CheckedMaskMove where
  level := 4
  source := 4191
  destination := 127
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 207 in the degree row witness data. -/
noncomputable def m207 : CheckedMaskMove where
  level := 4
  source := 4191
  destination := 127
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 208 in the degree row witness data. -/
noncomputable def m208 : CheckedMaskMove where
  level := 4
  source := 4307
  destination := 633
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 209 in the degree row witness data. -/
noncomputable def m209 : CheckedMaskMove where
  level := 4
  source := 4307
  destination := 633
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 210 in the degree row witness data. -/
noncomputable def m210 : CheckedMaskMove where
  level := 4
  source := 4307
  destination := 633
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 211 in the degree row witness data. -/
noncomputable def m211 : CheckedMaskMove where
  level := 4
  source := 4311
  destination := 635
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 212 in the degree row witness data. -/
noncomputable def m212 : CheckedMaskMove where
  level := 4
  source := 4311
  destination := 635
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 213 in the degree row witness data. -/
noncomputable def m213 : CheckedMaskMove where
  level := 4
  source := 4311
  destination := 635
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 214 in the degree row witness data. -/
noncomputable def m214 : CheckedMaskMove where
  level := 4
  source := 4311
  destination := 635
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 215 in the degree row witness data. -/
noncomputable def m215 : CheckedMaskMove where
  level := 4
  source := 4315
  destination := 635
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 216 in the degree row witness data. -/
noncomputable def m216 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 217 in the degree row witness data. -/
noncomputable def m217 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 218 in the degree row witness data. -/
noncomputable def m218 : CheckedMaskMove where
  level := 4
  source := 8283
  destination := 126
  witness := ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 219 in the degree row witness data. -/
noncomputable def m219 : CheckedMaskMove where
  level := 4
  source := 8283
  destination := 126
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 220 in the degree row witness data. -/
noncomputable def m220 : CheckedMaskMove where
  level := 4
  source := 8287
  destination := 127
  witness := ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 221 in the degree row witness data. -/
noncomputable def m221 : CheckedMaskMove where
  level := 4
  source := 8287
  destination := 127
  witness := ⟨#[0, 2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 222 in the degree row witness data. -/
noncomputable def m222 : CheckedMaskMove where
  level := 4
  source := 8403
  destination := 693
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 223 in the degree row witness data. -/
noncomputable def m223 : CheckedMaskMove where
  level := 4
  source := 8403
  destination := 693
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 224 in the degree row witness data. -/
noncomputable def m224 : CheckedMaskMove where
  level := 4
  source := 8407
  destination := 695
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 225 in the degree row witness data. -/
noncomputable def m225 : CheckedMaskMove where
  level := 4
  source := 8411
  destination := 701
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 226 in the degree row witness data. -/
noncomputable def m226 : CheckedMaskMove where
  level := 4
  source := 8415
  destination := 703
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 227 in the degree row witness data. -/
noncomputable def m227 : CheckedMaskMove where
  level := 4
  source := 8415
  destination := 703
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 228 in the degree row witness data. -/
noncomputable def m228 : CheckedMaskMove where
  level := 4
  source := 12379
  destination := 254
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 229 in the degree row witness data. -/
noncomputable def m229 : CheckedMaskMove where
  level := 4
  source := 12379
  destination := 254
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 230 in the degree row witness data. -/
noncomputable def m230 : CheckedMaskMove where
  level := 4
  source := 12383
  destination := 255
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 231 in the degree row witness data. -/
noncomputable def m231 : CheckedMaskMove where
  level := 4
  source := 12383
  destination := 255
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 232 in the degree row witness data. -/
noncomputable def m232 : CheckedMaskMove where
  level := 4
  source := 12499
  destination := 762
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 233 in the degree row witness data. -/
noncomputable def m233 : CheckedMaskMove where
  level := 4
  source := 12503
  destination := 763
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 234 in the degree row witness data. -/
noncomputable def m234 : CheckedMaskMove where
  level := 4
  source := 12507
  destination := 766
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 235 in the degree row witness data. -/
noncomputable def m235 : CheckedMaskMove where
  level := 4
  source := 12511
  destination := 767
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 236 in the degree row witness data. -/
noncomputable def m236 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 237 in the degree row witness data. -/
noncomputable def m237 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 238 in the degree row witness data. -/
noncomputable def m238 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 239 in the degree row witness data. -/
noncomputable def m239 : CheckedMaskMove where
  level := 3
  source := 139
  destination := 29
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 240 in the degree row witness data. -/
noncomputable def m240 : CheckedMaskMove where
  level := 3
  source := 139
  destination := 29
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 241 in the degree row witness data. -/
noncomputable def m241 : CheckedMaskMove where
  level := 3
  source := 143
  destination := 31
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 242 in the degree row witness data. -/
noncomputable def m242 : CheckedMaskMove where
  level := 3
  source := 143
  destination := 31
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 243 in the degree row witness data. -/
noncomputable def m243 : CheckedMaskMove where
  level := 3
  source := 143
  destination := 31
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 244 in the degree row witness data. -/
noncomputable def m244 : CheckedMaskMove where
  level := 3
  source := 143
  destination := 31
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 245 in the degree row witness data. -/
noncomputable def m245 : CheckedMaskMove where
  level := 3
  source := 195
  destination := 58
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 246 in the degree row witness data. -/
noncomputable def m246 : CheckedMaskMove where
  level := 3
  source := 195
  destination := 58
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 247 in the degree row witness data. -/
noncomputable def m247 : CheckedMaskMove where
  level := 3
  source := 199
  destination := 185
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 248 in the degree row witness data. -/
noncomputable def m248 : CheckedMaskMove where
  level := 3
  source := 199
  destination := 185
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 249 in the degree row witness data. -/
noncomputable def m249 : CheckedMaskMove where
  level := 3
  source := 203
  destination := 185
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 250 in the degree row witness data. -/
noncomputable def m250 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 251 in the degree row witness data. -/
noncomputable def m251 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 252 in the degree row witness data. -/
noncomputable def m252 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 253 in the degree row witness data. -/
noncomputable def m253 : CheckedMaskMove where
  level := 3
  source := 387
  destination := 29
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 254 in the degree row witness data. -/
noncomputable def m254 : CheckedMaskMove where
  level := 3
  source := 387
  destination := 29
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 255 in the degree row witness data. -/
noncomputable def m255 : CheckedMaskMove where
  level := 3
  source := 395
  destination := 59
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 256 in the degree row witness data. -/
noncomputable def m256 : CheckedMaskMove where
  level := 3
  source := 395
  destination := 59
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 257 in the degree row witness data. -/
noncomputable def m257 : CheckedMaskMove where
  level := 3
  source := 399
  destination := 63
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 258 in the degree row witness data. -/
noncomputable def m258 : CheckedMaskMove where
  level := 3
  source := 399
  destination := 63
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 259 in the degree row witness data. -/
noncomputable def m259 : CheckedMaskMove where
  level := 3
  source := 451
  destination := 62
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 260 in the degree row witness data. -/
noncomputable def m260 : CheckedMaskMove where
  level := 3
  source := 451
  destination := 62
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 261 in the degree row witness data. -/
noncomputable def m261 : CheckedMaskMove where
  level := 3
  source := 455
  destination := 221
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 262 in the degree row witness data. -/
noncomputable def m262 : CheckedMaskMove where
  level := 3
  source := 455
  destination := 221
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 263 in the degree row witness data. -/
noncomputable def m263 : CheckedMaskMove where
  level := 3
  source := 459
  destination := 187
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 264 in the degree row witness data. -/
noncomputable def m264 : CheckedMaskMove where
  level := 3
  source := 459
  destination := 187
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 265 in the degree row witness data. -/
noncomputable def m265 : CheckedMaskMove where
  level := 3
  source := 463
  destination := 223
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 266 in the degree row witness data. -/
noncomputable def m266 : CheckedMaskMove where
  level := 3
  source := 463
  destination := 223
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 267 in the degree row witness data. -/
noncomputable def m267 : CheckedMaskMove where
  level := 3
  source := 651
  destination := 62
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 268 in the degree row witness data. -/
noncomputable def m268 : CheckedMaskMove where
  level := 3
  source := 651
  destination := 62
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 269 in the degree row witness data. -/
noncomputable def m269 : CheckedMaskMove where
  level := 3
  source := 655
  destination := 63
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 270 in the degree row witness data. -/
noncomputable def m270 : CheckedMaskMove where
  level := 3
  source := 655
  destination := 63
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 271 in the degree row witness data. -/
noncomputable def m271 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 272 in the degree row witness data. -/
noncomputable def m272 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 273 in the degree row witness data. -/
noncomputable def m273 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 274 in the degree row witness data. -/
noncomputable def m274 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 275 in the degree row witness data. -/
noncomputable def m275 : CheckedMaskMove where
  level := 3
  source := 707
  destination := 220
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 276 in the degree row witness data. -/
noncomputable def m276 : CheckedMaskMove where
  level := 3
  source := 711
  destination := 221
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 277 in the degree row witness data. -/
noncomputable def m277 : CheckedMaskMove where
  level := 3
  source := 711
  destination := 221
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 278 in the degree row witness data. -/
noncomputable def m278 : CheckedMaskMove where
  level := 3
  source := 715
  destination := 221
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 279 in the degree row witness data. -/
noncomputable def m279 : CheckedMaskMove where
  level := 3
  source := 719
  destination := 223
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 280 in the degree row witness data. -/
noncomputable def m280 : CheckedMaskMove where
  level := 3
  source := 719
  destination := 223
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 281 in the degree row witness data. -/
noncomputable def m281 : CheckedMaskMove where
  level := 3
  source := 899
  destination := 185
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 282 in the degree row witness data. -/
noncomputable def m282 : CheckedMaskMove where
  level := 3
  source := 899
  destination := 185
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 283 in the degree row witness data. -/
noncomputable def m283 : CheckedMaskMove where
  level := 3
  source := 907
  destination := 187
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 284 in the degree row witness data. -/
noncomputable def m284 : CheckedMaskMove where
  level := 3
  source := 907
  destination := 187
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 285 in the degree row witness data. -/
noncomputable def m285 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 286 in the degree row witness data. -/
noncomputable def m286 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 287 in the degree row witness data. -/
noncomputable def m287 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 288 in the degree row witness data. -/
noncomputable def m288 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 289 in the degree row witness data. -/
noncomputable def m289 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 290 in the degree row witness data. -/
noncomputable def m290 : CheckedMaskMove where
  level := 3
  source := 963
  destination := 221
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 291 in the degree row witness data. -/
noncomputable def m291 : CheckedMaskMove where
  level := 3
  source := 963
  destination := 221
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 292 in the degree row witness data. -/
noncomputable def m292 : CheckedMaskMove where
  level := 3
  source := 967
  destination := 254
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 293 in the degree row witness data. -/
noncomputable def m293 : CheckedMaskMove where
  level := 3
  source := 967
  destination := 254
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 294 in the degree row witness data. -/
noncomputable def m294 : CheckedMaskMove where
  level := 3
  source := 967
  destination := 254
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 295 in the degree row witness data. -/
noncomputable def m295 : CheckedMaskMove where
  level := 3
  source := 971
  destination := 223
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 296 in the degree row witness data. -/
noncomputable def m296 : CheckedMaskMove where
  level := 3
  source := 971
  destination := 223
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 297 in the degree row witness data. -/
noncomputable def m297 : CheckedMaskMove where
  level := 3
  source := 975
  destination := 255
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 298 in the degree row witness data. -/
noncomputable def m298 : CheckedMaskMove where
  level := 3
  source := 975
  destination := 255
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 299 in the degree row witness data. -/
noncomputable def m299 : CheckedMaskMove where
  level := 3
  source := 975
  destination := 255
  witness := ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 300 in the degree row witness data. -/
noncomputable def m300 : CheckedMaskMove where
  level := 4
  source := 539
  destination := 61
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 301 in the degree row witness data. -/
noncomputable def m301 : CheckedMaskMove where
  level := 4
  source := 539
  destination := 61
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 302 in the degree row witness data. -/
noncomputable def m302 : CheckedMaskMove where
  level := 4
  source := 543
  destination := 63
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 303 in the degree row witness data. -/
noncomputable def m303 : CheckedMaskMove where
  level := 4
  source := 543
  destination := 63
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 304 in the degree row witness data. -/
noncomputable def m304 : CheckedMaskMove where
  level := 4
  source := 543
  destination := 63
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 305 in the degree row witness data. -/
noncomputable def m305 : CheckedMaskMove where
  level := 4
  source := 543
  destination := 63
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 306 in the degree row witness data. -/
noncomputable def m306 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 307 in the degree row witness data. -/
noncomputable def m307 : CheckedMaskMove where
  level := 4
  source := 659
  destination := 659
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 308 in the degree row witness data. -/
noncomputable def m308 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 309 in the degree row witness data. -/
noncomputable def m309 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 310 in the degree row witness data. -/
noncomputable def m310 : CheckedMaskMove where
  level := 4
  source := 667
  destination := 663
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 311 in the degree row witness data. -/
noncomputable def m311 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 312 in the degree row witness data. -/
noncomputable def m312 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 313 in the degree row witness data. -/
noncomputable def m313 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 314 in the degree row witness data. -/
noncomputable def m314 : CheckedMaskMove where
  level := 4
  source := 4635
  destination := 126
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 315 in the degree row witness data. -/
noncomputable def m315 : CheckedMaskMove where
  level := 4
  source := 4635
  destination := 126
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 316 in the degree row witness data. -/
noncomputable def m316 : CheckedMaskMove where
  level := 4
  source := 4639
  destination := 127
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 317 in the degree row witness data. -/
noncomputable def m317 : CheckedMaskMove where
  level := 4
  source := 4639
  destination := 127
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 318 in the degree row witness data. -/
noncomputable def m318 : CheckedMaskMove where
  level := 4
  source := 4755
  destination := 700
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 319 in the degree row witness data. -/
noncomputable def m319 : CheckedMaskMove where
  level := 4
  source := 4755
  destination := 700
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 320 in the degree row witness data. -/
noncomputable def m320 : CheckedMaskMove where
  level := 4
  source := 4759
  destination := 701
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 321 in the degree row witness data. -/
noncomputable def m321 : CheckedMaskMove where
  level := 4
  source := 4763
  destination := 701
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 322 in the degree row witness data. -/
noncomputable def m322 : CheckedMaskMove where
  level := 4
  source := 4767
  destination := 703
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 323 in the degree row witness data. -/
noncomputable def m323 : CheckedMaskMove where
  level := 4
  source := 4767
  destination := 703
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 324 in the degree row witness data. -/
noncomputable def m324 : CheckedMaskMove where
  level := 4
  source := 8731
  destination := 126
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 325 in the degree row witness data. -/
noncomputable def m325 : CheckedMaskMove where
  level := 4
  source := 8731
  destination := 126
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 326 in the degree row witness data. -/
noncomputable def m326 : CheckedMaskMove where
  level := 4
  source := 8735
  destination := 127
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 327 in the degree row witness data. -/
noncomputable def m327 : CheckedMaskMove where
  level := 4
  source := 8735
  destination := 127
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 328 in the degree row witness data. -/
noncomputable def m328 : CheckedMaskMove where
  level := 4
  source := 8851
  destination := 922
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 329 in the degree row witness data. -/
noncomputable def m329 : CheckedMaskMove where
  level := 4
  source := 8851
  destination := 922
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 330 in the degree row witness data. -/
noncomputable def m330 : CheckedMaskMove where
  level := 4
  source := 8855
  destination := 923
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 331 in the degree row witness data. -/
noncomputable def m331 : CheckedMaskMove where
  level := 4
  source := 8855
  destination := 923
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 332 in the degree row witness data. -/
noncomputable def m332 : CheckedMaskMove where
  level := 4
  source := 8859
  destination := 926
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 333 in the degree row witness data. -/
noncomputable def m333 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 334 in the degree row witness data. -/
noncomputable def m334 : CheckedMaskMove where
  level := 4
  source := 12827
  destination := 254
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 335 in the degree row witness data. -/
noncomputable def m335 : CheckedMaskMove where
  level := 4
  source := 12827
  destination := 254
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 336 in the degree row witness data. -/
noncomputable def m336 : CheckedMaskMove where
  level := 4
  source := 12831
  destination := 255
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 337 in the degree row witness data. -/
noncomputable def m337 : CheckedMaskMove where
  level := 4
  source := 12831
  destination := 255
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 338 in the degree row witness data. -/
noncomputable def m338 : CheckedMaskMove where
  level := 4
  source := 12947
  destination := 956
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 339 in the degree row witness data. -/
noncomputable def m339 : CheckedMaskMove where
  level := 4
  source := 12947
  destination := 956
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 340 in the degree row witness data. -/
noncomputable def m340 : CheckedMaskMove where
  level := 4
  source := 12947
  destination := 956
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 341 in the degree row witness data. -/
noncomputable def m341 : CheckedMaskMove where
  level := 4
  source := 12951
  destination := 957
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 342 in the degree row witness data. -/
noncomputable def m342 : CheckedMaskMove where
  level := 4
  source := 12951
  destination := 957
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 343 in the degree row witness data. -/
noncomputable def m343 : CheckedMaskMove where
  level := 4
  source := 12955
  destination := 958
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 344 in the degree row witness data. -/
noncomputable def m344 : CheckedMaskMove where
  level := 4
  source := 12959
  destination := 959
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 345 in the degree row witness data. -/
noncomputable def m345 : CheckedMaskMove where
  level := 3
  source := 171
  destination := 62
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 346 in the degree row witness data. -/
noncomputable def m346 : CheckedMaskMove where
  level := 3
  source := 171
  destination := 62
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 347 in the degree row witness data. -/
noncomputable def m347 : CheckedMaskMove where
  level := 3
  source := 175
  destination := 63
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 348 in the degree row witness data. -/
noncomputable def m348 : CheckedMaskMove where
  level := 3
  source := 175
  destination := 63
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 349 in the degree row witness data. -/
noncomputable def m349 : CheckedMaskMove where
  level := 3
  source := 227
  destination := 62
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 350 in the degree row witness data. -/
noncomputable def m350 : CheckedMaskMove where
  level := 3
  source := 227
  destination := 62
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 351 in the degree row witness data. -/
noncomputable def m351 : CheckedMaskMove where
  level := 3
  source := 231
  destination := 187
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 352 in the degree row witness data. -/
noncomputable def m352 : CheckedMaskMove where
  level := 3
  source := 231
  destination := 187
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 353 in the degree row witness data. -/
noncomputable def m353 : CheckedMaskMove where
  level := 3
  source := 235
  destination := 221
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 354 in the degree row witness data. -/
noncomputable def m354 : CheckedMaskMove where
  level := 3
  source := 235
  destination := 221
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 355 in the degree row witness data. -/
noncomputable def m355 : CheckedMaskMove where
  level := 3
  source := 239
  destination := 223
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 356 in the degree row witness data. -/
noncomputable def m356 : CheckedMaskMove where
  level := 3
  source := 239
  destination := 223
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 357 in the degree row witness data. -/
noncomputable def m357 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 358 in the degree row witness data. -/
noncomputable def m358 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 359 in the degree row witness data. -/
noncomputable def m359 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 360 in the degree row witness data. -/
noncomputable def m360 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 361 in the degree row witness data. -/
noncomputable def m361 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 362 in the degree row witness data. -/
noncomputable def m362 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 363 in the degree row witness data. -/
noncomputable def m363 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 364 in the degree row witness data. -/
noncomputable def m364 : CheckedMaskMove where
  level := 3
  source := 483
  destination := 126
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 365 in the degree row witness data. -/
noncomputable def m365 : CheckedMaskMove where
  level := 3
  source := 491
  destination := 254
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 366 in the degree row witness data. -/
noncomputable def m366 : CheckedMaskMove where
  level := 3
  source := 491
  destination := 254
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 367 in the degree row witness data. -/
noncomputable def m367 : CheckedMaskMove where
  level := 3
  source := 491
  destination := 254
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 368 in the degree row witness data. -/
noncomputable def m368 : CheckedMaskMove where
  level := 3
  source := 491
  destination := 254
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 369 in the degree row witness data. -/
noncomputable def m369 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 370 in the degree row witness data. -/
noncomputable def m370 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 371 in the degree row witness data. -/
noncomputable def m371 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 372 in the degree row witness data. -/
noncomputable def m372 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 373 in the degree row witness data. -/
noncomputable def m373 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 374 in the degree row witness data. -/
noncomputable def m374 : CheckedMaskMove where
  level := 3
  source := 495
  destination := 495
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 375 in the degree row witness data. -/
noncomputable def m375 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 376 in the degree row witness data. -/
noncomputable def m376 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 377 in the degree row witness data. -/
noncomputable def m377 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 378 in the degree row witness data. -/
noncomputable def m378 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 379 in the degree row witness data. -/
noncomputable def m379 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 380 in the degree row witness data. -/
noncomputable def m380 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 381 in the degree row witness data. -/
noncomputable def m381 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 382 in the degree row witness data. -/
noncomputable def m382 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 383 in the degree row witness data. -/
noncomputable def m383 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 384 in the degree row witness data. -/
noncomputable def m384 : CheckedMaskMove where
  level := 3
  source := 683
  destination := 126
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 385 in the degree row witness data. -/
noncomputable def m385 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 386 in the degree row witness data. -/
noncomputable def m386 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 387 in the degree row witness data. -/
noncomputable def m387 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 388 in the degree row witness data. -/
noncomputable def m388 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 389 in the degree row witness data. -/
noncomputable def m389 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 390 in the degree row witness data. -/
noncomputable def m390 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 391 in the degree row witness data. -/
noncomputable def m391 : CheckedMaskMove where
  level := 3
  source := 739
  destination := 221
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 392 in the degree row witness data. -/
noncomputable def m392 : CheckedMaskMove where
  level := 3
  source := 739
  destination := 221
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 393 in the degree row witness data. -/
noncomputable def m393 : CheckedMaskMove where
  level := 3
  source := 743
  destination := 223
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 394 in the degree row witness data. -/
noncomputable def m394 : CheckedMaskMove where
  level := 3
  source := 743
  destination := 223
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 395 in the degree row witness data. -/
noncomputable def m395 : CheckedMaskMove where
  level := 3
  source := 747
  destination := 254
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 396 in the degree row witness data. -/
noncomputable def m396 : CheckedMaskMove where
  level := 3
  source := 747
  destination := 254
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 397 in the degree row witness data. -/
noncomputable def m397 : CheckedMaskMove where
  level := 3
  source := 751
  destination := 255
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 398 in the degree row witness data. -/
noncomputable def m398 : CheckedMaskMove where
  level := 3
  source := 995
  destination := 254
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 399 in the degree row witness data. -/
noncomputable def m399 : CheckedMaskMove where
  level := 3
  source := 995
  destination := 254
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P001 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 400 in the degree row witness data. -/
noncomputable def m400 : CheckedMaskMove where
  level := 3
  source := 995
  destination := 254
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 401 in the degree row witness data. -/
noncomputable def m401 : CheckedMaskMove where
  level := 3
  source := 995
  destination := 254
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 402 in the degree row witness data. -/
noncomputable def m402 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 403 in the degree row witness data. -/
noncomputable def m403 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 404 in the degree row witness data. -/
noncomputable def m404 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 405 in the degree row witness data. -/
noncomputable def m405 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 406 in the degree row witness data. -/
noncomputable def m406 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[4, 1, 2, 3, 0], #[4, 1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 407 in the degree row witness data. -/
noncomputable def m407 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[4, 2, 1, 3, 0], #[4, 2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 408 in the degree row witness data. -/
noncomputable def m408 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 409 in the degree row witness data. -/
noncomputable def m409 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 410 in the degree row witness data. -/
noncomputable def m410 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 411 in the degree row witness data. -/
noncomputable def m411 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 412 in the degree row witness data. -/
noncomputable def m412 : CheckedMaskMove where
  level := 4
  source := 603
  destination := 126
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 413 in the degree row witness data. -/
noncomputable def m413 : CheckedMaskMove where
  level := 4
  source := 603
  destination := 126
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 414 in the degree row witness data. -/
noncomputable def m414 : CheckedMaskMove where
  level := 4
  source := 607
  destination := 127
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 415 in the degree row witness data. -/
noncomputable def m415 : CheckedMaskMove where
  level := 4
  source := 607
  destination := 127
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 416 in the degree row witness data. -/
noncomputable def m416 : CheckedMaskMove where
  level := 4
  source := 723
  destination := 693
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 417 in the degree row witness data. -/
noncomputable def m417 : CheckedMaskMove where
  level := 4
  source := 723
  destination := 693
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 418 in the degree row witness data. -/
noncomputable def m418 : CheckedMaskMove where
  level := 4
  source := 727
  destination := 695
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 419 in the degree row witness data. -/
noncomputable def m419 : CheckedMaskMove where
  level := 4
  source := 731
  destination := 701
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 420 in the degree row witness data. -/
noncomputable def m420 : CheckedMaskMove where
  level := 4
  source := 735
  destination := 703
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 421 in the degree row witness data. -/
noncomputable def m421 : CheckedMaskMove where
  level := 4
  source := 735
  destination := 703
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 422 in the degree row witness data. -/
noncomputable def m422 : CheckedMaskMove where
  level := 4
  source := 4699
  destination := 254
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 423 in the degree row witness data. -/
noncomputable def m423 : CheckedMaskMove where
  level := 4
  source := 4699
  destination := 254
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 424 in the degree row witness data. -/
noncomputable def m424 : CheckedMaskMove where
  level := 4
  source := 4699
  destination := 254
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 425 in the degree row witness data. -/
noncomputable def m425 : CheckedMaskMove where
  level := 4
  source := 4699
  destination := 254
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 426 in the degree row witness data. -/
noncomputable def m426 : CheckedMaskMove where
  level := 4
  source := 4699
  destination := 254
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 427 in the degree row witness data. -/
noncomputable def m427 : CheckedMaskMove where
  level := 4
  source := 4703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 428 in the degree row witness data. -/
noncomputable def m428 : CheckedMaskMove where
  level := 4
  source := 4703
  destination := 255
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 429 in the degree row witness data. -/
noncomputable def m429 : CheckedMaskMove where
  level := 4
  source := 4703
  destination := 255
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 430 in the degree row witness data. -/
noncomputable def m430 : CheckedMaskMove where
  level := 4
  source := 4703
  destination := 255
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 431 in the degree row witness data. -/
noncomputable def m431 : CheckedMaskMove where
  level := 4
  source := 4703
  destination := 255
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 432 in the degree row witness data. -/
noncomputable def m432 : CheckedMaskMove where
  level := 4
  source := 4819
  destination := 762
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 433 in the degree row witness data. -/
noncomputable def m433 : CheckedMaskMove where
  level := 4
  source := 4823
  destination := 763
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 434 in the degree row witness data. -/
noncomputable def m434 : CheckedMaskMove where
  level := 4
  source := 4827
  destination := 766
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 435 in the degree row witness data. -/
noncomputable def m435 : CheckedMaskMove where
  level := 4
  source := 4831
  destination := 767
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 436 in the degree row witness data. -/
noncomputable def m436 : CheckedMaskMove where
  level := 4
  source := 8795
  destination := 254
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 437 in the degree row witness data. -/
noncomputable def m437 : CheckedMaskMove where
  level := 4
  source := 8795
  destination := 254
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 438 in the degree row witness data. -/
noncomputable def m438 : CheckedMaskMove where
  level := 4
  source := 8799
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 439 in the degree row witness data. -/
noncomputable def m439 : CheckedMaskMove where
  level := 4
  source := 8799
  destination := 255
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 440 in the degree row witness data. -/
noncomputable def m440 : CheckedMaskMove where
  level := 4
  source := 8915
  destination := 954
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 441 in the degree row witness data. -/
noncomputable def m441 : CheckedMaskMove where
  level := 4
  source := 8915
  destination := 954
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 442 in the degree row witness data. -/
noncomputable def m442 : CheckedMaskMove where
  level := 4
  source := 8915
  destination := 954
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 443 in the degree row witness data. -/
noncomputable def m443 : CheckedMaskMove where
  level := 4
  source := 8915
  destination := 954
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 444 in the degree row witness data. -/
noncomputable def m444 : CheckedMaskMove where
  level := 4
  source := 8919
  destination := 955
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 445 in the degree row witness data. -/
noncomputable def m445 : CheckedMaskMove where
  level := 4
  source := 8919
  destination := 955
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 446 in the degree row witness data. -/
noncomputable def m446 : CheckedMaskMove where
  level := 4
  source := 8923
  destination := 958
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 447 in the degree row witness data. -/
noncomputable def m447 : CheckedMaskMove where
  level := 4
  source := 8927
  destination := 959
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 448 in the degree row witness data. -/
noncomputable def m448 : CheckedMaskMove where
  level := 4
  source := 12891
  destination := 510
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 449 in the degree row witness data. -/
noncomputable def m449 : CheckedMaskMove where
  level := 4
  source := 12891
  destination := 510
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 450 in the degree row witness data. -/
noncomputable def m450 : CheckedMaskMove where
  level := 4
  source := 12891
  destination := 510
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 451 in the degree row witness data. -/
noncomputable def m451 : CheckedMaskMove where
  level := 4
  source := 12891
  destination := 510
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 452 in the degree row witness data. -/
noncomputable def m452 : CheckedMaskMove where
  level := 4
  source := 12891
  destination := 510
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 453 in the degree row witness data. -/
noncomputable def m453 : CheckedMaskMove where
  level := 4
  source := 12895
  destination := 511
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 454 in the degree row witness data. -/
noncomputable def m454 : CheckedMaskMove where
  level := 4
  source := 12895
  destination := 511
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 455 in the degree row witness data. -/
noncomputable def m455 : CheckedMaskMove where
  level := 4
  source := 12895
  destination := 511
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 456 in the degree row witness data. -/
noncomputable def m456 : CheckedMaskMove where
  level := 4
  source := 12895
  destination := 511
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 457 in the degree row witness data. -/
noncomputable def m457 : CheckedMaskMove where
  level := 4
  source := 12895
  destination := 511
  witness := ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 458 in the degree row witness data. -/
noncomputable def m458 : CheckedMaskMove where
  level := 4
  source := 12951
  destination := 957
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 459 in the degree row witness data. -/
noncomputable def m459 : CheckedMaskMove where
  level := 4
  source := 13011
  destination := 958
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 460 in the degree row witness data. -/
noncomputable def m460 : CheckedMaskMove where
  level := 4
  source := 13011
  destination := 958
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 461 in the degree row witness data. -/
noncomputable def m461 : CheckedMaskMove where
  level := 4
  source := 13015
  destination := 959
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 462 in the degree row witness data. -/
noncomputable def m462 : CheckedMaskMove where
  level := 4
  source := 13015
  destination := 959
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 463 in the degree row witness data. -/
noncomputable def m463 : CheckedMaskMove where
  level := 4
  source := 13019
  destination := 1022
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 464 in the degree row witness data. -/
noncomputable def m464 : CheckedMaskMove where
  level := 4
  source := 13019
  destination := 1022
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 465 in the degree row witness data. -/
noncomputable def m465 : CheckedMaskMove where
  level := 4
  source := 13023
  destination := 1023
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 466 in the degree row witness data. -/
noncomputable def m466 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 467 in the degree row witness data. -/
noncomputable def m467 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 468 in the degree row witness data. -/
noncomputable def m468 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 469 in the degree row witness data. -/
noncomputable def m469 : CheckedMaskMove where
  level := 3
  source := 687
  destination := 127
  witness := ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 470 in the degree row witness data. -/
noncomputable def m470 : CheckedMaskMove where
  level := 3
  source := 751
  destination := 255
  witness := ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 471 in the degree row witness data. -/
noncomputable def m471 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 472 in the degree row witness data. -/
noncomputable def m472 : CheckedMaskMove where
  level := 3
  source := 1007
  destination := 511
  witness := ⟨#[2, 4, 3, 1, 0], #[4, 3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 473 in the degree row witness data. -/
noncomputable def m473 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 474 in the degree row witness data. -/
noncomputable def m474 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 475 in the degree row witness data. -/
noncomputable def m475 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 476 in the degree row witness data. -/
noncomputable def m476 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 477 in the degree row witness data. -/
noncomputable def m477 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 478 in the degree row witness data. -/
noncomputable def m478 : CheckedMaskMove where
  level := 4
  source := 271
  destination := 61
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 479 in the degree row witness data. -/
noncomputable def m479 : CheckedMaskMove where
  level := 4
  source := 287
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 480 in the degree row witness data. -/
noncomputable def m480 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 481 in the degree row witness data. -/
noncomputable def m481 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 482 in the degree row witness data. -/
noncomputable def m482 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 483 in the degree row witness data. -/
noncomputable def m483 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 484 in the degree row witness data. -/
noncomputable def m484 : CheckedMaskMove where
  level := 4
  source := 8463
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 485 in the degree row witness data. -/
noncomputable def m485 : CheckedMaskMove where
  level := 4
  source := 8479
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 486 in the degree row witness data. -/
noncomputable def m486 : CheckedMaskMove where
  level := 4
  source := 8919
  destination := 955
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 487 in the degree row witness data. -/
noncomputable def m487 : CheckedMaskMove where
  level := 4
  source := 8919
  destination := 955
  witness := ⟨#[1, 2, 5, 0, 3, 4], #[3, 0, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 488 in the degree row witness data. -/
noncomputable def m488 : CheckedMaskMove where
  level := 4
  source := 13023
  destination := 1023
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 489 in the degree row witness data. -/
noncomputable def m489 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 490 in the degree row witness data. -/
noncomputable def m490 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 491 in the degree row witness data. -/
noncomputable def m491 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 492 in the degree row witness data. -/
noncomputable def m492 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 493 in the degree row witness data. -/
noncomputable def m493 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 494 in the degree row witness data. -/
noncomputable def m494 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 495 in the degree row witness data. -/
noncomputable def m495 : CheckedMaskMove where
  level := 4
  source := 16655
  destination := 126
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 496 in the degree row witness data. -/
noncomputable def m496 : CheckedMaskMove where
  level := 4
  source := 16671
  destination := 127
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 497 in the degree row witness data. -/
noncomputable def m497 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 498 in the degree row witness data. -/
noncomputable def m498 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 499 in the degree row witness data. -/
noncomputable def m499 : CheckedMaskMove where
  level := 4
  source := 24847
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 500 in the degree row witness data. -/
noncomputable def m500 : CheckedMaskMove where
  level := 4
  source := 24863
  destination := 255
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 501 in the degree row witness data. -/
noncomputable def m501 : CheckedMaskMove where
  level := 5
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 502 in the degree row witness data. -/
noncomputable def m502 : CheckedMaskMove where
  level := 5
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 503 in the degree row witness data. -/
noncomputable def m503 : CheckedMaskMove where
  level := 5
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 504 in the degree row witness data. -/
noncomputable def m504 : CheckedMaskMove where
  level := 5
  source := 63
  destination := 63
  witness := ⟨#[0, 3, 2, 4, 5, 1, 6], #[0, 5, 2, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 505 in the degree row witness data. -/
noncomputable def m505 : CheckedMaskMove where
  level := 5
  source := 559
  destination := 125
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 506 in the degree row witness data. -/
noncomputable def m506 : CheckedMaskMove where
  level := 5
  source := 559
  destination := 125
  witness := ⟨#[0, 1, 3, 5, 6, 2, 4], #[0, 1, 5, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 507 in the degree row witness data. -/
noncomputable def m507 : CheckedMaskMove where
  level := 5
  source := 559
  destination := 125
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 508 in the degree row witness data. -/
noncomputable def m508 : CheckedMaskMove where
  level := 5
  source := 575
  destination := 127
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 509 in the degree row witness data. -/
noncomputable def m509 : CheckedMaskMove where
  level := 5
  source := 65599
  destination := 127
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 510 in the degree row witness data. -/
noncomputable def m510 : CheckedMaskMove where
  level := 5
  source := 65599
  destination := 127
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 511 in the degree row witness data. -/
noncomputable def m511 : CheckedMaskMove where
  level := 5
  source := 65599
  destination := 127
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 512 in the degree row witness data. -/
noncomputable def m512 : CheckedMaskMove where
  level := 5
  source := 65599
  destination := 127
  witness := ⟨#[0, 4, 3, 2, 5, 1, 6], #[0, 5, 3, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 513 in the degree row witness data. -/
noncomputable def m513 : CheckedMaskMove where
  level := 5
  source := 66095
  destination := 254
  witness := ⟨#[0, 2, 4, 3, 5, 1, 6], #[0, 5, 1, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 514 in the degree row witness data. -/
noncomputable def m514 : CheckedMaskMove where
  level := 5
  source := 66095
  destination := 254
  witness := ⟨#[0, 2, 4, 3, 6, 1, 5], #[0, 5, 1, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 515 in the degree row witness data. -/
noncomputable def m515 : CheckedMaskMove where
  level := 5
  source := 66095
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 6, 1, 4], #[0, 5, 1, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 516 in the degree row witness data. -/
noncomputable def m516 : CheckedMaskMove where
  level := 5
  source := 66111
  destination := 255
  witness := ⟨#[0, 2, 4, 3, 5, 1, 6], #[0, 5, 1, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 517 in the degree row witness data. -/
noncomputable def m517 : CheckedMaskMove where
  level := 5
  source := 131135
  destination := 127
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 518 in the degree row witness data. -/
noncomputable def m518 : CheckedMaskMove where
  level := 5
  source := 131135
  destination := 127
  witness := ⟨#[0, 3, 5, 1, 6, 4, 2], #[0, 3, 6, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 519 in the degree row witness data. -/
noncomputable def m519 : CheckedMaskMove where
  level := 5
  source := 131135
  destination := 127
  witness := ⟨#[0, 4, 3, 1, 5, 6, 2], #[0, 3, 6, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 520 in the degree row witness data. -/
noncomputable def m520 : CheckedMaskMove where
  level := 5
  source := 131135
  destination := 127
  witness := ⟨#[0, 5, 4, 1, 6, 3, 2], #[0, 3, 6, 5, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 521 in the degree row witness data. -/
noncomputable def m521 : CheckedMaskMove where
  level := 5
  source := 131631
  destination := 2359
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 522 in the degree row witness data. -/
noncomputable def m522 : CheckedMaskMove where
  level := 5
  source := 131631
  destination := 2359
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 523 in the degree row witness data. -/
noncomputable def m523 : CheckedMaskMove where
  level := 5
  source := 131647
  destination := 2367
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 524 in the degree row witness data. -/
noncomputable def m524 : CheckedMaskMove where
  level := 5
  source := 131647
  destination := 2367
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 525 in the degree row witness data. -/
noncomputable def m525 : CheckedMaskMove where
  level := 5
  source := 196671
  destination := 255
  witness := ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 526 in the degree row witness data. -/
noncomputable def m526 : CheckedMaskMove where
  level := 5
  source := 196671
  destination := 255
  witness := ⟨#[0, 5, 4, 1, 6, 2, 3], #[0, 3, 5, 6, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 527 in the degree row witness data. -/
noncomputable def m527 : CheckedMaskMove where
  level := 5
  source := 197167
  destination := 2429
  witness := ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 528 in the degree row witness data. -/
noncomputable def m528 : CheckedMaskMove where
  level := 5
  source := 197183
  destination := 2431
  witness := ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 529 in the degree row witness data. -/
noncomputable def m529 : CheckedMaskMove where
  level := 5
  source := 197183
  destination := 2431
  witness := ⟨#[0, 4, 5, 2, 6, 1, 3], #[0, 5, 3, 6, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 530 in the degree row witness data. -/
noncomputable def m530 : CheckedMaskMove where
  level := 5
  source := 262207
  destination := 127
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 531 in the degree row witness data. -/
noncomputable def m531 : CheckedMaskMove where
  level := 5
  source := 262207
  destination := 127
  witness := ⟨#[0, 3, 4, 5, 2, 1, 6], #[0, 5, 4, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 532 in the degree row witness data. -/
noncomputable def m532 : CheckedMaskMove where
  level := 5
  source := 262207
  destination := 127
  witness := ⟨#[0, 4, 3, 5, 1, 2, 6], #[0, 4, 5, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 533 in the degree row witness data. -/
noncomputable def m533 : CheckedMaskMove where
  level := 5
  source := 262207
  destination := 127
  witness := ⟨#[0, 4, 3, 5, 2, 1, 6], #[0, 5, 4, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 534 in the degree row witness data. -/
noncomputable def m534 : CheckedMaskMove where
  level := 5
  source := 262703
  destination := 254
  witness := ⟨#[0, 2, 4, 5, 3, 1, 6], #[0, 5, 1, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 535 in the degree row witness data. -/
noncomputable def m535 : CheckedMaskMove where
  level := 5
  source := 262703
  destination := 254
  witness := ⟨#[0, 2, 4, 6, 3, 1, 5], #[0, 5, 1, 4, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 536 in the degree row witness data. -/
noncomputable def m536 : CheckedMaskMove where
  level := 5
  source := 262703
  destination := 254
  witness := ⟨#[0, 2, 5, 6, 3, 1, 4], #[0, 5, 1, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 537 in the degree row witness data. -/
noncomputable def m537 : CheckedMaskMove where
  level := 5
  source := 262719
  destination := 255
  witness := ⟨#[0, 2, 4, 5, 3, 1, 6], #[0, 5, 1, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 538 in the degree row witness data. -/
noncomputable def m538 : CheckedMaskMove where
  level := 5
  source := 327743
  destination := 255
  witness := ⟨#[0, 4, 5, 2, 3, 1, 6], #[0, 5, 3, 4, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 539 in the degree row witness data. -/
noncomputable def m539 : CheckedMaskMove where
  level := 5
  source := 327743
  destination := 255
  witness := ⟨#[0, 5, 4, 2, 3, 1, 6], #[0, 5, 3, 4, 2, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 540 in the degree row witness data. -/
noncomputable def m540 : CheckedMaskMove where
  level := 5
  source := 328239
  destination := 510
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 541 in the degree row witness data. -/
noncomputable def m541 : CheckedMaskMove where
  level := 5
  source := 328239
  destination := 510
  witness := ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 542 in the degree row witness data. -/
noncomputable def m542 : CheckedMaskMove where
  level := 5
  source := 328255
  destination := 511
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 543 in the degree row witness data. -/
noncomputable def m543 : CheckedMaskMove where
  level := 5
  source := 393279
  destination := 2367
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 544 in the degree row witness data. -/
noncomputable def m544 : CheckedMaskMove where
  level := 5
  source := 393279
  destination := 2367
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 545 in the degree row witness data. -/
noncomputable def m545 : CheckedMaskMove where
  level := 5
  source := 393279
  destination := 2367
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 546 in the degree row witness data. -/
noncomputable def m546 : CheckedMaskMove where
  level := 5
  source := 393279
  destination := 2367
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 547 in the degree row witness data. -/
noncomputable def m547 : CheckedMaskMove where
  level := 5
  source := 393775
  destination := 2878
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 548 in the degree row witness data. -/
noncomputable def m548 : CheckedMaskMove where
  level := 5
  source := 393775
  destination := 2878
  witness := ⟨#[0, 4, 6, 3, 5, 1, 2], #[0, 5, 6, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 549 in the degree row witness data. -/
noncomputable def m549 : CheckedMaskMove where
  level := 5
  source := 393791
  destination := 2879
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 550 in the degree row witness data. -/
noncomputable def m550 : CheckedMaskMove where
  level := 5
  source := 458815
  destination := 2431
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 551 in the degree row witness data. -/
noncomputable def m551 : CheckedMaskMove where
  level := 5
  source := 458815
  destination := 2431
  witness := ⟨#[0, 6, 5, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 552 in the degree row witness data. -/
noncomputable def m552 : CheckedMaskMove where
  level := 5
  source := 459311
  destination := 2942
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 553 in the degree row witness data. -/
noncomputable def m553 : CheckedMaskMove where
  level := 5
  source := 459327
  destination := 2943
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 554 in the degree row witness data. -/
noncomputable def m554 : CheckedMaskMove where
  level := 5
  source := 524351
  destination := 127
  witness := ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 555 in the degree row witness data. -/
noncomputable def m555 : CheckedMaskMove where
  level := 5
  source := 524351
  destination := 127
  witness := ⟨#[0, 3, 5, 6, 1, 4, 2], #[0, 4, 6, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 556 in the degree row witness data. -/
noncomputable def m556 : CheckedMaskMove where
  level := 5
  source := 524351
  destination := 127
  witness := ⟨#[0, 4, 3, 5, 1, 6, 2], #[0, 4, 6, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 557 in the degree row witness data. -/
noncomputable def m557 : CheckedMaskMove where
  level := 5
  source := 524351
  destination := 127
  witness := ⟨#[0, 5, 4, 6, 1, 3, 2], #[0, 4, 6, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 558 in the degree row witness data. -/
noncomputable def m558 : CheckedMaskMove where
  level := 5
  source := 524847
  destination := 2359
  witness := ⟨#[0, 1, 5, 6, 2, 4, 3], #[0, 1, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 559 in the degree row witness data. -/
noncomputable def m559 : CheckedMaskMove where
  level := 5
  source := 524847
  destination := 2359
  witness := ⟨#[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 560 in the degree row witness data. -/
noncomputable def m560 : CheckedMaskMove where
  level := 5
  source := 524863
  destination := 2367
  witness := ⟨#[0, 1, 5, 6, 2, 4, 3], #[0, 1, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 561 in the degree row witness data. -/
noncomputable def m561 : CheckedMaskMove where
  level := 5
  source := 524863
  destination := 2367
  witness := ⟨#[0, 2, 5, 6, 1, 3, 4], #[0, 4, 1, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 562 in the degree row witness data. -/
noncomputable def m562 : CheckedMaskMove where
  level := 5
  source := 589887
  destination := 2367
  witness := ⟨#[0, 5, 6, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 563 in the degree row witness data. -/
noncomputable def m563 : CheckedMaskMove where
  level := 5
  source := 589887
  destination := 2367
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 564 in the degree row witness data. -/
noncomputable def m564 : CheckedMaskMove where
  level := 5
  source := 589887
  destination := 2367
  witness := ⟨#[0, 6, 5, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 565 in the degree row witness data. -/
noncomputable def m565 : CheckedMaskMove where
  level := 5
  source := 589887
  destination := 2367
  witness := ⟨#[0, 6, 5, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 566 in the degree row witness data. -/
noncomputable def m566 : CheckedMaskMove where
  level := 5
  source := 590383
  destination := 2878
  witness := ⟨#[0, 4, 6, 5, 2, 1, 3], #[0, 5, 4, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 567 in the degree row witness data. -/
noncomputable def m567 : CheckedMaskMove where
  level := 5
  source := 590383
  destination := 2878
  witness := ⟨#[0, 4, 6, 5, 3, 1, 2], #[0, 5, 6, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 568 in the degree row witness data. -/
noncomputable def m568 : CheckedMaskMove where
  level := 5
  source := 590399
  destination := 2879
  witness := ⟨#[0, 4, 6, 5, 2, 1, 3], #[0, 5, 4, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 569 in the degree row witness data. -/
noncomputable def m569 : CheckedMaskMove where
  level := 5
  source := 655423
  destination := 255
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 570 in the degree row witness data. -/
noncomputable def m570 : CheckedMaskMove where
  level := 5
  source := 655423
  destination := 255
  witness := ⟨#[0, 4, 6, 2, 3, 5, 1], #[0, 6, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 571 in the degree row witness data. -/
noncomputable def m571 : CheckedMaskMove where
  level := 5
  source := 655423
  destination := 255
  witness := ⟨#[0, 5, 4, 2, 3, 6, 1], #[0, 6, 3, 4, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 572 in the degree row witness data. -/
noncomputable def m572 : CheckedMaskMove where
  level := 5
  source := 655423
  destination := 255
  witness := ⟨#[0, 6, 5, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 573 in the degree row witness data. -/
noncomputable def m573 : CheckedMaskMove where
  level := 5
  source := 655919
  destination := 2875
  witness := ⟨#[0, 2, 6, 4, 5, 3, 1], #[0, 6, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 574 in the degree row witness data. -/
noncomputable def m574 : CheckedMaskMove where
  level := 5
  source := 655935
  destination := 2879
  witness := ⟨#[0, 2, 6, 4, 5, 3, 1], #[0, 6, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 575 in the degree row witness data. -/
noncomputable def m575 : CheckedMaskMove where
  level := 5
  source := 720959
  destination := 2431
  witness := ⟨#[0, 5, 6, 1, 3, 4, 2], #[0, 3, 6, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 576 in the degree row witness data. -/
noncomputable def m576 : CheckedMaskMove where
  level := 5
  source := 720959
  destination := 2431
  witness := ⟨#[0, 5, 6, 2, 4, 3, 1], #[0, 6, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 577 in the degree row witness data. -/
noncomputable def m577 : CheckedMaskMove where
  level := 5
  source := 720959
  destination := 2431
  witness := ⟨#[0, 6, 5, 1, 3, 4, 2], #[0, 3, 6, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 578 in the degree row witness data. -/
noncomputable def m578 : CheckedMaskMove where
  level := 5
  source := 720959
  destination := 2431
  witness := ⟨#[0, 6, 5, 2, 4, 3, 1], #[0, 6, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 579 in the degree row witness data. -/
noncomputable def m579 : CheckedMaskMove where
  level := 5
  source := 721455
  destination := 6845
  witness := ⟨#[0, 4, 6, 3, 5, 2, 1], #[0, 6, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 580 in the degree row witness data. -/
noncomputable def m580 : CheckedMaskMove where
  level := 5
  source := 721471
  destination := 6847
  witness := ⟨#[0, 4, 6, 3, 5, 2, 1], #[0, 6, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 581 in the degree row witness data. -/
noncomputable def m581 : CheckedMaskMove where
  level := 5
  source := 721471
  destination := 6847
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 582 in the degree row witness data. -/
noncomputable def m582 : CheckedMaskMove where
  level := 5
  source := 786495
  destination := 255
  witness := ⟨#[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5, 6, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 583 in the degree row witness data. -/
noncomputable def m583 : CheckedMaskMove where
  level := 5
  source := 786495
  destination := 255
  witness := ⟨#[0, 5, 4, 6, 1, 2, 3], #[0, 4, 5, 6, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 584 in the degree row witness data. -/
noncomputable def m584 : CheckedMaskMove where
  level := 5
  source := 786991
  destination := 2429
  witness := ⟨#[0, 3, 5, 6, 1, 2, 4], #[0, 4, 5, 1, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 585 in the degree row witness data. -/
noncomputable def m585 : CheckedMaskMove where
  level := 5
  source := 787007
  destination := 2431
  witness := ⟨#[0, 3, 5, 6, 1, 2, 4], #[0, 4, 5, 1, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 586 in the degree row witness data. -/
noncomputable def m586 : CheckedMaskMove where
  level := 5
  source := 787007
  destination := 2431
  witness := ⟨#[0, 4, 5, 6, 2, 1, 3], #[0, 5, 4, 6, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 587 in the degree row witness data. -/
noncomputable def m587 : CheckedMaskMove where
  level := 5
  source := 852031
  destination := 2431
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 588 in the degree row witness data. -/
noncomputable def m588 : CheckedMaskMove where
  level := 5
  source := 852031
  destination := 2431
  witness := ⟨#[0, 6, 5, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 589 in the degree row witness data. -/
noncomputable def m589 : CheckedMaskMove where
  level := 5
  source := 852527
  destination := 2942
  witness := ⟨#[0, 4, 6, 5, 2, 1, 3], #[0, 5, 4, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 590 in the degree row witness data. -/
noncomputable def m590 : CheckedMaskMove where
  level := 5
  source := 852543
  destination := 2943
  witness := ⟨#[0, 4, 6, 5, 2, 1, 3], #[0, 5, 4, 6, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 591 in the degree row witness data. -/
noncomputable def m591 : CheckedMaskMove where
  level := 5
  source := 917567
  destination := 2431
  witness := ⟨#[0, 5, 6, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 592 in the degree row witness data. -/
noncomputable def m592 : CheckedMaskMove where
  level := 5
  source := 917567
  destination := 2431
  witness := ⟨#[0, 5, 6, 4, 2, 3, 1], #[0, 6, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 593 in the degree row witness data. -/
noncomputable def m593 : CheckedMaskMove where
  level := 5
  source := 917567
  destination := 2431
  witness := ⟨#[0, 6, 5, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 594 in the degree row witness data. -/
noncomputable def m594 : CheckedMaskMove where
  level := 5
  source := 917567
  destination := 2431
  witness := ⟨#[0, 6, 5, 4, 2, 3, 1], #[0, 6, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 595 in the degree row witness data. -/
noncomputable def m595 : CheckedMaskMove where
  level := 5
  source := 918063
  destination := 6845
  witness := ⟨#[0, 4, 6, 5, 3, 2, 1], #[0, 6, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 596 in the degree row witness data. -/
noncomputable def m596 : CheckedMaskMove where
  level := 5
  source := 918079
  destination := 6847
  witness := ⟨#[0, 4, 6, 5, 3, 2, 1], #[0, 6, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 597 in the degree row witness data. -/
noncomputable def m597 : CheckedMaskMove where
  level := 5
  source := 918079
  destination := 6847
  witness := ⟨#[0, 5, 6, 4, 3, 1, 2], #[0, 5, 6, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 598 in the degree row witness data. -/
noncomputable def m598 : CheckedMaskMove where
  level := 5
  source := 983103
  destination := 6591
  witness := ⟨#[0, 5, 6, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 599 in the degree row witness data. -/
noncomputable def m599 : CheckedMaskMove where
  level := 5
  source := 983103
  destination := 6591
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 600 in the degree row witness data. -/
noncomputable def m600 : CheckedMaskMove where
  level := 5
  source := 983103
  destination := 6591
  witness := ⟨#[0, 6, 5, 1, 2, 3, 4], #[0, 3, 4, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 601 in the degree row witness data. -/
noncomputable def m601 : CheckedMaskMove where
  level := 5
  source := 983103
  destination := 6591
  witness := ⟨#[0, 6, 5, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 602 in the degree row witness data. -/
noncomputable def m602 : CheckedMaskMove where
  level := 5
  source := 983599
  destination := 7102
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 603 in the degree row witness data. -/
noncomputable def m603 : CheckedMaskMove where
  level := 5
  source := 983615
  destination := 7103
  witness := ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 604 in the degree row witness data. -/
noncomputable def m604 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 605 in the degree row witness data. -/
noncomputable def m605 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 606 in the degree row witness data. -/
noncomputable def m606 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 607 in the degree row witness data. -/
noncomputable def m607 : CheckedMaskMove where
  level := 4
  source := 91
  destination := 61
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 608 in the degree row witness data. -/
noncomputable def m608 : CheckedMaskMove where
  level := 4
  source := 271
  destination := 61
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 609 in the degree row witness data. -/
noncomputable def m609 : CheckedMaskMove where
  level := 4
  source := 287
  destination := 63
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 610 in the degree row witness data. -/
noncomputable def m610 : CheckedMaskMove where
  level := 4
  source := 331
  destination := 121
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 611 in the degree row witness data. -/
noncomputable def m611 : CheckedMaskMove where
  level := 4
  source := 331
  destination := 121
  witness := ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 612 in the degree row witness data. -/
noncomputable def m612 : CheckedMaskMove where
  level := 4
  source := 347
  destination := 123
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 613 in the degree row witness data. -/
noncomputable def m613 : CheckedMaskMove where
  level := 4
  source := 8283
  destination := 126
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 614 in the degree row witness data. -/
noncomputable def m614 : CheckedMaskMove where
  level := 4
  source := 8463
  destination := 126
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 615 in the degree row witness data. -/
noncomputable def m615 : CheckedMaskMove where
  level := 4
  source := 8479
  destination := 127
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 616 in the degree row witness data. -/
noncomputable def m616 : CheckedMaskMove where
  level := 4
  source := 8523
  destination := 633
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 617 in the degree row witness data. -/
noncomputable def m617 : CheckedMaskMove where
  level := 4
  source := 8523
  destination := 633
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 618 in the degree row witness data. -/
noncomputable def m618 : CheckedMaskMove where
  level := 4
  source := 8539
  destination := 635
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 619 in the degree row witness data. -/
noncomputable def m619 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 620 in the degree row witness data. -/
noncomputable def m620 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 621 in the degree row witness data. -/
noncomputable def m621 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 622 in the degree row witness data. -/
noncomputable def m622 : CheckedMaskMove where
  level := 4
  source := 16475
  destination := 663
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 623 in the degree row witness data. -/
noncomputable def m623 : CheckedMaskMove where
  level := 4
  source := 16475
  destination := 663
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 624 in the degree row witness data. -/
noncomputable def m624 : CheckedMaskMove where
  level := 4
  source := 16655
  destination := 126
  witness := ⟨#[0, 2, 5, 4, 3, 1], #[0, 5, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 625 in the degree row witness data. -/
noncomputable def m625 : CheckedMaskMove where
  level := 4
  source := 16671
  destination := 127
  witness := ⟨#[0, 2, 5, 4, 3, 1], #[0, 5, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 626 in the degree row witness data. -/
noncomputable def m626 : CheckedMaskMove where
  level := 4
  source := 16715
  destination := 693
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 627 in the degree row witness data. -/
noncomputable def m627 : CheckedMaskMove where
  level := 4
  source := 16715
  destination := 693
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 628 in the degree row witness data. -/
noncomputable def m628 : CheckedMaskMove where
  level := 4
  source := 16731
  destination := 695
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 629 in the degree row witness data. -/
noncomputable def m629 : CheckedMaskMove where
  level := 4
  source := 24667
  destination := 701
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 630 in the degree row witness data. -/
noncomputable def m630 : CheckedMaskMove where
  level := 4
  source := 24847
  destination := 254
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 631 in the degree row witness data. -/
noncomputable def m631 : CheckedMaskMove where
  level := 4
  source := 24863
  destination := 255
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 632 in the degree row witness data. -/
noncomputable def m632 : CheckedMaskMove where
  level := 4
  source := 24907
  destination := 762
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 633 in the degree row witness data. -/
noncomputable def m633 : CheckedMaskMove where
  level := 4
  source := 24923
  destination := 763
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 634 in the degree row witness data. -/
noncomputable def m634 : CheckedMaskMove where
  level := 5
  source := 63
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 635 in the degree row witness data. -/
noncomputable def m635 : CheckedMaskMove where
  level := 5
  source := 559
  destination := 125
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 636 in the degree row witness data. -/
noncomputable def m636 : CheckedMaskMove where
  level := 5
  source := 559
  destination := 125
  witness := ⟨#[0, 1, 5, 4, 6, 2, 3], #[0, 1, 5, 6, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 637 in the degree row witness data. -/
noncomputable def m637 : CheckedMaskMove where
  level := 5
  source := 575
  destination := 127
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 638 in the degree row witness data. -/
noncomputable def m638 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 639 in the degree row witness data. -/
noncomputable def m639 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 640 in the degree row witness data. -/
noncomputable def m640 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 641 in the degree row witness data. -/
noncomputable def m641 : CheckedMaskMove where
  level := 5
  source := 699
  destination := 251
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 642 in the degree row witness data. -/
noncomputable def m642 : CheckedMaskMove where
  level := 5
  source := 66095
  destination := 254
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 643 in the degree row witness data. -/
noncomputable def m643 : CheckedMaskMove where
  level := 5
  source := 66095
  destination := 254
  witness := ⟨#[0, 3, 5, 2, 6, 1, 4], #[0, 5, 3, 1, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 644 in the degree row witness data. -/
noncomputable def m644 : CheckedMaskMove where
  level := 5
  source := 66111
  destination := 255
  witness := ⟨#[0, 3, 4, 2, 5, 1, 6], #[0, 5, 3, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 645 in the degree row witness data. -/
noncomputable def m645 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 646 in the degree row witness data. -/
noncomputable def m646 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 647 in the degree row witness data. -/
noncomputable def m647 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 648 in the degree row witness data. -/
noncomputable def m648 : CheckedMaskMove where
  level := 5
  source := 66235
  destination := 2299
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 649 in the degree row witness data. -/
noncomputable def m649 : CheckedMaskMove where
  level := 5
  source := 131135
  destination := 127
  witness := ⟨#[0, 4, 5, 1, 6, 3, 2], #[0, 3, 6, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 650 in the degree row witness data. -/
noncomputable def m650 : CheckedMaskMove where
  level := 5
  source := 131755
  destination := 2421
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 651 in the degree row witness data. -/
noncomputable def m651 : CheckedMaskMove where
  level := 5
  source := 131771
  destination := 2429
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 652 in the degree row witness data. -/
noncomputable def m652 : CheckedMaskMove where
  level := 5
  source := 197291
  destination := 2554
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 653 in the degree row witness data. -/
noncomputable def m653 : CheckedMaskMove where
  level := 5
  source := 197307
  destination := 2558
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 654 in the degree row witness data. -/
noncomputable def m654 : CheckedMaskMove where
  level := 5
  source := 262207
  destination := 127
  witness := ⟨#[0, 4, 5, 3, 2, 1, 6], #[0, 5, 4, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 655 in the degree row witness data. -/
noncomputable def m655 : CheckedMaskMove where
  level := 5
  source := 262703
  destination := 254
  witness := ⟨#[0, 2, 5, 4, 3, 1, 6], #[0, 5, 1, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 656 in the degree row witness data. -/
noncomputable def m656 : CheckedMaskMove where
  level := 5
  source := 262703
  destination := 254
  witness := ⟨#[0, 2, 6, 5, 3, 1, 4], #[0, 5, 1, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 657 in the degree row witness data. -/
noncomputable def m657 : CheckedMaskMove where
  level := 5
  source := 262719
  destination := 255
  witness := ⟨#[0, 2, 5, 4, 3, 1, 6], #[0, 5, 1, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 658 in the degree row witness data. -/
noncomputable def m658 : CheckedMaskMove where
  level := 5
  source := 262827
  destination := 2421
  witness := ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 659 in the degree row witness data. -/
noncomputable def m659 : CheckedMaskMove where
  level := 5
  source := 262827
  destination := 2421
  witness := ⟨#[0, 1, 6, 4, 3, 2, 5], #[0, 1, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 660 in the degree row witness data. -/
noncomputable def m660 : CheckedMaskMove where
  level := 5
  source := 262843
  destination := 2423
  witness := ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 661 in the degree row witness data. -/
noncomputable def m661 : CheckedMaskMove where
  level := 5
  source := 328239
  destination := 510
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 662 in the degree row witness data. -/
noncomputable def m662 : CheckedMaskMove where
  level := 5
  source := 328239
  destination := 510
  witness := ⟨#[0, 3, 6, 2, 4, 1, 5], #[0, 5, 3, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 663 in the degree row witness data. -/
noncomputable def m663 : CheckedMaskMove where
  level := 5
  source := 328255
  destination := 511
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 664 in the degree row witness data. -/
noncomputable def m664 : CheckedMaskMove where
  level := 5
  source := 328363
  destination := 2554
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 665 in the degree row witness data. -/
noncomputable def m665 : CheckedMaskMove where
  level := 5
  source := 328363
  destination := 2554
  witness := ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 666 in the degree row witness data. -/
noncomputable def m666 : CheckedMaskMove where
  level := 5
  source := 328379
  destination := 2555
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 667 in the degree row witness data. -/
noncomputable def m667 : CheckedMaskMove where
  level := 5
  source := 393279
  destination := 2367
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 668 in the degree row witness data. -/
noncomputable def m668 : CheckedMaskMove where
  level := 5
  source := 393899
  destination := 6844
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 669 in the degree row witness data. -/
noncomputable def m669 : CheckedMaskMove where
  level := 5
  source := 393915
  destination := 6845
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 670 in the degree row witness data. -/
noncomputable def m670 : CheckedMaskMove where
  level := 5
  source := 459435
  destination := 6908
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 671 in the degree row witness data. -/
noncomputable def m671 : CheckedMaskMove where
  level := 5
  source := 459451
  destination := 6909
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 672 in the degree row witness data. -/
noncomputable def m672 : CheckedMaskMove where
  level := 5
  source := 524351
  destination := 127
  witness := ⟨#[0, 5, 6, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 673 in the degree row witness data. -/
noncomputable def m673 : CheckedMaskMove where
  level := 5
  source := 524847
  destination := 2359
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 674 in the degree row witness data. -/
noncomputable def m674 : CheckedMaskMove where
  level := 5
  source := 524847
  destination := 2359
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 675 in the degree row witness data. -/
noncomputable def m675 : CheckedMaskMove where
  level := 5
  source := 524863
  destination := 2367
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 676 in the degree row witness data. -/
noncomputable def m676 : CheckedMaskMove where
  level := 5
  source := 524971
  destination := 2545
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 677 in the degree row witness data. -/
noncomputable def m677 : CheckedMaskMove where
  level := 5
  source := 524971
  destination := 2545
  witness := ⟨#[1, 0, 4, 5, 3, 6, 2], #[1, 0, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 678 in the degree row witness data. -/
noncomputable def m678 : CheckedMaskMove where
  level := 5
  source := 524971
  destination := 2545
  witness := ⟨#[1, 0, 4, 6, 2, 5, 3], #[1, 0, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 679 in the degree row witness data. -/
noncomputable def m679 : CheckedMaskMove where
  level := 5
  source := 524987
  destination := 2863
  witness := ⟨#[0, 1, 6, 5, 2, 4, 3], #[0, 1, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 680 in the degree row witness data. -/
noncomputable def m680 : CheckedMaskMove where
  level := 5
  source := 589887
  destination := 2367
  witness := ⟨#[0, 5, 6, 1, 2, 4, 3], #[0, 3, 4, 6, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 681 in the degree row witness data. -/
noncomputable def m681 : CheckedMaskMove where
  level := 5
  source := 590383
  destination := 2878
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 682 in the degree row witness data. -/
noncomputable def m682 : CheckedMaskMove where
  level := 5
  source := 590383
  destination := 2878
  witness := ⟨#[0, 5, 6, 4, 3, 1, 2], #[0, 5, 6, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 683 in the degree row witness data. -/
noncomputable def m683 : CheckedMaskMove where
  level := 5
  source := 590399
  destination := 2879
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 684 in the degree row witness data. -/
noncomputable def m684 : CheckedMaskMove where
  level := 5
  source := 590507
  destination := 39475
  witness := ⟨#[0, 2, 6, 3, 1, 4, 5], #[0, 4, 1, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 685 in the degree row witness data. -/
noncomputable def m685 : CheckedMaskMove where
  level := 5
  source := 590507
  destination := 39475
  witness := ⟨#[0, 2, 6, 3, 5, 4, 1], #[0, 6, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 686 in the degree row witness data. -/
noncomputable def m686 : CheckedMaskMove where
  level := 5
  source := 590507
  destination := 39475
  witness := ⟨#[0, 2, 6, 4, 1, 3, 5], #[0, 4, 1, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 687 in the degree row witness data. -/
noncomputable def m687 : CheckedMaskMove where
  level := 5
  source := 590523
  destination := 39479
  witness := ⟨#[0, 2, 6, 4, 1, 3, 5], #[0, 4, 1, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 688 in the degree row witness data. -/
noncomputable def m688 : CheckedMaskMove where
  level := 5
  source := 655423
  destination := 255
  witness := ⟨#[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 689 in the degree row witness data. -/
noncomputable def m689 : CheckedMaskMove where
  level := 5
  source := 656043
  destination := 6827
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 690 in the degree row witness data. -/
noncomputable def m690 : CheckedMaskMove where
  level := 5
  source := 656059
  destination := 6843
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 691 in the degree row witness data. -/
noncomputable def m691 : CheckedMaskMove where
  level := 5
  source := 721579
  destination := 39541
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 692 in the degree row witness data. -/
noncomputable def m692 : CheckedMaskMove where
  level := 5
  source := 721595
  destination := 39549
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 693 in the degree row witness data. -/
noncomputable def m693 : CheckedMaskMove where
  level := 5
  source := 786495
  destination := 255
  witness := ⟨#[0, 5, 6, 4, 1, 2, 3], #[0, 4, 5, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 694 in the degree row witness data. -/
noncomputable def m694 : CheckedMaskMove where
  level := 5
  source := 786991
  destination := 2429
  witness := ⟨#[0, 3, 6, 5, 1, 2, 4], #[0, 4, 5, 1, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 695 in the degree row witness data. -/
noncomputable def m695 : CheckedMaskMove where
  level := 5
  source := 787007
  destination := 2431
  witness := ⟨#[0, 3, 6, 5, 1, 2, 4], #[0, 4, 5, 1, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 696 in the degree row witness data. -/
noncomputable def m696 : CheckedMaskMove where
  level := 5
  source := 787115
  destination := 6827
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 697 in the degree row witness data. -/
noncomputable def m697 : CheckedMaskMove where
  level := 5
  source := 787131
  destination := 6831
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 698 in the degree row witness data. -/
noncomputable def m698 : CheckedMaskMove where
  level := 5
  source := 852527
  destination := 2942
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 699 in the degree row witness data. -/
noncomputable def m699 : CheckedMaskMove where
  level := 5
  source := 852543
  destination := 2943
  witness := ⟨#[0, 5, 6, 4, 2, 1, 3], #[0, 5, 4, 6, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 700 in the degree row witness data. -/
noncomputable def m700 : CheckedMaskMove where
  level := 5
  source := 852651
  destination := 39541
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 701 in the degree row witness data. -/
noncomputable def m701 : CheckedMaskMove where
  level := 5
  source := 852667
  destination := 39543
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 702 in the degree row witness data. -/
noncomputable def m702 : CheckedMaskMove where
  level := 5
  source := 918187
  destination := 43815
  witness := ⟨#[0, 1, 6, 4, 2, 5, 3], #[0, 1, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 703 in the degree row witness data. -/
noncomputable def m703 : CheckedMaskMove where
  level := 5
  source := 918187
  destination := 43815
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 704 in the degree row witness data. -/
noncomputable def m704 : CheckedMaskMove where
  level := 5
  source := 918203
  destination := 43823
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 705 in the degree row witness data. -/
noncomputable def m705 : CheckedMaskMove where
  level := 5
  source := 983723
  destination := 43900
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 706 in the degree row witness data. -/
noncomputable def m706 : CheckedMaskMove where
  level := 5
  source := 983739
  destination := 43901
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 707 in the degree row witness data. -/
noncomputable def m707 : CheckedMaskMove where
  level := 4
  source := 91
  destination := 61
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 708 in the degree row witness data. -/
noncomputable def m708 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 709 in the degree row witness data. -/
noncomputable def m709 : CheckedMaskMove where
  level := 4
  source := 331
  destination := 121
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 710 in the degree row witness data. -/
noncomputable def m710 : CheckedMaskMove where
  level := 4
  source := 347
  destination := 123
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 711 in the degree row witness data. -/
noncomputable def m711 : CheckedMaskMove where
  level := 4
  source := 351
  destination := 127
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 712 in the degree row witness data. -/
noncomputable def m712 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 713 in the degree row witness data. -/
noncomputable def m713 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 714 in the degree row witness data. -/
noncomputable def m714 : CheckedMaskMove where
  level := 4
  source := 8523
  destination := 633
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 715 in the degree row witness data. -/
noncomputable def m715 : CheckedMaskMove where
  level := 4
  source := 8539
  destination := 635
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 716 in the degree row witness data. -/
noncomputable def m716 : CheckedMaskMove where
  level := 4
  source := 8543
  destination := 639
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 717 in the degree row witness data. -/
noncomputable def m717 : CheckedMaskMove where
  level := 4
  source := 16735
  destination := 703
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 718 in the degree row witness data. -/
noncomputable def m718 : CheckedMaskMove where
  level := 4
  source := 24927
  destination := 767
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 719 in the degree row witness data. -/
noncomputable def m719 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 720 in the degree row witness data. -/
noncomputable def m720 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 721 in the degree row witness data. -/
noncomputable def m721 : CheckedMaskMove where
  level := 5
  source := 683
  destination := 249
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 722 in the degree row witness data. -/
noncomputable def m722 : CheckedMaskMove where
  level := 5
  source := 699
  destination := 251
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 723 in the degree row witness data. -/
noncomputable def m723 : CheckedMaskMove where
  level := 5
  source := 703
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 724 in the degree row witness data. -/
noncomputable def m724 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 725 in the degree row witness data. -/
noncomputable def m725 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 726 in the degree row witness data. -/
noncomputable def m726 : CheckedMaskMove where
  level := 5
  source := 66219
  destination := 2297
  witness := ⟨#[0, 1, 6, 2, 5, 3, 4], #[0, 1, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 727 in the degree row witness data. -/
noncomputable def m727 : CheckedMaskMove where
  level := 5
  source := 66235
  destination := 2299
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 728 in the degree row witness data. -/
noncomputable def m728 : CheckedMaskMove where
  level := 5
  source := 66239
  destination := 2303
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 729 in the degree row witness data. -/
noncomputable def m729 : CheckedMaskMove where
  level := 5
  source := 131755
  destination := 2421
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 730 in the degree row witness data. -/
noncomputable def m730 : CheckedMaskMove where
  level := 5
  source := 131771
  destination := 2429
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 731 in the degree row witness data. -/
noncomputable def m731 : CheckedMaskMove where
  level := 5
  source := 131775
  destination := 2431
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 732 in the degree row witness data. -/
noncomputable def m732 : CheckedMaskMove where
  level := 5
  source := 197291
  destination := 2554
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 733 in the degree row witness data. -/
noncomputable def m733 : CheckedMaskMove where
  level := 5
  source := 197307
  destination := 2558
  witness := ⟨#[0, 2, 6, 1, 5, 3, 4], #[0, 3, 1, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 734 in the degree row witness data. -/
noncomputable def m734 : CheckedMaskMove where
  level := 5
  source := 197311
  destination := 2559
  witness := ⟨#[0, 2, 5, 1, 6, 3, 4], #[0, 3, 1, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 735 in the degree row witness data. -/
noncomputable def m735 : CheckedMaskMove where
  level := 5
  source := 262847
  destination := 2431
  witness := ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 736 in the degree row witness data. -/
noncomputable def m736 : CheckedMaskMove where
  level := 5
  source := 328383
  destination := 2559
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 737 in the degree row witness data. -/
noncomputable def m737 : CheckedMaskMove where
  level := 5
  source := 393899
  destination := 6844
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 738 in the degree row witness data. -/
noncomputable def m738 : CheckedMaskMove where
  level := 5
  source := 393919
  destination := 6847
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 739 in the degree row witness data. -/
noncomputable def m739 : CheckedMaskMove where
  level := 5
  source := 459435
  destination := 6908
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 740 in the degree row witness data. -/
noncomputable def m740 : CheckedMaskMove where
  level := 5
  source := 459455
  destination := 6911
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 741 in the degree row witness data. -/
noncomputable def m741 : CheckedMaskMove where
  level := 5
  source := 524991
  destination := 2879
  witness := ⟨#[0, 1, 6, 4, 2, 5, 3], #[0, 1, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 742 in the degree row witness data. -/
noncomputable def m742 : CheckedMaskMove where
  level := 5
  source := 590527
  destination := 39487
  witness := ⟨#[0, 2, 6, 3, 1, 4, 5], #[0, 4, 1, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 743 in the degree row witness data. -/
noncomputable def m743 : CheckedMaskMove where
  level := 5
  source := 656063
  destination := 6847
  witness := ⟨#[0, 1, 6, 3, 4, 5, 2], #[0, 1, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 744 in the degree row witness data. -/
noncomputable def m744 : CheckedMaskMove where
  level := 5
  source := 721599
  destination := 39551
  witness := ⟨#[0, 3, 6, 2, 5, 4, 1], #[0, 6, 3, 1, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 745 in the degree row witness data. -/
noncomputable def m745 : CheckedMaskMove where
  level := 5
  source := 787135
  destination := 6847
  witness := ⟨#[0, 1, 6, 5, 2, 3, 4], #[0, 1, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 746 in the degree row witness data. -/
noncomputable def m746 : CheckedMaskMove where
  level := 5
  source := 852671
  destination := 39551
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 747 in the degree row witness data. -/
noncomputable def m747 : CheckedMaskMove where
  level := 5
  source := 918207
  destination := 43839
  witness := ⟨#[0, 1, 6, 4, 2, 5, 3], #[0, 1, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 748 in the degree row witness data. -/
noncomputable def m748 : CheckedMaskMove where
  level := 5
  source := 983723
  destination := 43900
  witness := ⟨#[0, 5, 6, 1, 3, 2, 4], #[0, 3, 5, 4, 6, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 749 in the degree row witness data. -/
noncomputable def m749 : CheckedMaskMove where
  level := 5
  source := 983743
  destination := 43903
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 750 in the degree row witness data. -/
noncomputable def m750 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 751 in the degree row witness data. -/
noncomputable def m751 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 752 in the degree row witness data. -/
noncomputable def m752 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 753 in the degree row witness data. -/
noncomputable def m753 : CheckedMaskMove where
  level := 4
  source := 159
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 754 in the degree row witness data. -/
noncomputable def m754 : CheckedMaskMove where
  level := 4
  source := 391
  destination := 121
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 755 in the degree row witness data. -/
noncomputable def m755 : CheckedMaskMove where
  level := 4
  source := 391
  destination := 121
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 756 in the degree row witness data. -/
noncomputable def m756 : CheckedMaskMove where
  level := 4
  source := 391
  destination := 121
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 757 in the degree row witness data. -/
noncomputable def m757 : CheckedMaskMove where
  level := 4
  source := 399
  destination := 123
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 758 in the degree row witness data. -/
noncomputable def m758 : CheckedMaskMove where
  level := 4
  source := 399
  destination := 123
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 759 in the degree row witness data. -/
noncomputable def m759 : CheckedMaskMove where
  level := 4
  source := 4255
  destination := 127
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 760 in the degree row witness data. -/
noncomputable def m760 : CheckedMaskMove where
  level := 4
  source := 4255
  destination := 127
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 761 in the degree row witness data. -/
noncomputable def m761 : CheckedMaskMove where
  level := 4
  source := 4487
  destination := 693
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 762 in the degree row witness data. -/
noncomputable def m762 : CheckedMaskMove where
  level := 4
  source := 4487
  destination := 693
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 763 in the degree row witness data. -/
noncomputable def m763 : CheckedMaskMove where
  level := 4
  source := 4495
  destination := 695
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 764 in the degree row witness data. -/
noncomputable def m764 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 765 in the degree row witness data. -/
noncomputable def m765 : CheckedMaskMove where
  level := 4
  source := 8351
  destination := 671
  witness := ⟨#[0, 2, 5, 4, 3, 1], #[0, 5, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 766 in the degree row witness data. -/
noncomputable def m766 : CheckedMaskMove where
  level := 4
  source := 8583
  destination := 693
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 767 in the degree row witness data. -/
noncomputable def m767 : CheckedMaskMove where
  level := 4
  source := 8583
  destination := 693
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 768 in the degree row witness data. -/
noncomputable def m768 : CheckedMaskMove where
  level := 4
  source := 8591
  destination := 701
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 769 in the degree row witness data. -/
noncomputable def m769 : CheckedMaskMove where
  level := 4
  source := 12679
  destination := 954
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 770 in the degree row witness data. -/
noncomputable def m770 : CheckedMaskMove where
  level := 4
  source := 12679
  destination := 954
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 771 in the degree row witness data. -/
noncomputable def m771 : CheckedMaskMove where
  level := 4
  source := 12687
  destination := 1751
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 772 in the degree row witness data. -/
noncomputable def m772 : CheckedMaskMove where
  level := 4
  source := 12687
  destination := 1751
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 773 in the degree row witness data. -/
noncomputable def m773 : CheckedMaskMove where
  level := 3
  source := 623
  destination := 191
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 774 in the degree row witness data. -/
noncomputable def m774 : CheckedMaskMove where
  level := 4
  source := 219
  destination := 123
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 775 in the degree row witness data. -/
noncomputable def m775 : CheckedMaskMove where
  level := 4
  source := 223
  destination := 127
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 776 in the degree row witness data. -/
noncomputable def m776 : CheckedMaskMove where
  level := 4
  source := 223
  destination := 127
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 777 in the degree row witness data. -/
noncomputable def m777 : CheckedMaskMove where
  level := 4
  source := 451
  destination := 61
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 778 in the degree row witness data. -/
noncomputable def m778 : CheckedMaskMove where
  level := 4
  source := 451
  destination := 61
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 779 in the degree row witness data. -/
noncomputable def m779 : CheckedMaskMove where
  level := 4
  source := 455
  destination := 123
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 780 in the degree row witness data. -/
noncomputable def m780 : CheckedMaskMove where
  level := 4
  source := 459
  destination := 123
  witness := ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 781 in the degree row witness data. -/
noncomputable def m781 : CheckedMaskMove where
  level := 4
  source := 459
  destination := 123
  witness := ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 782 in the degree row witness data. -/
noncomputable def m782 : CheckedMaskMove where
  level := 4
  source := 463
  destination := 247
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 783 in the degree row witness data. -/
noncomputable def m783 : CheckedMaskMove where
  level := 4
  source := 463
  destination := 247
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 784 in the degree row witness data. -/
noncomputable def m784 : CheckedMaskMove where
  level := 4
  source := 463
  destination := 247
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 785 in the degree row witness data. -/
noncomputable def m785 : CheckedMaskMove where
  level := 4
  source := 463
  destination := 247
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 786 in the degree row witness data. -/
noncomputable def m786 : CheckedMaskMove where
  level := 4
  source := 4315
  destination := 635
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 787 in the degree row witness data. -/
noncomputable def m787 : CheckedMaskMove where
  level := 4
  source := 4315
  destination := 635
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 788 in the degree row witness data. -/
noncomputable def m788 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 789 in the degree row witness data. -/
noncomputable def m789 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 790 in the degree row witness data. -/
noncomputable def m790 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 791 in the degree row witness data. -/
noncomputable def m791 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 792 in the degree row witness data. -/
noncomputable def m792 : CheckedMaskMove where
  level := 4
  source := 4319
  destination := 639
  witness := ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 793 in the degree row witness data. -/
noncomputable def m793 : CheckedMaskMove where
  level := 4
  source := 4547
  destination := 663
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 794 in the degree row witness data. -/
noncomputable def m794 : CheckedMaskMove where
  level := 4
  source := 4547
  destination := 663
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 795 in the degree row witness data. -/
noncomputable def m795 : CheckedMaskMove where
  level := 4
  source := 4551
  destination := 695
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 796 in the degree row witness data. -/
noncomputable def m796 : CheckedMaskMove where
  level := 4
  source := 4555
  destination := 695
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 797 in the degree row witness data. -/
noncomputable def m797 : CheckedMaskMove where
  level := 4
  source := 4559
  destination := 759
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 798 in the degree row witness data. -/
noncomputable def m798 : CheckedMaskMove where
  level := 4
  source := 4559
  destination := 759
  witness := ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 799 in the degree row witness data. -/
noncomputable def m799 : CheckedMaskMove where
  level := 4
  source := 4559
  destination := 759
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
