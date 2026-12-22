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

/- ENReplay.RowMoves000325.P026 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 10400 in the degree row witness data. -/
noncomputable def m10400 : CheckedMaskMove where
  level := 4
  source := 24997
  destination := 701
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10401 in the degree row witness data. -/
noncomputable def m10401 : CheckedMaskMove where
  level := 4
  source := 25013
  destination := 763
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10402 in the degree row witness data. -/
noncomputable def m10402 : CheckedMaskMove where
  level := 4
  source := 26789
  destination := 956
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10403 in the degree row witness data. -/
noncomputable def m10403 : CheckedMaskMove where
  level := 4
  source := 26789
  destination := 956
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10404 in the degree row witness data. -/
noncomputable def m10404 : CheckedMaskMove where
  level := 4
  source := 26805
  destination := 958
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10405 in the degree row witness data. -/
noncomputable def m10405 : CheckedMaskMove where
  level := 4
  source := 27045
  destination := 957
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10406 in the degree row witness data. -/
noncomputable def m10406 : CheckedMaskMove where
  level := 4
  source := 27045
  destination := 957
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10407 in the degree row witness data. -/
noncomputable def m10407 : CheckedMaskMove where
  level := 4
  source := 27061
  destination := 959
  witness := ⟨#[2, 1, 4, 3, 5, 0], #[5, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10408 in the degree row witness data. -/
noncomputable def m10408 : CheckedMaskMove where
  level := 4
  source := 421
  destination := 61
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10409 in the degree row witness data. -/
noncomputable def m10409 : CheckedMaskMove where
  level := 4
  source := 437
  destination := 123
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10410 in the degree row witness data. -/
noncomputable def m10410 : CheckedMaskMove where
  level := 4
  source := 445
  destination := 247
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10411 in the degree row witness data. -/
noncomputable def m10411 : CheckedMaskMove where
  level := 4
  source := 445
  destination := 247
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10412 in the degree row witness data. -/
noncomputable def m10412 : CheckedMaskMove where
  level := 4
  source := 445
  destination := 247
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10413 in the degree row witness data. -/
noncomputable def m10413 : CheckedMaskMove where
  level := 4
  source := 445
  destination := 247
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10414 in the degree row witness data. -/
noncomputable def m10414 : CheckedMaskMove where
  level := 4
  source := 2221
  destination := 694
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10415 in the degree row witness data. -/
noncomputable def m10415 : CheckedMaskMove where
  level := 4
  source := 2237
  destination := 701
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10416 in the degree row witness data. -/
noncomputable def m10416 : CheckedMaskMove where
  level := 4
  source := 2477
  destination := 761
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10417 in the degree row witness data. -/
noncomputable def m10417 : CheckedMaskMove where
  level := 4
  source := 2477
  destination := 761
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10418 in the degree row witness data. -/
noncomputable def m10418 : CheckedMaskMove where
  level := 4
  source := 2493
  destination := 763
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10419 in the degree row witness data. -/
noncomputable def m10419 : CheckedMaskMove where
  level := 4
  source := 3109
  destination := 122
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10420 in the degree row witness data. -/
noncomputable def m10420 : CheckedMaskMove where
  level := 4
  source := 3109
  destination := 122
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10421 in the degree row witness data. -/
noncomputable def m10421 : CheckedMaskMove where
  level := 4
  source := 3125
  destination := 246
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10422 in the degree row witness data. -/
noncomputable def m10422 : CheckedMaskMove where
  level := 4
  source := 3125
  destination := 246
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10423 in the degree row witness data. -/
noncomputable def m10423 : CheckedMaskMove where
  level := 4
  source := 3125
  destination := 246
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10424 in the degree row witness data. -/
noncomputable def m10424 : CheckedMaskMove where
  level := 4
  source := 3365
  destination := 694
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10425 in the degree row witness data. -/
noncomputable def m10425 : CheckedMaskMove where
  level := 4
  source := 3381
  destination := 758
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10426 in the degree row witness data. -/
noncomputable def m10426 : CheckedMaskMove where
  level := 4
  source := 3381
  destination := 758
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10427 in the degree row witness data. -/
noncomputable def m10427 : CheckedMaskMove where
  level := 4
  source := 3381
  destination := 758
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10428 in the degree row witness data. -/
noncomputable def m10428 : CheckedMaskMove where
  level := 4
  source := 8357
  destination := 122
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10429 in the degree row witness data. -/
noncomputable def m10429 : CheckedMaskMove where
  level := 4
  source := 8365
  destination := 694
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10430 in the degree row witness data. -/
noncomputable def m10430 : CheckedMaskMove where
  level := 4
  source := 8373
  destination := 633
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10431 in the degree row witness data. -/
noncomputable def m10431 : CheckedMaskMove where
  level := 4
  source := 8373
  destination := 633
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10432 in the degree row witness data. -/
noncomputable def m10432 : CheckedMaskMove where
  level := 4
  source := 8381
  destination := 761
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10433 in the degree row witness data. -/
noncomputable def m10433 : CheckedMaskMove where
  level := 4
  source := 8381
  destination := 761
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10434 in the degree row witness data. -/
noncomputable def m10434 : CheckedMaskMove where
  level := 4
  source := 8613
  destination := 126
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10435 in the degree row witness data. -/
noncomputable def m10435 : CheckedMaskMove where
  level := 4
  source := 8613
  destination := 126
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10436 in the degree row witness data. -/
noncomputable def m10436 : CheckedMaskMove where
  level := 4
  source := 8621
  destination := 701
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10437 in the degree row witness data. -/
noncomputable def m10437 : CheckedMaskMove where
  level := 4
  source := 8629
  destination := 635
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10438 in the degree row witness data. -/
noncomputable def m10438 : CheckedMaskMove where
  level := 4
  source := 8629
  destination := 635
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10439 in the degree row witness data. -/
noncomputable def m10439 : CheckedMaskMove where
  level := 4
  source := 8637
  destination := 763
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10440 in the degree row witness data. -/
noncomputable def m10440 : CheckedMaskMove where
  level := 4
  source := 9253
  destination := 692
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10441 in the degree row witness data. -/
noncomputable def m10441 : CheckedMaskMove where
  level := 4
  source := 9253
  destination := 692
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10442 in the degree row witness data. -/
noncomputable def m10442 : CheckedMaskMove where
  level := 4
  source := 9269
  destination := 760
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10443 in the degree row witness data. -/
noncomputable def m10443 : CheckedMaskMove where
  level := 4
  source := 9269
  destination := 760
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10444 in the degree row witness data. -/
noncomputable def m10444 : CheckedMaskMove where
  level := 4
  source := 9509
  destination := 922
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10445 in the degree row witness data. -/
noncomputable def m10445 : CheckedMaskMove where
  level := 4
  source := 9509
  destination := 922
  witness := ⟨#[5, 0, 2, 1, 3, 4], #[1, 3, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10446 in the degree row witness data. -/
noncomputable def m10446 : CheckedMaskMove where
  level := 4
  source := 9525
  destination := 1780
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10447 in the degree row witness data. -/
noncomputable def m10447 : CheckedMaskMove where
  level := 4
  source := 9525
  destination := 1780
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10448 in the degree row witness data. -/
noncomputable def m10448 : CheckedMaskMove where
  level := 4
  source := 10413
  destination := 1881
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10449 in the degree row witness data. -/
noncomputable def m10449 : CheckedMaskMove where
  level := 4
  source := 10413
  destination := 1881
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10450 in the degree row witness data. -/
noncomputable def m10450 : CheckedMaskMove where
  level := 4
  source := 10429
  destination := 1883
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10451 in the degree row witness data. -/
noncomputable def m10451 : CheckedMaskMove where
  level := 4
  source := 10429
  destination := 1883
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10452 in the degree row witness data. -/
noncomputable def m10452 : CheckedMaskMove where
  level := 4
  source := 10669
  destination := 1883
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10453 in the degree row witness data. -/
noncomputable def m10453 : CheckedMaskMove where
  level := 4
  source := 10669
  destination := 1883
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10454 in the degree row witness data. -/
noncomputable def m10454 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10455 in the degree row witness data. -/
noncomputable def m10455 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10456 in the degree row witness data. -/
noncomputable def m10456 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10457 in the degree row witness data. -/
noncomputable def m10457 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10458 in the degree row witness data. -/
noncomputable def m10458 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10459 in the degree row witness data. -/
noncomputable def m10459 : CheckedMaskMove where
  level := 4
  source := 10685
  destination := 1915
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10460 in the degree row witness data. -/
noncomputable def m10460 : CheckedMaskMove where
  level := 4
  source := 11301
  destination := 700
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10461 in the degree row witness data. -/
noncomputable def m10461 : CheckedMaskMove where
  level := 4
  source := 11301
  destination := 700
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10462 in the degree row witness data. -/
noncomputable def m10462 : CheckedMaskMove where
  level := 4
  source := 11317
  destination := 762
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10463 in the degree row witness data. -/
noncomputable def m10463 : CheckedMaskMove where
  level := 4
  source := 11557
  destination := 1749
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10464 in the degree row witness data. -/
noncomputable def m10464 : CheckedMaskMove where
  level := 4
  source := 11557
  destination := 1749
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10465 in the degree row witness data. -/
noncomputable def m10465 : CheckedMaskMove where
  level := 4
  source := 11573
  destination := 1781
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10466 in the degree row witness data. -/
noncomputable def m10466 : CheckedMaskMove where
  level := 4
  source := 16829
  destination := 759
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10467 in the degree row witness data. -/
noncomputable def m10467 : CheckedMaskMove where
  level := 4
  source := 16829
  destination := 759
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10468 in the degree row witness data. -/
noncomputable def m10468 : CheckedMaskMove where
  level := 4
  source := 16829
  destination := 759
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10469 in the degree row witness data. -/
noncomputable def m10469 : CheckedMaskMove where
  level := 4
  source := 16829
  destination := 759
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10470 in the degree row witness data. -/
noncomputable def m10470 : CheckedMaskMove where
  level := 4
  source := 18597
  destination := 922
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10471 in the degree row witness data. -/
noncomputable def m10471 : CheckedMaskMove where
  level := 4
  source := 18605
  destination := 1749
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10472 in the degree row witness data. -/
noncomputable def m10472 : CheckedMaskMove where
  level := 4
  source := 18605
  destination := 1749
  witness := ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10473 in the degree row witness data. -/
noncomputable def m10473 : CheckedMaskMove where
  level := 4
  source := 18613
  destination := 954
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10474 in the degree row witness data. -/
noncomputable def m10474 : CheckedMaskMove where
  level := 4
  source := 18613
  destination := 954
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10475 in the degree row witness data. -/
noncomputable def m10475 : CheckedMaskMove where
  level := 4
  source := 18621
  destination := 1751
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10476 in the degree row witness data. -/
noncomputable def m10476 : CheckedMaskMove where
  level := 4
  source := 18621
  destination := 1751
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10477 in the degree row witness data. -/
noncomputable def m10477 : CheckedMaskMove where
  level := 4
  source := 18853
  destination := 923
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10478 in the degree row witness data. -/
noncomputable def m10478 : CheckedMaskMove where
  level := 4
  source := 18861
  destination := 1781
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10479 in the degree row witness data. -/
noncomputable def m10479 : CheckedMaskMove where
  level := 4
  source := 18869
  destination := 955
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10480 in the degree row witness data. -/
noncomputable def m10480 : CheckedMaskMove where
  level := 4
  source := 18869
  destination := 955
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10481 in the degree row witness data. -/
noncomputable def m10481 : CheckedMaskMove where
  level := 4
  source := 18877
  destination := 1783
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10482 in the degree row witness data. -/
noncomputable def m10482 : CheckedMaskMove where
  level := 4
  source := 18877
  destination := 1783
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10483 in the degree row witness data. -/
noncomputable def m10483 : CheckedMaskMove where
  level := 4
  source := 19493
  destination := 760
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10484 in the degree row witness data. -/
noncomputable def m10484 : CheckedMaskMove where
  level := 4
  source := 19493
  destination := 760
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10485 in the degree row witness data. -/
noncomputable def m10485 : CheckedMaskMove where
  level := 4
  source := 19509
  destination := 762
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10486 in the degree row witness data. -/
noncomputable def m10486 : CheckedMaskMove where
  level := 4
  source := 19749
  destination := 1780
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10487 in the degree row witness data. -/
noncomputable def m10487 : CheckedMaskMove where
  level := 4
  source := 19749
  destination := 1780
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10488 in the degree row witness data. -/
noncomputable def m10488 : CheckedMaskMove where
  level := 4
  source := 19765
  destination := 1781
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10489 in the degree row witness data. -/
noncomputable def m10489 : CheckedMaskMove where
  level := 4
  source := 24749
  destination := 1749
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10490 in the degree row witness data. -/
noncomputable def m10490 : CheckedMaskMove where
  level := 4
  source := 24749
  destination := 1749
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10491 in the degree row witness data. -/
noncomputable def m10491 : CheckedMaskMove where
  level := 4
  source := 24765
  destination := 1781
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10492 in the degree row witness data. -/
noncomputable def m10492 : CheckedMaskMove where
  level := 4
  source := 25005
  destination := 1751
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10493 in the degree row witness data. -/
noncomputable def m10493 : CheckedMaskMove where
  level := 4
  source := 25005
  destination := 1751
  witness := ⟨#[2, 0, 5, 4, 3, 1], #[1, 5, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10494 in the degree row witness data. -/
noncomputable def m10494 : CheckedMaskMove where
  level := 4
  source := 25021
  destination := 1783
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10495 in the degree row witness data. -/
noncomputable def m10495 : CheckedMaskMove where
  level := 4
  source := 25021
  destination := 1783
  witness := ⟨#[2, 0, 5, 4, 3, 1], #[1, 5, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10496 in the degree row witness data. -/
noncomputable def m10496 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10497 in the degree row witness data. -/
noncomputable def m10497 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10498 in the degree row witness data. -/
noncomputable def m10498 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10499 in the degree row witness data. -/
noncomputable def m10499 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10500 in the degree row witness data. -/
noncomputable def m10500 : CheckedMaskMove where
  level := 4
  source := 25653
  destination := 1881
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10501 in the degree row witness data. -/
noncomputable def m10501 : CheckedMaskMove where
  level := 4
  source := 25893
  destination := 1884
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10502 in the degree row witness data. -/
noncomputable def m10502 : CheckedMaskMove where
  level := 4
  source := 25893
  destination := 1884
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10503 in the degree row witness data. -/
noncomputable def m10503 : CheckedMaskMove where
  level := 4
  source := 25909
  destination := 1885
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10504 in the degree row witness data. -/
noncomputable def m10504 : CheckedMaskMove where
  level := 4
  source := 26789
  destination := 956
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10505 in the degree row witness data. -/
noncomputable def m10505 : CheckedMaskMove where
  level := 4
  source := 26789
  destination := 956
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10506 in the degree row witness data. -/
noncomputable def m10506 : CheckedMaskMove where
  level := 4
  source := 26797
  destination := 1916
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10507 in the degree row witness data. -/
noncomputable def m10507 : CheckedMaskMove where
  level := 4
  source := 26797
  destination := 1916
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10508 in the degree row witness data. -/
noncomputable def m10508 : CheckedMaskMove where
  level := 4
  source := 26805
  destination := 958
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10509 in the degree row witness data. -/
noncomputable def m10509 : CheckedMaskMove where
  level := 4
  source := 26813
  destination := 1917
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10510 in the degree row witness data. -/
noncomputable def m10510 : CheckedMaskMove where
  level := 4
  source := 27045
  destination := 957
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10511 in the degree row witness data. -/
noncomputable def m10511 : CheckedMaskMove where
  level := 4
  source := 27045
  destination := 957
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10512 in the degree row witness data. -/
noncomputable def m10512 : CheckedMaskMove where
  level := 4
  source := 27053
  destination := 1917
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10513 in the degree row witness data. -/
noncomputable def m10513 : CheckedMaskMove where
  level := 4
  source := 27061
  destination := 959
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10514 in the degree row witness data. -/
noncomputable def m10514 : CheckedMaskMove where
  level := 4
  source := 27069
  destination := 1919
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10515 in the degree row witness data. -/
noncomputable def m10515 : CheckedMaskMove where
  level := 4
  source := 27069
  destination := 1919
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10516 in the degree row witness data. -/
noncomputable def m10516 : CheckedMaskMove where
  level := 4
  source := 27685
  destination := 1881
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10517 in the degree row witness data. -/
noncomputable def m10517 : CheckedMaskMove where
  level := 4
  source := 27685
  destination := 1881
  witness := ⟨#[2, 4, 0, 3, 5, 1], #[2, 5, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10518 in the degree row witness data. -/
noncomputable def m10518 : CheckedMaskMove where
  level := 4
  source := 27701
  destination := 1883
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10519 in the degree row witness data. -/
noncomputable def m10519 : CheckedMaskMove where
  level := 4
  source := 27701
  destination := 1883
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10520 in the degree row witness data. -/
noncomputable def m10520 : CheckedMaskMove where
  level := 4
  source := 27941
  destination := 1885
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10521 in the degree row witness data. -/
noncomputable def m10521 : CheckedMaskMove where
  level := 4
  source := 27957
  destination := 1887
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10522 in the degree row witness data. -/
noncomputable def m10522 : CheckedMaskMove where
  level := 4
  source := 27957
  destination := 1887
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10523 in the degree row witness data. -/
noncomputable def m10523 : CheckedMaskMove where
  level := 4
  source := 3125
  destination := 246
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10524 in the degree row witness data. -/
noncomputable def m10524 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10525 in the degree row witness data. -/
noncomputable def m10525 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10526 in the degree row witness data. -/
noncomputable def m10526 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10527 in the degree row witness data. -/
noncomputable def m10527 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10528 in the degree row witness data. -/
noncomputable def m10528 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10529 in the degree row witness data. -/
noncomputable def m10529 : CheckedMaskMove where
  level := 4
  source := 3133
  destination := 254
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10530 in the degree row witness data. -/
noncomputable def m10530 : CheckedMaskMove where
  level := 4
  source := 3373
  destination := 762
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10531 in the degree row witness data. -/
noncomputable def m10531 : CheckedMaskMove where
  level := 4
  source := 3381
  destination := 758
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10532 in the degree row witness data. -/
noncomputable def m10532 : CheckedMaskMove where
  level := 4
  source := 3389
  destination := 766
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10533 in the degree row witness data. -/
noncomputable def m10533 : CheckedMaskMove where
  level := 4
  source := 3389
  destination := 766
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10534 in the degree row witness data. -/
noncomputable def m10534 : CheckedMaskMove where
  level := 4
  source := 9261
  destination := 922
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10535 in the degree row witness data. -/
noncomputable def m10535 : CheckedMaskMove where
  level := 4
  source := 9261
  destination := 922
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10536 in the degree row witness data. -/
noncomputable def m10536 : CheckedMaskMove where
  level := 4
  source := 9277
  destination := 926
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10537 in the degree row witness data. -/
noncomputable def m10537 : CheckedMaskMove where
  level := 4
  source := 9277
  destination := 926
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10538 in the degree row witness data. -/
noncomputable def m10538 : CheckedMaskMove where
  level := 4
  source := 9277
  destination := 926
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10539 in the degree row witness data. -/
noncomputable def m10539 : CheckedMaskMove where
  level := 4
  source := 9277
  destination := 926
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10540 in the degree row witness data. -/
noncomputable def m10540 : CheckedMaskMove where
  level := 4
  source := 9517
  destination := 1884
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10541 in the degree row witness data. -/
noncomputable def m10541 : CheckedMaskMove where
  level := 4
  source := 9517
  destination := 1884
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10542 in the degree row witness data. -/
noncomputable def m10542 : CheckedMaskMove where
  level := 4
  source := 9517
  destination := 1884
  witness := ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10543 in the degree row witness data. -/
noncomputable def m10543 : CheckedMaskMove where
  level := 4
  source := 9517
  destination := 1884
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10544 in the degree row witness data. -/
noncomputable def m10544 : CheckedMaskMove where
  level := 4
  source := 9533
  destination := 1885
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10545 in the degree row witness data. -/
noncomputable def m10545 : CheckedMaskMove where
  level := 4
  source := 11309
  destination := 956
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10546 in the degree row witness data. -/
noncomputable def m10546 : CheckedMaskMove where
  level := 4
  source := 11309
  destination := 956
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10547 in the degree row witness data. -/
noncomputable def m10547 : CheckedMaskMove where
  level := 4
  source := 11309
  destination := 956
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10548 in the degree row witness data. -/
noncomputable def m10548 : CheckedMaskMove where
  level := 4
  source := 11309
  destination := 956
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10549 in the degree row witness data. -/
noncomputable def m10549 : CheckedMaskMove where
  level := 4
  source := 11325
  destination := 958
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10550 in the degree row witness data. -/
noncomputable def m10550 : CheckedMaskMove where
  level := 4
  source := 11325
  destination := 958
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10551 in the degree row witness data. -/
noncomputable def m10551 : CheckedMaskMove where
  level := 4
  source := 11565
  destination := 1916
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10552 in the degree row witness data. -/
noncomputable def m10552 : CheckedMaskMove where
  level := 4
  source := 11565
  destination := 1916
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10553 in the degree row witness data. -/
noncomputable def m10553 : CheckedMaskMove where
  level := 4
  source := 11581
  destination := 1917
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10554 in the degree row witness data. -/
noncomputable def m10554 : CheckedMaskMove where
  level := 4
  source := 19517
  destination := 766
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10555 in the degree row witness data. -/
noncomputable def m10555 : CheckedMaskMove where
  level := 4
  source := 19517
  destination := 766
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10556 in the degree row witness data. -/
noncomputable def m10556 : CheckedMaskMove where
  level := 4
  source := 19757
  destination := 1788
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10557 in the degree row witness data. -/
noncomputable def m10557 : CheckedMaskMove where
  level := 4
  source := 19757
  destination := 1788
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10558 in the degree row witness data. -/
noncomputable def m10558 : CheckedMaskMove where
  level := 4
  source := 19757
  destination := 1788
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10559 in the degree row witness data. -/
noncomputable def m10559 : CheckedMaskMove where
  level := 4
  source := 19757
  destination := 1788
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10560 in the degree row witness data. -/
noncomputable def m10560 : CheckedMaskMove where
  level := 4
  source := 19773
  destination := 1789
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10561 in the degree row witness data. -/
noncomputable def m10561 : CheckedMaskMove where
  level := 4
  source := 19773
  destination := 1789
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10562 in the degree row witness data. -/
noncomputable def m10562 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[2, 4, 0, 3, 5, 1], #[2, 5, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10563 in the degree row witness data. -/
noncomputable def m10563 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10564 in the degree row witness data. -/
noncomputable def m10564 : CheckedMaskMove where
  level := 4
  source := 25637
  destination := 1880
  witness := ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10565 in the degree row witness data. -/
noncomputable def m10565 : CheckedMaskMove where
  level := 4
  source := 25645
  destination := 1884
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10566 in the degree row witness data. -/
noncomputable def m10566 : CheckedMaskMove where
  level := 4
  source := 25645
  destination := 1884
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10567 in the degree row witness data. -/
noncomputable def m10567 : CheckedMaskMove where
  level := 4
  source := 25645
  destination := 1884
  witness := ⟨#[3, 1, 5, 2, 0, 4], #[4, 1, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10568 in the degree row witness data. -/
noncomputable def m10568 : CheckedMaskMove where
  level := 4
  source := 25645
  destination := 1884
  witness := ⟨#[3, 2, 4, 1, 0, 5], #[4, 3, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10569 in the degree row witness data. -/
noncomputable def m10569 : CheckedMaskMove where
  level := 4
  source := 25653
  destination := 1881
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10570 in the degree row witness data. -/
noncomputable def m10570 : CheckedMaskMove where
  level := 4
  source := 25661
  destination := 1885
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10571 in the degree row witness data. -/
noncomputable def m10571 : CheckedMaskMove where
  level := 4
  source := 25893
  destination := 1884
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10572 in the degree row witness data. -/
noncomputable def m10572 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10573 in the degree row witness data. -/
noncomputable def m10573 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10574 in the degree row witness data. -/
noncomputable def m10574 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10575 in the degree row witness data. -/
noncomputable def m10575 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10576 in the degree row witness data. -/
noncomputable def m10576 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[3, 1, 5, 2, 0, 4], #[4, 1, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10577 in the degree row witness data. -/
noncomputable def m10577 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10578 in the degree row witness data. -/
noncomputable def m10578 : CheckedMaskMove where
  level := 4
  source := 25917
  destination := 2013
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10579 in the degree row witness data. -/
noncomputable def m10579 : CheckedMaskMove where
  level := 4
  source := 25917
  destination := 2013
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10580 in the degree row witness data. -/
noncomputable def m10580 : CheckedMaskMove where
  level := 4
  source := 25917
  destination := 2013
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10581 in the degree row witness data. -/
noncomputable def m10581 : CheckedMaskMove where
  level := 4
  source := 27693
  destination := 1916
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10582 in the degree row witness data. -/
noncomputable def m10582 : CheckedMaskMove where
  level := 4
  source := 27693
  destination := 1916
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10583 in the degree row witness data. -/
noncomputable def m10583 : CheckedMaskMove where
  level := 4
  source := 27709
  destination := 1917
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10584 in the degree row witness data. -/
noncomputable def m10584 : CheckedMaskMove where
  level := 4
  source := 27949
  destination := 2014
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10585 in the degree row witness data. -/
noncomputable def m10585 : CheckedMaskMove where
  level := 4
  source := 27949
  destination := 2014
  witness := ⟨#[1, 4, 2, 5, 3, 0], #[5, 0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10586 in the degree row witness data. -/
noncomputable def m10586 : CheckedMaskMove where
  level := 4
  source := 27965
  destination := 2015
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10587 in the degree row witness data. -/
noncomputable def m10587 : CheckedMaskMove where
  level := 4
  source := 27965
  destination := 2015
  witness := ⟨#[1, 4, 2, 5, 3, 0], #[5, 0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10588 in the degree row witness data. -/
noncomputable def m10588 : CheckedMaskMove where
  level := 4
  source := 3493
  destination := 923
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10589 in the degree row witness data. -/
noncomputable def m10589 : CheckedMaskMove where
  level := 4
  source := 3493
  destination := 923
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10590 in the degree row witness data. -/
noncomputable def m10590 : CheckedMaskMove where
  level := 4
  source := 3509
  destination := 1781
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10591 in the degree row witness data. -/
noncomputable def m10591 : CheckedMaskMove where
  level := 4
  source := 3517
  destination := 1789
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10592 in the degree row witness data. -/
noncomputable def m10592 : CheckedMaskMove where
  level := 4
  source := 3517
  destination := 1789
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10593 in the degree row witness data. -/
noncomputable def m10593 : CheckedMaskMove where
  level := 4
  source := 9381
  destination := 760
  witness := ⟨#[4, 1, 2, 0, 3, 5], #[3, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10594 in the degree row witness data. -/
noncomputable def m10594 : CheckedMaskMove where
  level := 4
  source := 9381
  destination := 760
  witness := ⟨#[4, 1, 3, 0, 2, 5], #[3, 1, 4, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10595 in the degree row witness data. -/
noncomputable def m10595 : CheckedMaskMove where
  level := 4
  source := 9389
  destination := 1780
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10596 in the degree row witness data. -/
noncomputable def m10596 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10597 in the degree row witness data. -/
noncomputable def m10597 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10598 in the degree row witness data. -/
noncomputable def m10598 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10599 in the degree row witness data. -/
noncomputable def m10599 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10600 in the degree row witness data. -/
noncomputable def m10600 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[2, 0, 5, 3, 1, 4], #[1, 4, 0, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10601 in the degree row witness data. -/
noncomputable def m10601 : CheckedMaskMove where
  level := 4
  source := 9397
  destination := 5907
  witness := ⟨#[2, 0, 5, 4, 1, 3], #[1, 4, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10602 in the degree row witness data. -/
noncomputable def m10602 : CheckedMaskMove where
  level := 4
  source := 9405
  destination := 5911
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10603 in the degree row witness data. -/
noncomputable def m10603 : CheckedMaskMove where
  level := 4
  source := 9405
  destination := 5911
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10604 in the degree row witness data. -/
noncomputable def m10604 : CheckedMaskMove where
  level := 4
  source := 9637
  destination := 926
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10605 in the degree row witness data. -/
noncomputable def m10605 : CheckedMaskMove where
  level := 4
  source := 9637
  destination := 926
  witness := ⟨#[4, 0, 3, 1, 2, 5], #[1, 3, 4, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10606 in the degree row witness data. -/
noncomputable def m10606 : CheckedMaskMove where
  level := 4
  source := 9637
  destination := 926
  witness := ⟨#[5, 0, 2, 1, 3, 4], #[1, 3, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10607 in the degree row witness data. -/
noncomputable def m10607 : CheckedMaskMove where
  level := 4
  source := 9637
  destination := 926
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10608 in the degree row witness data. -/
noncomputable def m10608 : CheckedMaskMove where
  level := 4
  source := 9645
  destination := 1885
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10609 in the degree row witness data. -/
noncomputable def m10609 : CheckedMaskMove where
  level := 4
  source := 9653
  destination := 5911
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10610 in the degree row witness data. -/
noncomputable def m10610 : CheckedMaskMove where
  level := 4
  source := 9653
  destination := 5911
  witness := ⟨#[2, 0, 5, 4, 1, 3], #[1, 4, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10611 in the degree row witness data. -/
noncomputable def m10611 : CheckedMaskMove where
  level := 4
  source := 9653
  destination := 5911
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10612 in the degree row witness data. -/
noncomputable def m10612 : CheckedMaskMove where
  level := 4
  source := 9653
  destination := 5911
  witness := ⟨#[3, 0, 5, 4, 1, 2], #[1, 4, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10613 in the degree row witness data. -/
noncomputable def m10613 : CheckedMaskMove where
  level := 4
  source := 9661
  destination := 5943
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10614 in the degree row witness data. -/
noncomputable def m10614 : CheckedMaskMove where
  level := 4
  source := 9661
  destination := 5943
  witness := ⟨#[2, 0, 5, 4, 1, 3], #[1, 4, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10615 in the degree row witness data. -/
noncomputable def m10615 : CheckedMaskMove where
  level := 4
  source := 11429
  destination := 1881
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10616 in the degree row witness data. -/
noncomputable def m10616 : CheckedMaskMove where
  level := 4
  source := 11429
  destination := 1881
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10617 in the degree row witness data. -/
noncomputable def m10617 : CheckedMaskMove where
  level := 4
  source := 11437
  destination := 5948
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10618 in the degree row witness data. -/
noncomputable def m10618 : CheckedMaskMove where
  level := 4
  source := 11437
  destination := 5948
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10619 in the degree row witness data. -/
noncomputable def m10619 : CheckedMaskMove where
  level := 4
  source := 11445
  destination := 5941
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10620 in the degree row witness data. -/
noncomputable def m10620 : CheckedMaskMove where
  level := 4
  source := 11445
  destination := 5941
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10621 in the degree row witness data. -/
noncomputable def m10621 : CheckedMaskMove where
  level := 4
  source := 11445
  destination := 5941
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10622 in the degree row witness data. -/
noncomputable def m10622 : CheckedMaskMove where
  level := 4
  source := 11445
  destination := 5941
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10623 in the degree row witness data. -/
noncomputable def m10623 : CheckedMaskMove where
  level := 4
  source := 11453
  destination := 5949
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10624 in the degree row witness data. -/
noncomputable def m10624 : CheckedMaskMove where
  level := 4
  source := 11685
  destination := 1885
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10625 in the degree row witness data. -/
noncomputable def m10625 : CheckedMaskMove where
  level := 4
  source := 11693
  destination := 6010
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10626 in the degree row witness data. -/
noncomputable def m10626 : CheckedMaskMove where
  level := 4
  source := 11693
  destination := 6010
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10627 in the degree row witness data. -/
noncomputable def m10627 : CheckedMaskMove where
  level := 4
  source := 11701
  destination := 5943
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10628 in the degree row witness data. -/
noncomputable def m10628 : CheckedMaskMove where
  level := 4
  source := 11701
  destination := 5943
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10629 in the degree row witness data. -/
noncomputable def m10629 : CheckedMaskMove where
  level := 4
  source := 11709
  destination := 6011
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10630 in the degree row witness data. -/
noncomputable def m10630 : CheckedMaskMove where
  level := 4
  source := 11709
  destination := 6011
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10631 in the degree row witness data. -/
noncomputable def m10631 : CheckedMaskMove where
  level := 4
  source := 19877
  destination := 5873
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10632 in the degree row witness data. -/
noncomputable def m10632 : CheckedMaskMove where
  level := 4
  source := 19877
  destination := 5873
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10633 in the degree row witness data. -/
noncomputable def m10633 : CheckedMaskMove where
  level := 4
  source := 19877
  destination := 5873
  witness := ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10634 in the degree row witness data. -/
noncomputable def m10634 : CheckedMaskMove where
  level := 4
  source := 19877
  destination := 5873
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10635 in the degree row witness data. -/
noncomputable def m10635 : CheckedMaskMove where
  level := 4
  source := 19877
  destination := 5873
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10636 in the degree row witness data. -/
noncomputable def m10636 : CheckedMaskMove where
  level := 4
  source := 19893
  destination := 5875
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10637 in the degree row witness data. -/
noncomputable def m10637 : CheckedMaskMove where
  level := 4
  source := 19893
  destination := 5875
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10638 in the degree row witness data. -/
noncomputable def m10638 : CheckedMaskMove where
  level := 4
  source := 19893
  destination := 5875
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10639 in the degree row witness data. -/
noncomputable def m10639 : CheckedMaskMove where
  level := 4
  source := 19893
  destination := 5875
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10640 in the degree row witness data. -/
noncomputable def m10640 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10641 in the degree row witness data. -/
noncomputable def m10641 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10642 in the degree row witness data. -/
noncomputable def m10642 : CheckedMaskMove where
  level := 4
  source := 25765
  destination := 1881
  witness := ⟨#[3, 1, 5, 2, 0, 4], #[4, 1, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10643 in the degree row witness data. -/
noncomputable def m10643 : CheckedMaskMove where
  level := 4
  source := 25765
  destination := 1881
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10644 in the degree row witness data. -/
noncomputable def m10644 : CheckedMaskMove where
  level := 4
  source := 25773
  destination := 1885
  witness := ⟨#[3, 1, 5, 2, 0, 4], #[4, 1, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10645 in the degree row witness data. -/
noncomputable def m10645 : CheckedMaskMove where
  level := 4
  source := 25781
  destination := 5941
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10646 in the degree row witness data. -/
noncomputable def m10646 : CheckedMaskMove where
  level := 4
  source := 25781
  destination := 5941
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10647 in the degree row witness data. -/
noncomputable def m10647 : CheckedMaskMove where
  level := 4
  source := 25781
  destination := 5941
  witness := ⟨#[2, 1, 5, 4, 0, 3], #[4, 1, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10648 in the degree row witness data. -/
noncomputable def m10648 : CheckedMaskMove where
  level := 4
  source := 25781
  destination := 5941
  witness := ⟨#[3, 0, 5, 4, 1, 2], #[1, 4, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10649 in the degree row witness data. -/
noncomputable def m10649 : CheckedMaskMove where
  level := 4
  source := 25789
  destination := 5943
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10650 in the degree row witness data. -/
noncomputable def m10650 : CheckedMaskMove where
  level := 4
  source := 25901
  destination := 2012
  witness := ⟨#[4, 1, 5, 2, 0, 3], #[4, 1, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10651 in the degree row witness data. -/
noncomputable def m10651 : CheckedMaskMove where
  level := 4
  source := 25917
  destination := 2013
  witness := ⟨#[1, 4, 2, 5, 3, 0], #[5, 0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10652 in the degree row witness data. -/
noncomputable def m10652 : CheckedMaskMove where
  level := 4
  source := 26021
  destination := 1885
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10653 in the degree row witness data. -/
noncomputable def m10653 : CheckedMaskMove where
  level := 4
  source := 26029
  destination := 2013
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10654 in the degree row witness data. -/
noncomputable def m10654 : CheckedMaskMove where
  level := 4
  source := 26029
  destination := 2013
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10655 in the degree row witness data. -/
noncomputable def m10655 : CheckedMaskMove where
  level := 4
  source := 26037
  destination := 5943
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10656 in the degree row witness data. -/
noncomputable def m10656 : CheckedMaskMove where
  level := 4
  source := 26037
  destination := 5943
  witness := ⟨#[3, 0, 5, 4, 1, 2], #[1, 4, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10657 in the degree row witness data. -/
noncomputable def m10657 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10658 in the degree row witness data. -/
noncomputable def m10658 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[2, 0, 5, 4, 1, 3], #[1, 4, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10659 in the degree row witness data. -/
noncomputable def m10659 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[3, 0, 5, 4, 1, 2], #[1, 4, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10660 in the degree row witness data. -/
noncomputable def m10660 : CheckedMaskMove where
  level := 4
  source := 27813
  destination := 5948
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10661 in the degree row witness data. -/
noncomputable def m10661 : CheckedMaskMove where
  level := 4
  source := 27813
  destination := 5948
  witness := ⟨#[5, 0, 3, 1, 4, 2], #[1, 3, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10662 in the degree row witness data. -/
noncomputable def m10662 : CheckedMaskMove where
  level := 4
  source := 27813
  destination := 5948
  witness := ⟨#[5, 0, 4, 1, 3, 2], #[1, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10663 in the degree row witness data. -/
noncomputable def m10663 : CheckedMaskMove where
  level := 4
  source := 27821
  destination := 6010
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10664 in the degree row witness data. -/
noncomputable def m10664 : CheckedMaskMove where
  level := 4
  source := 27821
  destination := 6010
  witness := ⟨#[1, 3, 4, 5, 2, 0], #[5, 0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10665 in the degree row witness data. -/
noncomputable def m10665 : CheckedMaskMove where
  level := 4
  source := 27829
  destination := 5949
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10666 in the degree row witness data. -/
noncomputable def m10666 : CheckedMaskMove where
  level := 4
  source := 27829
  destination := 5949
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10667 in the degree row witness data. -/
noncomputable def m10667 : CheckedMaskMove where
  level := 4
  source := 27837
  destination := 6011
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10668 in the degree row witness data. -/
noncomputable def m10668 : CheckedMaskMove where
  level := 4
  source := 27837
  destination := 6011
  witness := ⟨#[1, 3, 4, 5, 2, 0], #[5, 0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10669 in the degree row witness data. -/
noncomputable def m10669 : CheckedMaskMove where
  level := 4
  source := 28069
  destination := 5950
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10670 in the degree row witness data. -/
noncomputable def m10670 : CheckedMaskMove where
  level := 4
  source := 28069
  destination := 5950
  witness := ⟨#[5, 0, 3, 1, 4, 2], #[1, 3, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10671 in the degree row witness data. -/
noncomputable def m10671 : CheckedMaskMove where
  level := 4
  source := 28069
  destination := 5950
  witness := ⟨#[5, 0, 4, 1, 3, 2], #[1, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10672 in the degree row witness data. -/
noncomputable def m10672 : CheckedMaskMove where
  level := 4
  source := 28077
  destination := 6014
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10673 in the degree row witness data. -/
noncomputable def m10673 : CheckedMaskMove where
  level := 4
  source := 28085
  destination := 5951
  witness := ⟨#[1, 2, 3, 5, 4, 0], #[5, 0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10674 in the degree row witness data. -/
noncomputable def m10674 : CheckedMaskMove where
  level := 4
  source := 28085
  destination := 5951
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10675 in the degree row witness data. -/
noncomputable def m10675 : CheckedMaskMove where
  level := 4
  source := 28093
  destination := 6015
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10676 in the degree row witness data. -/
noncomputable def m10676 : CheckedMaskMove where
  level := 4
  source := 9389
  destination := 1780
  witness := ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10677 in the degree row witness data. -/
noncomputable def m10677 : CheckedMaskMove where
  level := 4
  source := 9405
  destination := 5911
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10678 in the degree row witness data. -/
noncomputable def m10678 : CheckedMaskMove where
  level := 4
  source := 9405
  destination := 5911
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10679 in the degree row witness data. -/
noncomputable def m10679 : CheckedMaskMove where
  level := 4
  source := 11437
  destination := 5948
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10680 in the degree row witness data. -/
noncomputable def m10680 : CheckedMaskMove where
  level := 4
  source := 11437
  destination := 5948
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10681 in the degree row witness data. -/
noncomputable def m10681 : CheckedMaskMove where
  level := 4
  source := 11453
  destination := 5949
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10682 in the degree row witness data. -/
noncomputable def m10682 : CheckedMaskMove where
  level := 4
  source := 12325
  destination := 122
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10683 in the degree row witness data. -/
noncomputable def m10683 : CheckedMaskMove where
  level := 4
  source := 12325
  destination := 122
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10684 in the degree row witness data. -/
noncomputable def m10684 : CheckedMaskMove where
  level := 4
  source := 12341
  destination := 694
  witness := ⟨#[2, 1, 4, 0, 5, 3], #[3, 1, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10685 in the degree row witness data. -/
noncomputable def m10685 : CheckedMaskMove where
  level := 4
  source := 12581
  destination := 246
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10686 in the degree row witness data. -/
noncomputable def m10686 : CheckedMaskMove where
  level := 4
  source := 12581
  destination := 246
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10687 in the degree row witness data. -/
noncomputable def m10687 : CheckedMaskMove where
  level := 4
  source := 12581
  destination := 246
  witness := ⟨#[3, 1, 4, 0, 5, 2], #[3, 1, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10688 in the degree row witness data. -/
noncomputable def m10688 : CheckedMaskMove where
  level := 4
  source := 12597
  destination := 758
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10689 in the degree row witness data. -/
noncomputable def m10689 : CheckedMaskMove where
  level := 4
  source := 12597
  destination := 758
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10690 in the degree row witness data. -/
noncomputable def m10690 : CheckedMaskMove where
  level := 4
  source := 12597
  destination := 758
  witness := ⟨#[3, 1, 4, 0, 5, 2], #[3, 1, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10691 in the degree row witness data. -/
noncomputable def m10691 : CheckedMaskMove where
  level := 4
  source := 14373
  destination := 700
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10692 in the degree row witness data. -/
noncomputable def m10692 : CheckedMaskMove where
  level := 4
  source := 14373
  destination := 700
  witness := ⟨#[4, 1, 2, 0, 5, 3], #[3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10693 in the degree row witness data. -/
noncomputable def m10693 : CheckedMaskMove where
  level := 4
  source := 14389
  destination := 1749
  witness := ⟨#[1, 4, 2, 0, 5, 3], #[3, 0, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10694 in the degree row witness data. -/
noncomputable def m10694 : CheckedMaskMove where
  level := 4
  source := 14389
  destination := 1749
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10695 in the degree row witness data. -/
noncomputable def m10695 : CheckedMaskMove where
  level := 4
  source := 14629
  destination := 762
  witness := ⟨#[4, 1, 3, 0, 5, 2], #[3, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10696 in the degree row witness data. -/
noncomputable def m10696 : CheckedMaskMove where
  level := 4
  source := 14645
  destination := 1781
  witness := ⟨#[3, 2, 4, 0, 5, 1], #[3, 5, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10697 in the degree row witness data. -/
noncomputable def m10697 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10698 in the degree row witness data. -/
noncomputable def m10698 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10699 in the degree row witness data. -/
noncomputable def m10699 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10700 in the degree row witness data. -/
noncomputable def m10700 : CheckedMaskMove where
  level := 4
  source := 19901
  destination := 5879
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10701 in the degree row witness data. -/
noncomputable def m10701 : CheckedMaskMove where
  level := 4
  source := 25789
  destination := 5943
  witness := ⟨#[2, 1, 5, 4, 0, 3], #[4, 1, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10702 in the degree row witness data. -/
noncomputable def m10702 : CheckedMaskMove where
  level := 4
  source := 26029
  destination := 2013
  witness := ⟨#[3, 1, 5, 2, 0, 4], #[4, 1, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10703 in the degree row witness data. -/
noncomputable def m10703 : CheckedMaskMove where
  level := 4
  source := 26029
  destination := 2013
  witness := ⟨#[4, 1, 5, 2, 0, 3], #[4, 1, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10704 in the degree row witness data. -/
noncomputable def m10704 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10705 in the degree row witness data. -/
noncomputable def m10705 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[1, 2, 4, 5, 3, 0], #[5, 0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10706 in the degree row witness data. -/
noncomputable def m10706 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[1, 3, 4, 5, 2, 0], #[5, 0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10707 in the degree row witness data. -/
noncomputable def m10707 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[2, 1, 5, 4, 0, 3], #[4, 1, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10708 in the degree row witness data. -/
noncomputable def m10708 : CheckedMaskMove where
  level := 4
  source := 26045
  destination := 6007
  witness := ⟨#[3, 1, 5, 4, 0, 2], #[4, 1, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10709 in the degree row witness data. -/
noncomputable def m10709 : CheckedMaskMove where
  level := 4
  source := 28077
  destination := 6014
  witness := ⟨#[1, 3, 4, 5, 2, 0], #[5, 0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10710 in the degree row witness data. -/
noncomputable def m10710 : CheckedMaskMove where
  level := 4
  source := 28093
  destination := 6015
  witness := ⟨#[1, 3, 4, 5, 2, 0], #[5, 0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10711 in the degree row witness data. -/
noncomputable def m10711 : CheckedMaskMove where
  level := 4
  source := 28709
  destination := 760
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10712 in the degree row witness data. -/
noncomputable def m10712 : CheckedMaskMove where
  level := 4
  source := 28709
  destination := 760
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10713 in the degree row witness data. -/
noncomputable def m10713 : CheckedMaskMove where
  level := 4
  source := 28725
  destination := 1780
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10714 in the degree row witness data. -/
noncomputable def m10714 : CheckedMaskMove where
  level := 4
  source := 28725
  destination := 1780
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10715 in the degree row witness data. -/
noncomputable def m10715 : CheckedMaskMove where
  level := 4
  source := 28965
  destination := 762
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10716 in the degree row witness data. -/
noncomputable def m10716 : CheckedMaskMove where
  level := 4
  source := 28981
  destination := 1781
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10717 in the degree row witness data. -/
noncomputable def m10717 : CheckedMaskMove where
  level := 4
  source := 30757
  destination := 1881
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10718 in the degree row witness data. -/
noncomputable def m10718 : CheckedMaskMove where
  level := 4
  source := 30757
  destination := 1881
  witness := ⟨#[4, 2, 3, 0, 5, 1], #[3, 5, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10719 in the degree row witness data. -/
noncomputable def m10719 : CheckedMaskMove where
  level := 4
  source := 30773
  destination := 1885
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10720 in the degree row witness data. -/
noncomputable def m10720 : CheckedMaskMove where
  level := 4
  source := 31013
  destination := 1883
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10721 in the degree row witness data. -/
noncomputable def m10721 : CheckedMaskMove where
  level := 4
  source := 31013
  destination := 1883
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10722 in the degree row witness data. -/
noncomputable def m10722 : CheckedMaskMove where
  level := 4
  source := 31029
  destination := 1887
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10723 in the degree row witness data. -/
noncomputable def m10723 : CheckedMaskMove where
  level := 4
  source := 31029
  destination := 1887
  witness := ⟨#[3, 2, 4, 1, 5, 0], #[5, 3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10724 in the degree row witness data. -/
noncomputable def m10724 : CheckedMaskMove where
  level := 4
  source := 12349
  destination := 923
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10725 in the degree row witness data. -/
noncomputable def m10725 : CheckedMaskMove where
  level := 4
  source := 12349
  destination := 923
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10726 in the degree row witness data. -/
noncomputable def m10726 : CheckedMaskMove where
  level := 4
  source := 12581
  destination := 246
  witness := ⟨#[2, 1, 4, 0, 5, 3], #[3, 1, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10727 in the degree row witness data. -/
noncomputable def m10727 : CheckedMaskMove where
  level := 4
  source := 12589
  destination := 762
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10728 in the degree row witness data. -/
noncomputable def m10728 : CheckedMaskMove where
  level := 4
  source := 12597
  destination := 758
  witness := ⟨#[2, 1, 4, 0, 5, 3], #[3, 1, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10729 in the degree row witness data. -/
noncomputable def m10729 : CheckedMaskMove where
  level := 4
  source := 12605
  destination := 1781
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10730 in the degree row witness data. -/
noncomputable def m10730 : CheckedMaskMove where
  level := 4
  source := 14381
  destination := 1881
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10731 in the degree row witness data. -/
noncomputable def m10731 : CheckedMaskMove where
  level := 4
  source := 14381
  destination := 1881
  witness := ⟨#[1, 3, 2, 0, 5, 4], #[3, 0, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10732 in the degree row witness data. -/
noncomputable def m10732 : CheckedMaskMove where
  level := 4
  source := 14397
  destination := 1885
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10733 in the degree row witness data. -/
noncomputable def m10733 : CheckedMaskMove where
  level := 4
  source := 14637
  destination := 5941
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10734 in the degree row witness data. -/
noncomputable def m10734 : CheckedMaskMove where
  level := 4
  source := 14637
  destination := 5941
  witness := ⟨#[1, 2, 4, 0, 5, 3], #[3, 0, 1, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10735 in the degree row witness data. -/
noncomputable def m10735 : CheckedMaskMove where
  level := 4
  source := 14637
  destination := 5941
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10736 in the degree row witness data. -/
noncomputable def m10736 : CheckedMaskMove where
  level := 4
  source := 14637
  destination := 5941
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10737 in the degree row witness data. -/
noncomputable def m10737 : CheckedMaskMove where
  level := 4
  source := 14653
  destination := 5943
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10738 in the degree row witness data. -/
noncomputable def m10738 : CheckedMaskMove where
  level := 4
  source := 14653
  destination := 5943
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10739 in the degree row witness data. -/
noncomputable def m10739 : CheckedMaskMove where
  level := 4
  source := 28733
  destination := 5873
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10740 in the degree row witness data. -/
noncomputable def m10740 : CheckedMaskMove where
  level := 4
  source := 28733
  destination := 5873
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10741 in the degree row witness data. -/
noncomputable def m10741 : CheckedMaskMove where
  level := 4
  source := 28733
  destination := 5873
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10742 in the degree row witness data. -/
noncomputable def m10742 : CheckedMaskMove where
  level := 4
  source := 28733
  destination := 5873
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10743 in the degree row witness data. -/
noncomputable def m10743 : CheckedMaskMove where
  level := 4
  source := 28733
  destination := 5873
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10744 in the degree row witness data. -/
noncomputable def m10744 : CheckedMaskMove where
  level := 4
  source := 28973
  destination := 1788
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10745 in the degree row witness data. -/
noncomputable def m10745 : CheckedMaskMove where
  level := 4
  source := 28973
  destination := 1788
  witness := ⟨#[3, 0, 5, 2, 1, 4], #[1, 4, 3, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10746 in the degree row witness data. -/
noncomputable def m10746 : CheckedMaskMove where
  level := 4
  source := 28973
  destination := 1788
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10747 in the degree row witness data. -/
noncomputable def m10747 : CheckedMaskMove where
  level := 4
  source := 28973
  destination := 1788
  witness := ⟨#[4, 0, 5, 2, 1, 3], #[1, 4, 3, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10748 in the degree row witness data. -/
noncomputable def m10748 : CheckedMaskMove where
  level := 4
  source := 28989
  destination := 5875
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10749 in the degree row witness data. -/
noncomputable def m10749 : CheckedMaskMove where
  level := 4
  source := 28989
  destination := 5875
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10750 in the degree row witness data. -/
noncomputable def m10750 : CheckedMaskMove where
  level := 4
  source := 28989
  destination := 5875
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10751 in the degree row witness data. -/
noncomputable def m10751 : CheckedMaskMove where
  level := 4
  source := 28989
  destination := 5875
  witness := ⟨#[2, 0, 5, 4, 3, 1], #[1, 5, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10752 in the degree row witness data. -/
noncomputable def m10752 : CheckedMaskMove where
  level := 4
  source := 30765
  destination := 5948
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10753 in the degree row witness data. -/
noncomputable def m10753 : CheckedMaskMove where
  level := 4
  source := 30765
  destination := 5948
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10754 in the degree row witness data. -/
noncomputable def m10754 : CheckedMaskMove where
  level := 4
  source := 30765
  destination := 5948
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10755 in the degree row witness data. -/
noncomputable def m10755 : CheckedMaskMove where
  level := 4
  source := 30781
  destination := 5950
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10756 in the degree row witness data. -/
noncomputable def m10756 : CheckedMaskMove where
  level := 4
  source := 30781
  destination := 5950
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10757 in the degree row witness data. -/
noncomputable def m10757 : CheckedMaskMove where
  level := 4
  source := 30781
  destination := 5950
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10758 in the degree row witness data. -/
noncomputable def m10758 : CheckedMaskMove where
  level := 4
  source := 31021
  destination := 5949
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10759 in the degree row witness data. -/
noncomputable def m10759 : CheckedMaskMove where
  level := 4
  source := 31021
  destination := 5949
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10760 in the degree row witness data. -/
noncomputable def m10760 : CheckedMaskMove where
  level := 4
  source := 31037
  destination := 5951
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10761 in the degree row witness data. -/
noncomputable def m10761 : CheckedMaskMove where
  level := 4
  source := 31037
  destination := 5951
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10762 in the degree row witness data. -/
noncomputable def m10762 : CheckedMaskMove where
  level := 4
  source := 12709
  destination := 254
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10763 in the degree row witness data. -/
noncomputable def m10763 : CheckedMaskMove where
  level := 4
  source := 12709
  destination := 254
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10764 in the degree row witness data. -/
noncomputable def m10764 : CheckedMaskMove where
  level := 4
  source := 12709
  destination := 254
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10765 in the degree row witness data. -/
noncomputable def m10765 : CheckedMaskMove where
  level := 4
  source := 12709
  destination := 254
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10766 in the degree row witness data. -/
noncomputable def m10766 : CheckedMaskMove where
  level := 4
  source := 12709
  destination := 254
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10767 in the degree row witness data. -/
noncomputable def m10767 : CheckedMaskMove where
  level := 4
  source := 12725
  destination := 766
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10768 in the degree row witness data. -/
noncomputable def m10768 : CheckedMaskMove where
  level := 4
  source := 12725
  destination := 766
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10769 in the degree row witness data. -/
noncomputable def m10769 : CheckedMaskMove where
  level := 4
  source := 12733
  destination := 1789
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10770 in the degree row witness data. -/
noncomputable def m10770 : CheckedMaskMove where
  level := 4
  source := 12733
  destination := 1789
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10771 in the degree row witness data. -/
noncomputable def m10771 : CheckedMaskMove where
  level := 4
  source := 14501
  destination := 956
  witness := ⟨#[4, 0, 3, 1, 5, 2], #[1, 3, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10772 in the degree row witness data. -/
noncomputable def m10772 : CheckedMaskMove where
  level := 4
  source := 14501
  destination := 956
  witness := ⟨#[4, 1, 2, 0, 5, 3], #[3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10773 in the degree row witness data. -/
noncomputable def m10773 : CheckedMaskMove where
  level := 4
  source := 14501
  destination := 956
  witness := ⟨#[5, 0, 3, 1, 4, 2], #[1, 3, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10774 in the degree row witness data. -/
noncomputable def m10774 : CheckedMaskMove where
  level := 4
  source := 14501
  destination := 956
  witness := ⟨#[5, 1, 2, 0, 4, 3], #[3, 1, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10775 in the degree row witness data. -/
noncomputable def m10775 : CheckedMaskMove where
  level := 4
  source := 14509
  destination := 5948
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10776 in the degree row witness data. -/
noncomputable def m10776 : CheckedMaskMove where
  level := 4
  source := 14509
  destination := 5948
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10777 in the degree row witness data. -/
noncomputable def m10777 : CheckedMaskMove where
  level := 4
  source := 14517
  destination := 1916
  witness := ⟨#[3, 0, 4, 1, 5, 2], #[1, 3, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10778 in the degree row witness data. -/
noncomputable def m10778 : CheckedMaskMove where
  level := 4
  source := 14517
  destination := 1916
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10779 in the degree row witness data. -/
noncomputable def m10779 : CheckedMaskMove where
  level := 4
  source := 14525
  destination := 6010
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10780 in the degree row witness data. -/
noncomputable def m10780 : CheckedMaskMove where
  level := 4
  source := 14525
  destination := 6010
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10781 in the degree row witness data. -/
noncomputable def m10781 : CheckedMaskMove where
  level := 4
  source := 14757
  destination := 958
  witness := ⟨#[4, 0, 3, 1, 5, 2], #[1, 3, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10782 in the degree row witness data. -/
noncomputable def m10782 : CheckedMaskMove where
  level := 4
  source := 14757
  destination := 958
  witness := ⟨#[5, 0, 3, 1, 4, 2], #[1, 3, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10783 in the degree row witness data. -/
noncomputable def m10783 : CheckedMaskMove where
  level := 4
  source := 14765
  destination := 5949
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10784 in the degree row witness data. -/
noncomputable def m10784 : CheckedMaskMove where
  level := 4
  source := 14773
  destination := 1917
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10785 in the degree row witness data. -/
noncomputable def m10785 : CheckedMaskMove where
  level := 4
  source := 14781
  destination := 6011
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10786 in the degree row witness data. -/
noncomputable def m10786 : CheckedMaskMove where
  level := 4
  source := 14781
  destination := 6011
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10787 in the degree row witness data. -/
noncomputable def m10787 : CheckedMaskMove where
  level := 4
  source := 29093
  destination := 766
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10788 in the degree row witness data. -/
noncomputable def m10788 : CheckedMaskMove where
  level := 4
  source := 29093
  destination := 766
  witness := ⟨#[4, 0, 5, 1, 3, 2], #[1, 3, 5, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10789 in the degree row witness data. -/
noncomputable def m10789 : CheckedMaskMove where
  level := 4
  source := 29109
  destination := 1789
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10790 in the degree row witness data. -/
noncomputable def m10790 : CheckedMaskMove where
  level := 4
  source := 29109
  destination := 1789
  witness := ⟨#[4, 0, 5, 2, 3, 1], #[1, 5, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10791 in the degree row witness data. -/
noncomputable def m10791 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10792 in the degree row witness data. -/
noncomputable def m10792 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10793 in the degree row witness data. -/
noncomputable def m10793 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[2, 0, 5, 4, 3, 1], #[1, 5, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10794 in the degree row witness data. -/
noncomputable def m10794 : CheckedMaskMove where
  level := 4
  source := 30885
  destination := 1916
  witness := ⟨#[4, 0, 5, 2, 3, 1], #[1, 5, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10795 in the degree row witness data. -/
noncomputable def m10795 : CheckedMaskMove where
  level := 4
  source := 30885
  destination := 1916
  witness := ⟨#[5, 0, 4, 1, 3, 2], #[1, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10796 in the degree row witness data. -/
noncomputable def m10796 : CheckedMaskMove where
  level := 4
  source := 30893
  destination := 6010
  witness := ⟨#[3, 1, 5, 4, 2, 0], #[5, 1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10797 in the degree row witness data. -/
noncomputable def m10797 : CheckedMaskMove where
  level := 4
  source := 30893
  destination := 6010
  witness := ⟨#[4, 0, 5, 3, 2, 1], #[1, 5, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10798 in the degree row witness data. -/
noncomputable def m10798 : CheckedMaskMove where
  level := 4
  source := 30901
  destination := 2014
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10799 in the degree row witness data. -/
noncomputable def m10799 : CheckedMaskMove where
  level := 4
  source := 30901
  destination := 2014
  witness := ⟨#[4, 1, 5, 2, 3, 0], #[5, 1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P027 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 10800 in the degree row witness data. -/
noncomputable def m10800 : CheckedMaskMove where
  level := 4
  source := 30909
  destination := 6014
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10801 in the degree row witness data. -/
noncomputable def m10801 : CheckedMaskMove where
  level := 4
  source := 31141
  destination := 1917
  witness := ⟨#[4, 0, 5, 2, 3, 1], #[1, 5, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10802 in the degree row witness data. -/
noncomputable def m10802 : CheckedMaskMove where
  level := 4
  source := 31149
  destination := 6011
  witness := ⟨#[3, 1, 5, 4, 2, 0], #[5, 1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10803 in the degree row witness data. -/
noncomputable def m10803 : CheckedMaskMove where
  level := 4
  source := 31149
  destination := 6011
  witness := ⟨#[4, 0, 5, 3, 2, 1], #[1, 5, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10804 in the degree row witness data. -/
noncomputable def m10804 : CheckedMaskMove where
  level := 4
  source := 31157
  destination := 2015
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10805 in the degree row witness data. -/
noncomputable def m10805 : CheckedMaskMove where
  level := 4
  source := 31157
  destination := 2015
  witness := ⟨#[4, 1, 5, 2, 3, 0], #[5, 1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10806 in the degree row witness data. -/
noncomputable def m10806 : CheckedMaskMove where
  level := 4
  source := 31165
  destination := 6015
  witness := ⟨#[2, 1, 5, 4, 3, 0], #[5, 1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10807 in the degree row witness data. -/
noncomputable def m10807 : CheckedMaskMove where
  level := 4
  source := 14509
  destination := 5948
  witness := ⟨#[4, 0, 5, 2, 3, 1], #[1, 5, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10808 in the degree row witness data. -/
noncomputable def m10808 : CheckedMaskMove where
  level := 4
  source := 14509
  destination := 5948
  witness := ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10809 in the degree row witness data. -/
noncomputable def m10809 : CheckedMaskMove where
  level := 4
  source := 14765
  destination := 5949
  witness := ⟨#[4, 0, 5, 2, 3, 1], #[1, 5, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10810 in the degree row witness data. -/
noncomputable def m10810 : CheckedMaskMove where
  level := 4
  source := 15397
  destination := 956
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10811 in the degree row witness data. -/
noncomputable def m10811 : CheckedMaskMove where
  level := 4
  source := 15397
  destination := 956
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10812 in the degree row witness data. -/
noncomputable def m10812 : CheckedMaskMove where
  level := 4
  source := 15397
  destination := 956
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10813 in the degree row witness data. -/
noncomputable def m10813 : CheckedMaskMove where
  level := 4
  source := 15397
  destination := 956
  witness := ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10814 in the degree row witness data. -/
noncomputable def m10814 : CheckedMaskMove where
  level := 4
  source := 15413
  destination := 1916
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10815 in the degree row witness data. -/
noncomputable def m10815 : CheckedMaskMove where
  level := 4
  source := 15413
  destination := 1916
  witness := ⟨#[2, 4, 0, 1, 5, 3], #[2, 3, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10816 in the degree row witness data. -/
noncomputable def m10816 : CheckedMaskMove where
  level := 4
  source := 15653
  destination := 1916
  witness := ⟨#[4, 2, 1, 0, 5, 3], #[3, 2, 1, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10817 in the degree row witness data. -/
noncomputable def m10817 : CheckedMaskMove where
  level := 4
  source := 15653
  destination := 1916
  witness := ⟨#[5, 1, 2, 0, 4, 3], #[3, 1, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10818 in the degree row witness data. -/
noncomputable def m10818 : CheckedMaskMove where
  level := 4
  source := 15669
  destination := 6010
  witness := ⟨#[3, 4, 0, 1, 5, 2], #[2, 3, 5, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10819 in the degree row witness data. -/
noncomputable def m10819 : CheckedMaskMove where
  level := 4
  source := 15669
  destination := 6010
  witness := ⟨#[4, 3, 1, 0, 5, 2], #[3, 2, 5, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10820 in the degree row witness data. -/
noncomputable def m10820 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[2, 0, 5, 4, 1, 3], #[1, 4, 0, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10821 in the degree row witness data. -/
noncomputable def m10821 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[3, 0, 5, 4, 1, 2], #[1, 4, 5, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10822 in the degree row witness data. -/
noncomputable def m10822 : CheckedMaskMove where
  level := 4
  source := 29117
  destination := 5879
  witness := ⟨#[3, 0, 5, 4, 2, 1], #[1, 5, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10823 in the degree row witness data. -/
noncomputable def m10823 : CheckedMaskMove where
  level := 4
  source := 30909
  destination := 6014
  witness := ⟨#[3, 1, 5, 4, 2, 0], #[5, 1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10824 in the degree row witness data. -/
noncomputable def m10824 : CheckedMaskMove where
  level := 4
  source := 31165
  destination := 6015
  witness := ⟨#[3, 1, 5, 4, 2, 0], #[5, 1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10825 in the degree row witness data. -/
noncomputable def m10825 : CheckedMaskMove where
  level := 4
  source := 31781
  destination := 5948
  witness := ⟨#[1, 5, 0, 2, 3, 4], #[2, 0, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10826 in the degree row witness data. -/
noncomputable def m10826 : CheckedMaskMove where
  level := 4
  source := 31781
  destination := 5948
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10827 in the degree row witness data. -/
noncomputable def m10827 : CheckedMaskMove where
  level := 4
  source := 31781
  destination := 5948
  witness := ⟨#[5, 1, 2, 0, 3, 4], #[3, 1, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10828 in the degree row witness data. -/
noncomputable def m10828 : CheckedMaskMove where
  level := 4
  source := 31781
  destination := 5948
  witness := ⟨#[5, 1, 2, 0, 4, 3], #[3, 1, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10829 in the degree row witness data. -/
noncomputable def m10829 : CheckedMaskMove where
  level := 4
  source := 31797
  destination := 6010
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10830 in the degree row witness data. -/
noncomputable def m10830 : CheckedMaskMove where
  level := 4
  source := 31797
  destination := 6010
  witness := ⟨#[1, 5, 0, 3, 4, 2], #[2, 0, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10831 in the degree row witness data. -/
noncomputable def m10831 : CheckedMaskMove where
  level := 4
  source := 32037
  destination := 6010
  witness := ⟨#[5, 0, 4, 1, 3, 2], #[1, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10832 in the degree row witness data. -/
noncomputable def m10832 : CheckedMaskMove where
  level := 4
  source := 32037
  destination := 6010
  witness := ⟨#[5, 1, 3, 0, 4, 2], #[3, 1, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10833 in the degree row witness data. -/
noncomputable def m10833 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[1, 4, 3, 5, 2, 0], #[5, 0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10834 in the degree row witness data. -/
noncomputable def m10834 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[1, 5, 2, 4, 3, 0], #[5, 0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10835 in the degree row witness data. -/
noncomputable def m10835 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10836 in the degree row witness data. -/
noncomputable def m10836 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[2, 5, 1, 3, 4, 0], #[5, 2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10837 in the degree row witness data. -/
noncomputable def m10837 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[3, 4, 1, 2, 5, 0], #[5, 2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10838 in the degree row witness data. -/
noncomputable def m10838 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[4, 1, 5, 3, 2, 0], #[5, 1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10839 in the degree row witness data. -/
noncomputable def m10839 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[4, 3, 2, 1, 5, 0], #[5, 3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10840 in the degree row witness data. -/
noncomputable def m10840 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[5, 1, 4, 2, 3, 0], #[5, 1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10841 in the degree row witness data. -/
noncomputable def m10841 : CheckedMaskMove where
  level := 4
  source := 32053
  destination := 7071
  witness := ⟨#[5, 2, 3, 1, 4, 0], #[5, 3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10842 in the degree row witness data. -/
noncomputable def m10842 : CheckedMaskMove where
  level := 4
  source := 15421
  destination := 2014
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10843 in the degree row witness data. -/
noncomputable def m10843 : CheckedMaskMove where
  level := 4
  source := 15421
  destination := 2014
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10844 in the degree row witness data. -/
noncomputable def m10844 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10845 in the degree row witness data. -/
noncomputable def m10845 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10846 in the degree row witness data. -/
noncomputable def m10846 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10847 in the degree row witness data. -/
noncomputable def m10847 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[1, 4, 3, 5, 2, 0], #[5, 0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10848 in the degree row witness data. -/
noncomputable def m10848 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10849 in the degree row witness data. -/
noncomputable def m10849 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10850 in the degree row witness data. -/
noncomputable def m10850 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[3, 2, 5, 4, 0, 1], #[4, 5, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10851 in the degree row witness data. -/
noncomputable def m10851 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[4, 1, 2, 0, 3, 5], #[3, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10852 in the degree row witness data. -/
noncomputable def m10852 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10853 in the degree row witness data. -/
noncomputable def m10853 : CheckedMaskMove where
  level := 4
  source := 15661
  destination := 7100
  witness := ⟨#[5, 0, 4, 2, 1, 3], #[1, 4, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10854 in the degree row witness data. -/
noncomputable def m10854 : CheckedMaskMove where
  level := 4
  source := 15677
  destination := 7101
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10855 in the degree row witness data. -/
noncomputable def m10855 : CheckedMaskMove where
  level := 4
  source := 15677
  destination := 7101
  witness := ⟨#[1, 4, 3, 5, 2, 0], #[5, 0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10856 in the degree row witness data. -/
noncomputable def m10856 : CheckedMaskMove where
  level := 4
  source := 15781
  destination := 2014
  witness := ⟨#[5, 0, 2, 1, 3, 4], #[1, 3, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10857 in the degree row witness data. -/
noncomputable def m10857 : CheckedMaskMove where
  level := 4
  source := 15781
  destination := 2014
  witness := ⟨#[5, 0, 2, 1, 4, 3], #[1, 3, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10858 in the degree row witness data. -/
noncomputable def m10858 : CheckedMaskMove where
  level := 4
  source := 15797
  destination := 7101
  witness := ⟨#[4, 1, 5, 3, 2, 0], #[5, 1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10859 in the degree row witness data. -/
noncomputable def m10859 : CheckedMaskMove where
  level := 4
  source := 15797
  destination := 7101
  witness := ⟨#[5, 0, 4, 2, 3, 1], #[1, 5, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10860 in the degree row witness data. -/
noncomputable def m10860 : CheckedMaskMove where
  level := 4
  source := 31805
  destination := 6014
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10861 in the degree row witness data. -/
noncomputable def m10861 : CheckedMaskMove where
  level := 4
  source := 31805
  destination := 6014
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10862 in the degree row witness data. -/
noncomputable def m10862 : CheckedMaskMove where
  level := 4
  source := 32045
  destination := 7101
  witness := ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10863 in the degree row witness data. -/
noncomputable def m10863 : CheckedMaskMove where
  level := 4
  source := 32045
  destination := 7101
  witness := ⟨#[3, 2, 5, 4, 0, 1], #[4, 5, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10864 in the degree row witness data. -/
noncomputable def m10864 : CheckedMaskMove where
  level := 4
  source := 32061
  destination := 7103
  witness := ⟨#[1, 4, 3, 5, 2, 0], #[5, 0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10865 in the degree row witness data. -/
noncomputable def m10865 : CheckedMaskMove where
  level := 4
  source := 32061
  destination := 7103
  witness := ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10866 in the degree row witness data. -/
noncomputable def m10866 : CheckedMaskMove where
  level := 4
  source := 32165
  destination := 6014
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10867 in the degree row witness data. -/
noncomputable def m10867 : CheckedMaskMove where
  level := 4
  source := 32165
  destination := 6014
  witness := ⟨#[5, 0, 4, 1, 3, 2], #[1, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10868 in the degree row witness data. -/
noncomputable def m10868 : CheckedMaskMove where
  level := 4
  source := 32181
  destination := 7103
  witness := ⟨#[3, 2, 5, 4, 1, 0], #[5, 4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10869 in the degree row witness data. -/
noncomputable def m10869 : CheckedMaskMove where
  level := 4
  source := 32181
  destination := 7103
  witness := ⟨#[4, 1, 5, 3, 2, 0], #[5, 1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10870 in the degree row witness data. -/
noncomputable def m10870 : CheckedMaskMove where
  level := 4
  source := 15805
  destination := 7166
  witness := ⟨#[2, 3, 4, 5, 0, 1], #[4, 5, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10871 in the degree row witness data. -/
noncomputable def m10871 : CheckedMaskMove where
  level := 4
  source := 15805
  destination := 7166
  witness := ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10872 in the degree row witness data. -/
noncomputable def m10872 : CheckedMaskMove where
  level := 4
  source := 15805
  destination := 7166
  witness := ⟨#[3, 2, 5, 4, 0, 1], #[4, 5, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10873 in the degree row witness data. -/
noncomputable def m10873 : CheckedMaskMove where
  level := 4
  source := 15805
  destination := 7166
  witness := ⟨#[3, 2, 5, 4, 1, 0], #[5, 4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10874 in the degree row witness data. -/
noncomputable def m10874 : CheckedMaskMove where
  level := 4
  source := 32189
  destination := 7167
  witness := ⟨#[2, 3, 4, 5, 0, 1], #[4, 5, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10875 in the degree row witness data. -/
noncomputable def m10875 : CheckedMaskMove where
  level := 4
  source := 32189
  destination := 7167
  witness := ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10876 in the degree row witness data. -/
noncomputable def m10876 : CheckedMaskMove where
  level := 4
  source := 32189
  destination := 7167
  witness := ⟨#[3, 2, 5, 4, 0, 1], #[4, 5, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10877 in the degree row witness data. -/
noncomputable def m10877 : CheckedMaskMove where
  level := 4
  source := 32189
  destination := 7167
  witness := ⟨#[3, 2, 5, 4, 1, 0], #[5, 4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 10878 in the degree row witness data. -/
noncomputable def m10878 : CheckedMaskMove where
  level := 3
  source := 1003
  destination := 495
  witness := ⟨#[2, 4, 3, 1, 0], #[4, 3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
