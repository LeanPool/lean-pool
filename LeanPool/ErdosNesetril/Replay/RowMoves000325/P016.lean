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

/- ENReplay.RowMoves000325.P016 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 6400 in the degree row witness data. -/
noncomputable def m6400 : CheckedMaskMove where
  level := 5
  source := 1832963
  destination := 58999
  witness := ⟨#[3, 4, 0, 2, 6, 5, 1], #[2, 6, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6401 in the degree row witness data. -/
noncomputable def m6401 : CheckedMaskMove where
  level := 5
  source := 1833475
  destination := 113982
  witness := ⟨#[6, 1, 0, 2, 5, 4, 3], #[2, 1, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6402 in the degree row witness data. -/
noncomputable def m6402 : CheckedMaskMove where
  level := 5
  source := 1898499
  destination := 42415
  witness := ⟨#[2, 5, 0, 6, 1, 3, 4], #[2, 4, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6403 in the degree row witness data. -/
noncomputable def m6403 : CheckedMaskMove where
  level := 5
  source := 1899011
  destination := 44477
  witness := ⟨#[5, 2, 0, 6, 1, 3, 4], #[2, 4, 1, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6404 in the degree row witness data. -/
noncomputable def m6404 : CheckedMaskMove where
  level := 5
  source := 1964035
  destination := 58999
  witness := ⟨#[3, 4, 0, 5, 1, 2, 6], #[2, 4, 5, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6405 in the degree row witness data. -/
noncomputable def m6405 : CheckedMaskMove where
  level := 5
  source := 1964035
  destination := 58999
  witness := ⟨#[3, 4, 0, 5, 2, 1, 6], #[2, 5, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6406 in the degree row witness data. -/
noncomputable def m6406 : CheckedMaskMove where
  level := 5
  source := 1964035
  destination := 58999
  witness := ⟨#[3, 4, 0, 6, 2, 1, 5], #[2, 5, 4, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6407 in the degree row witness data. -/
noncomputable def m6407 : CheckedMaskMove where
  level := 5
  source := 1964547
  destination := 59131
  witness := ⟨#[3, 4, 1, 5, 2, 0, 6], #[5, 2, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6408 in the degree row witness data. -/
noncomputable def m6408 : CheckedMaskMove where
  level := 5
  source := 1964547
  destination := 59131
  witness := ⟨#[4, 3, 0, 5, 2, 1, 6], #[2, 5, 4, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6409 in the degree row witness data. -/
noncomputable def m6409 : CheckedMaskMove where
  level := 5
  source := 2029571
  destination := 58999
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6410 in the degree row witness data. -/
noncomputable def m6410 : CheckedMaskMove where
  level := 5
  source := 2029571
  destination := 58999
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6411 in the degree row witness data. -/
noncomputable def m6411 : CheckedMaskMove where
  level := 5
  source := 2029571
  destination := 58999
  witness := ⟨#[3, 4, 0, 6, 1, 5, 2], #[2, 4, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6412 in the degree row witness data. -/
noncomputable def m6412 : CheckedMaskMove where
  level := 5
  source := 2029571
  destination := 58999
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6413 in the degree row witness data. -/
noncomputable def m6413 : CheckedMaskMove where
  level := 5
  source := 2030083
  destination := 113982
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6414 in the degree row witness data. -/
noncomputable def m6414 : CheckedMaskMove where
  level := 5
  source := 2095107
  destination := 375777
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6415 in the degree row witness data. -/
noncomputable def m6415 : CheckedMaskMove where
  level := 5
  source := 2095107
  destination := 375777
  witness := ⟨#[0, 6, 1, 2, 4, 3, 5], #[0, 2, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6416 in the degree row witness data. -/
noncomputable def m6416 : CheckedMaskMove where
  level := 5
  source := 2095107
  destination := 375777
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6417 in the degree row witness data. -/
noncomputable def m6417 : CheckedMaskMove where
  level := 5
  source := 2095107
  destination := 375777
  witness := ⟨#[0, 6, 1, 3, 4, 2, 5], #[0, 2, 5, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6418 in the degree row witness data. -/
noncomputable def m6418 : CheckedMaskMove where
  level := 5
  source := 2095107
  destination := 375777
  witness := ⟨#[0, 6, 1, 4, 5, 2, 3], #[0, 2, 5, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6419 in the degree row witness data. -/
noncomputable def m6419 : CheckedMaskMove where
  level := 5
  source := 2095619
  destination := 375934
  witness := ⟨#[1, 6, 2, 3, 4, 0, 5], #[5, 0, 2, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6420 in the degree row witness data. -/
noncomputable def m6420 : CheckedMaskMove where
  level := 5
  source := 2095619
  destination := 375934
  witness := ⟨#[6, 1, 0, 3, 4, 2, 5], #[2, 1, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6421 in the degree row witness data. -/
noncomputable def m6421 : CheckedMaskMove where
  level := 5
  source := 1112707
  destination := 42238
  witness := ⟨#[6, 1, 0, 2, 5, 3, 4], #[2, 1, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6422 in the degree row witness data. -/
noncomputable def m6422 : CheckedMaskMove where
  level := 5
  source := 1178243
  destination := 44283
  witness := ⟨#[4, 3, 0, 1, 6, 2, 5], #[2, 3, 5, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6423 in the degree row witness data. -/
noncomputable def m6423 : CheckedMaskMove where
  level := 5
  source := 1243779
  destination := 44413
  witness := ⟨#[5, 2, 0, 1, 6, 3, 4], #[2, 3, 1, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6424 in the degree row witness data. -/
noncomputable def m6424 : CheckedMaskMove where
  level := 5
  source := 1309315
  destination := 44541
  witness := ⟨#[5, 2, 0, 1, 6, 3, 4], #[2, 3, 1, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6425 in the degree row witness data. -/
noncomputable def m6425 : CheckedMaskMove where
  level := 5
  source := 1374851
  destination := 44413
  witness := ⟨#[5, 2, 0, 3, 4, 1, 6], #[2, 5, 1, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6426 in the degree row witness data. -/
noncomputable def m6426 : CheckedMaskMove where
  level := 5
  source := 1440387
  destination := 44541
  witness := ⟨#[5, 2, 0, 3, 4, 1, 6], #[2, 5, 1, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6427 in the degree row witness data. -/
noncomputable def m6427 : CheckedMaskMove where
  level := 5
  source := 1505923
  destination := 61115
  witness := ⟨#[4, 3, 0, 1, 5, 2, 6], #[2, 3, 5, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6428 in the degree row witness data. -/
noncomputable def m6428 : CheckedMaskMove where
  level := 5
  source := 1571459
  destination := 61179
  witness := ⟨#[4, 3, 0, 1, 5, 2, 6], #[2, 3, 5, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6429 in the degree row witness data. -/
noncomputable def m6429 : CheckedMaskMove where
  level := 5
  source := 1636995
  destination := 44862
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6430 in the degree row witness data. -/
noncomputable def m6430 : CheckedMaskMove where
  level := 5
  source := 1702531
  destination := 111998
  witness := ⟨#[6, 1, 0, 2, 5, 4, 3], #[2, 1, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6431 in the degree row witness data. -/
noncomputable def m6431 : CheckedMaskMove where
  level := 5
  source := 1768067
  destination := 48830
  witness := ⟨#[6, 1, 0, 3, 4, 5, 2], #[2, 1, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6432 in the degree row witness data. -/
noncomputable def m6432 : CheckedMaskMove where
  level := 5
  source := 1833603
  destination := 114046
  witness := ⟨#[6, 1, 0, 2, 5, 4, 3], #[2, 1, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6433 in the degree row witness data. -/
noncomputable def m6433 : CheckedMaskMove where
  level := 5
  source := 1899139
  destination := 48830
  witness := ⟨#[6, 1, 0, 5, 2, 3, 4], #[2, 1, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6434 in the degree row witness data. -/
noncomputable def m6434 : CheckedMaskMove where
  level := 5
  source := 1964675
  destination := 114046
  witness := ⟨#[6, 1, 0, 4, 3, 2, 5], #[2, 1, 5, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6435 in the degree row witness data. -/
noncomputable def m6435 : CheckedMaskMove where
  level := 5
  source := 2030211
  destination := 114494
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6436 in the degree row witness data. -/
noncomputable def m6436 : CheckedMaskMove where
  level := 5
  source := 2095747
  destination := 376062
  witness := ⟨#[6, 1, 0, 2, 4, 3, 5], #[2, 1, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6437 in the degree row witness data. -/
noncomputable def m6437 : CheckedMaskMove where
  level := 4
  source := 19655
  destination := 5941
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6438 in the degree row witness data. -/
noncomputable def m6438 : CheckedMaskMove where
  level := 4
  source := 19655
  destination := 5941
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6439 in the degree row witness data. -/
noncomputable def m6439 : CheckedMaskMove where
  level := 4
  source := 27847
  destination := 7100
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6440 in the degree row witness data. -/
noncomputable def m6440 : CheckedMaskMove where
  level := 4
  source := 27847
  destination := 7100
  witness := ⟨#[2, 5, 3, 1, 0, 4], #[4, 3, 0, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6441 in the degree row witness data. -/
noncomputable def m6441 : CheckedMaskMove where
  level := 4
  source := 27847
  destination := 7100
  witness := ⟨#[3, 0, 2, 4, 5, 1], #[1, 5, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6442 in the degree row witness data. -/
noncomputable def m6442 : CheckedMaskMove where
  level := 4
  source := 27847
  destination := 7100
  witness := ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6443 in the degree row witness data. -/
noncomputable def m6443 : CheckedMaskMove where
  level := 4
  source := 27847
  destination := 7100
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6444 in the degree row witness data. -/
noncomputable def m6444 : CheckedMaskMove where
  level := 4
  source := 24195
  destination := 957
  witness := ⟨#[2, 3, 1, 4, 0, 5], #[4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6445 in the degree row witness data. -/
noncomputable def m6445 : CheckedMaskMove where
  level := 4
  source := 24195
  destination := 957
  witness := ⟨#[2, 3, 1, 5, 0, 4], #[4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6446 in the degree row witness data. -/
noncomputable def m6446 : CheckedMaskMove where
  level := 4
  source := 24195
  destination := 957
  witness := ⟨#[3, 2, 0, 5, 1, 4], #[2, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6447 in the degree row witness data. -/
noncomputable def m6447 : CheckedMaskMove where
  level := 4
  source := 28295
  destination := 6010
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6448 in the degree row witness data. -/
noncomputable def m6448 : CheckedMaskMove where
  level := 4
  source := 32387
  destination := 5950
  witness := ⟨#[1, 5, 2, 3, 0, 4], #[4, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6449 in the degree row witness data. -/
noncomputable def m6449 : CheckedMaskMove where
  level := 4
  source := 32387
  destination := 5950
  witness := ⟨#[1, 5, 2, 4, 0, 3], #[4, 0, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6450 in the degree row witness data. -/
noncomputable def m6450 : CheckedMaskMove where
  level := 4
  source := 32387
  destination := 5950
  witness := ⟨#[5, 1, 0, 4, 2, 3], #[2, 1, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6451 in the degree row witness data. -/
noncomputable def m6451 : CheckedMaskMove where
  level := 4
  source := 28355
  destination := 2014
  witness := ⟨#[5, 1, 0, 4, 3, 2], #[2, 1, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6452 in the degree row witness data. -/
noncomputable def m6452 : CheckedMaskMove where
  level := 4
  source := 32451
  destination := 6014
  witness := ⟨#[5, 1, 0, 3, 2, 4], #[2, 1, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6453 in the degree row witness data. -/
noncomputable def m6453 : CheckedMaskMove where
  level := 5
  source := 1112707
  destination := 42238
  witness := ⟨#[6, 1, 0, 3, 4, 2, 5], #[2, 1, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6454 in the degree row witness data. -/
noncomputable def m6454 : CheckedMaskMove where
  level := 5
  source := 1178243
  destination := 44283
  witness := ⟨#[4, 3, 0, 2, 5, 1, 6], #[2, 5, 3, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6455 in the degree row witness data. -/
noncomputable def m6455 : CheckedMaskMove where
  level := 5
  source := 1505923
  destination := 61115
  witness := ⟨#[4, 3, 0, 1, 6, 2, 5], #[2, 3, 5, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6456 in the degree row witness data. -/
noncomputable def m6456 : CheckedMaskMove where
  level := 5
  source := 1505923
  destination := 61115
  witness := ⟨#[4, 3, 0, 2, 5, 1, 6], #[2, 5, 3, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6457 in the degree row witness data. -/
noncomputable def m6457 : CheckedMaskMove where
  level := 5
  source := 1571459
  destination := 61179
  witness := ⟨#[4, 3, 0, 1, 6, 2, 5], #[2, 3, 5, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6458 in the degree row witness data. -/
noncomputable def m6458 : CheckedMaskMove where
  level := 5
  source := 1571459
  destination := 61179
  witness := ⟨#[4, 3, 0, 2, 5, 1, 6], #[2, 5, 3, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6459 in the degree row witness data. -/
noncomputable def m6459 : CheckedMaskMove where
  level := 5
  source := 1636995
  destination := 44862
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6460 in the degree row witness data. -/
noncomputable def m6460 : CheckedMaskMove where
  level := 5
  source := 1702531
  destination := 111998
  witness := ⟨#[6, 1, 0, 4, 3, 2, 5], #[2, 1, 5, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6461 in the degree row witness data. -/
noncomputable def m6461 : CheckedMaskMove where
  level := 5
  source := 2030211
  destination := 114494
  witness := ⟨#[6, 1, 0, 4, 3, 5, 2], #[2, 1, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6462 in the degree row witness data. -/
noncomputable def m6462 : CheckedMaskMove where
  level := 5
  source := 2030211
  destination := 114494
  witness := ⟨#[6, 1, 0, 5, 2, 4, 3], #[2, 1, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6463 in the degree row witness data. -/
noncomputable def m6463 : CheckedMaskMove where
  level := 5
  source := 2095747
  destination := 376062
  witness := ⟨#[6, 1, 0, 2, 5, 3, 4], #[2, 1, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6464 in the degree row witness data. -/
noncomputable def m6464 : CheckedMaskMove where
  level := 5
  source := 2095747
  destination := 376062
  witness := ⟨#[6, 1, 0, 3, 4, 2, 5], #[2, 1, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6465 in the degree row witness data. -/
noncomputable def m6465 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6466 in the degree row witness data. -/
noncomputable def m6466 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6467 in the degree row witness data. -/
noncomputable def m6467 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6468 in the degree row witness data. -/
noncomputable def m6468 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 2, 0], #[2, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6469 in the degree row witness data. -/
noncomputable def m6469 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[2, 0, 1], #[1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6470 in the degree row witness data. -/
noncomputable def m6470 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[2, 1, 0], #[2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6471 in the degree row witness data. -/
noncomputable def m6471 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6472 in the degree row witness data. -/
noncomputable def m6472 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6473 in the degree row witness data. -/
noncomputable def m6473 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6474 in the degree row witness data. -/
noncomputable def m6474 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6475 in the degree row witness data. -/
noncomputable def m6475 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6476 in the degree row witness data. -/
noncomputable def m6476 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6477 in the degree row witness data. -/
noncomputable def m6477 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6478 in the degree row witness data. -/
noncomputable def m6478 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6479 in the degree row witness data. -/
noncomputable def m6479 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6480 in the degree row witness data. -/
noncomputable def m6480 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6481 in the degree row witness data. -/
noncomputable def m6481 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6482 in the degree row witness data. -/
noncomputable def m6482 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6483 in the degree row witness data. -/
noncomputable def m6483 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6484 in the degree row witness data. -/
noncomputable def m6484 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[1, 3, 0, 2], #[2, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6485 in the degree row witness data. -/
noncomputable def m6485 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6486 in the degree row witness data. -/
noncomputable def m6486 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6487 in the degree row witness data. -/
noncomputable def m6487 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6488 in the degree row witness data. -/
noncomputable def m6488 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6489 in the degree row witness data. -/
noncomputable def m6489 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6490 in the degree row witness data. -/
noncomputable def m6490 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6491 in the degree row witness data. -/
noncomputable def m6491 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6492 in the degree row witness data. -/
noncomputable def m6492 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6493 in the degree row witness data. -/
noncomputable def m6493 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6494 in the degree row witness data. -/
noncomputable def m6494 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6495 in the degree row witness data. -/
noncomputable def m6495 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6496 in the degree row witness data. -/
noncomputable def m6496 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6497 in the degree row witness data. -/
noncomputable def m6497 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 3, 0, 2], #[2, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6498 in the degree row witness data. -/
noncomputable def m6498 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6499 in the degree row witness data. -/
noncomputable def m6499 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6500 in the degree row witness data. -/
noncomputable def m6500 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6501 in the degree row witness data. -/
noncomputable def m6501 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6502 in the degree row witness data. -/
noncomputable def m6502 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6503 in the degree row witness data. -/
noncomputable def m6503 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6504 in the degree row witness data. -/
noncomputable def m6504 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 1, 2, 0], #[3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6505 in the degree row witness data. -/
noncomputable def m6505 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6506 in the degree row witness data. -/
noncomputable def m6506 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6507 in the degree row witness data. -/
noncomputable def m6507 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6508 in the degree row witness data. -/
noncomputable def m6508 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6509 in the degree row witness data. -/
noncomputable def m6509 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6510 in the degree row witness data. -/
noncomputable def m6510 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6511 in the degree row witness data. -/
noncomputable def m6511 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6512 in the degree row witness data. -/
noncomputable def m6512 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6513 in the degree row witness data. -/
noncomputable def m6513 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6514 in the degree row witness data. -/
noncomputable def m6514 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6515 in the degree row witness data. -/
noncomputable def m6515 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6516 in the degree row witness data. -/
noncomputable def m6516 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6517 in the degree row witness data. -/
noncomputable def m6517 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6518 in the degree row witness data. -/
noncomputable def m6518 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6519 in the degree row witness data. -/
noncomputable def m6519 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6520 in the degree row witness data. -/
noncomputable def m6520 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6521 in the degree row witness data. -/
noncomputable def m6521 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6522 in the degree row witness data. -/
noncomputable def m6522 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6523 in the degree row witness data. -/
noncomputable def m6523 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6524 in the degree row witness data. -/
noncomputable def m6524 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6525 in the degree row witness data. -/
noncomputable def m6525 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6526 in the degree row witness data. -/
noncomputable def m6526 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6527 in the degree row witness data. -/
noncomputable def m6527 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6528 in the degree row witness data. -/
noncomputable def m6528 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6529 in the degree row witness data. -/
noncomputable def m6529 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6530 in the degree row witness data. -/
noncomputable def m6530 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6531 in the degree row witness data. -/
noncomputable def m6531 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6532 in the degree row witness data. -/
noncomputable def m6532 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6533 in the degree row witness data. -/
noncomputable def m6533 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6534 in the degree row witness data. -/
noncomputable def m6534 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6535 in the degree row witness data. -/
noncomputable def m6535 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6536 in the degree row witness data. -/
noncomputable def m6536 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6537 in the degree row witness data. -/
noncomputable def m6537 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6538 in the degree row witness data. -/
noncomputable def m6538 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6539 in the degree row witness data. -/
noncomputable def m6539 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6540 in the degree row witness data. -/
noncomputable def m6540 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6541 in the degree row witness data. -/
noncomputable def m6541 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6542 in the degree row witness data. -/
noncomputable def m6542 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6543 in the degree row witness data. -/
noncomputable def m6543 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6544 in the degree row witness data. -/
noncomputable def m6544 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6545 in the degree row witness data. -/
noncomputable def m6545 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6546 in the degree row witness data. -/
noncomputable def m6546 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6547 in the degree row witness data. -/
noncomputable def m6547 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6548 in the degree row witness data. -/
noncomputable def m6548 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6549 in the degree row witness data. -/
noncomputable def m6549 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6550 in the degree row witness data. -/
noncomputable def m6550 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6551 in the degree row witness data. -/
noncomputable def m6551 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6552 in the degree row witness data. -/
noncomputable def m6552 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6553 in the degree row witness data. -/
noncomputable def m6553 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6554 in the degree row witness data. -/
noncomputable def m6554 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6555 in the degree row witness data. -/
noncomputable def m6555 : CheckedMaskMove where
  level := 4
  source := 183
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6556 in the degree row witness data. -/
noncomputable def m6556 : CheckedMaskMove where
  level := 4
  source := 183
  destination := 123
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6557 in the degree row witness data. -/
noncomputable def m6557 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6558 in the degree row witness data. -/
noncomputable def m6558 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6559 in the degree row witness data. -/
noncomputable def m6559 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6560 in the degree row witness data. -/
noncomputable def m6560 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6561 in the degree row witness data. -/
noncomputable def m6561 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6562 in the degree row witness data. -/
noncomputable def m6562 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6563 in the degree row witness data. -/
noncomputable def m6563 : CheckedMaskMove where
  level := 4
  source := 4279
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6564 in the degree row witness data. -/
noncomputable def m6564 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6565 in the degree row witness data. -/
noncomputable def m6565 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6566 in the degree row witness data. -/
noncomputable def m6566 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6567 in the degree row witness data. -/
noncomputable def m6567 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6568 in the degree row witness data. -/
noncomputable def m6568 : CheckedMaskMove where
  level := 4
  source := 8375
  destination := 761
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6569 in the degree row witness data. -/
noncomputable def m6569 : CheckedMaskMove where
  level := 4
  source := 8375
  destination := 761
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6570 in the degree row witness data. -/
noncomputable def m6570 : CheckedMaskMove where
  level := 4
  source := 12351
  destination := 927
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6571 in the degree row witness data. -/
noncomputable def m6571 : CheckedMaskMove where
  level := 4
  source := 12351
  destination := 927
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6572 in the degree row witness data. -/
noncomputable def m6572 : CheckedMaskMove where
  level := 4
  source := 12471
  destination := 1883
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6573 in the degree row witness data. -/
noncomputable def m6573 : CheckedMaskMove where
  level := 4
  source := 12471
  destination := 1883
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6574 in the degree row witness data. -/
noncomputable def m6574 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6575 in the degree row witness data. -/
noncomputable def m6575 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 2, 0, 1], #[2, 3, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6576 in the degree row witness data. -/
noncomputable def m6576 : CheckedMaskMove where
  level := 3
  source := 115
  destination := 31
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6577 in the degree row witness data. -/
noncomputable def m6577 : CheckedMaskMove where
  level := 3
  source := 115
  destination := 31
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6578 in the degree row witness data. -/
noncomputable def m6578 : CheckedMaskMove where
  level := 3
  source := 115
  destination := 31
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6579 in the degree row witness data. -/
noncomputable def m6579 : CheckedMaskMove where
  level := 3
  source := 115
  destination := 31
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6580 in the degree row witness data. -/
noncomputable def m6580 : CheckedMaskMove where
  level := 3
  source := 123
  destination := 63
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6581 in the degree row witness data. -/
noncomputable def m6581 : CheckedMaskMove where
  level := 3
  source := 123
  destination := 63
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6582 in the degree row witness data. -/
noncomputable def m6582 : CheckedMaskMove where
  level := 3
  source := 307
  destination := 59
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6583 in the degree row witness data. -/
noncomputable def m6583 : CheckedMaskMove where
  level := 3
  source := 307
  destination := 59
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6584 in the degree row witness data. -/
noncomputable def m6584 : CheckedMaskMove where
  level := 3
  source := 315
  destination := 187
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6585 in the degree row witness data. -/
noncomputable def m6585 : CheckedMaskMove where
  level := 3
  source := 315
  destination := 187
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6586 in the degree row witness data. -/
noncomputable def m6586 : CheckedMaskMove where
  level := 3
  source := 371
  destination := 63
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6587 in the degree row witness data. -/
noncomputable def m6587 : CheckedMaskMove where
  level := 3
  source := 371
  destination := 63
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6588 in the degree row witness data. -/
noncomputable def m6588 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6589 in the degree row witness data. -/
noncomputable def m6589 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6590 in the degree row witness data. -/
noncomputable def m6590 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6591 in the degree row witness data. -/
noncomputable def m6591 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6592 in the degree row witness data. -/
noncomputable def m6592 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6593 in the degree row witness data. -/
noncomputable def m6593 : CheckedMaskMove where
  level := 3
  source := 379
  destination := 191
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6594 in the degree row witness data. -/
noncomputable def m6594 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6595 in the degree row witness data. -/
noncomputable def m6595 : CheckedMaskMove where
  level := 3
  source := 571
  destination := 221
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6596 in the degree row witness data. -/
noncomputable def m6596 : CheckedMaskMove where
  level := 3
  source := 571
  destination := 221
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6597 in the degree row witness data. -/
noncomputable def m6597 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6598 in the degree row witness data. -/
noncomputable def m6598 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6599 in the degree row witness data. -/
noncomputable def m6599 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6600 in the degree row witness data. -/
noncomputable def m6600 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6601 in the degree row witness data. -/
noncomputable def m6601 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6602 in the degree row witness data. -/
noncomputable def m6602 : CheckedMaskMove where
  level := 3
  source := 635
  destination := 223
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6603 in the degree row witness data. -/
noncomputable def m6603 : CheckedMaskMove where
  level := 3
  source := 635
  destination := 223
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6604 in the degree row witness data. -/
noncomputable def m6604 : CheckedMaskMove where
  level := 3
  source := 819
  destination := 221
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6605 in the degree row witness data. -/
noncomputable def m6605 : CheckedMaskMove where
  level := 3
  source := 819
  destination := 221
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6606 in the degree row witness data. -/
noncomputable def m6606 : CheckedMaskMove where
  level := 3
  source := 827
  destination := 254
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6607 in the degree row witness data. -/
noncomputable def m6607 : CheckedMaskMove where
  level := 3
  source := 827
  destination := 254
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6608 in the degree row witness data. -/
noncomputable def m6608 : CheckedMaskMove where
  level := 3
  source := 827
  destination := 254
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6609 in the degree row witness data. -/
noncomputable def m6609 : CheckedMaskMove where
  level := 3
  source := 827
  destination := 254
  witness := ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6610 in the degree row witness data. -/
noncomputable def m6610 : CheckedMaskMove where
  level := 3
  source := 883
  destination := 223
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6611 in the degree row witness data. -/
noncomputable def m6611 : CheckedMaskMove where
  level := 3
  source := 883
  destination := 223
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6612 in the degree row witness data. -/
noncomputable def m6612 : CheckedMaskMove where
  level := 3
  source := 891
  destination := 255
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6613 in the degree row witness data. -/
noncomputable def m6613 : CheckedMaskMove where
  level := 3
  source := 891
  destination := 255
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6614 in the degree row witness data. -/
noncomputable def m6614 : CheckedMaskMove where
  level := 3
  source := 891
  destination := 255
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6615 in the degree row witness data. -/
noncomputable def m6615 : CheckedMaskMove where
  level := 3
  source := 891
  destination := 255
  witness := ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6616 in the degree row witness data. -/
noncomputable def m6616 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6617 in the degree row witness data. -/
noncomputable def m6617 : CheckedMaskMove where
  level := 4
  source := 243
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6618 in the degree row witness data. -/
noncomputable def m6618 : CheckedMaskMove where
  level := 4
  source := 4159
  destination := 671
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6619 in the degree row witness data. -/
noncomputable def m6619 : CheckedMaskMove where
  level := 4
  source := 4219
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6620 in the degree row witness data. -/
noncomputable def m6620 : CheckedMaskMove where
  level := 4
  source := 4339
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6621 in the degree row witness data. -/
noncomputable def m6621 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6622 in the degree row witness data. -/
noncomputable def m6622 : CheckedMaskMove where
  level := 4
  source := 8435
  destination := 701
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6623 in the degree row witness data. -/
noncomputable def m6623 : CheckedMaskMove where
  level := 4
  source := 12411
  destination := 958
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6624 in the degree row witness data. -/
noncomputable def m6624 : CheckedMaskMove where
  level := 4
  source := 12531
  destination := 1883
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6625 in the degree row witness data. -/
noncomputable def m6625 : CheckedMaskMove where
  level := 4
  source := 12531
  destination := 1883
  witness := ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6626 in the degree row witness data. -/
noncomputable def m6626 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6627 in the degree row witness data. -/
noncomputable def m6627 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6628 in the degree row witness data. -/
noncomputable def m6628 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6629 in the degree row witness data. -/
noncomputable def m6629 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6630 in the degree row witness data. -/
noncomputable def m6630 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6631 in the degree row witness data. -/
noncomputable def m6631 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6632 in the degree row witness data. -/
noncomputable def m6632 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6633 in the degree row witness data. -/
noncomputable def m6633 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6634 in the degree row witness data. -/
noncomputable def m6634 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6635 in the degree row witness data. -/
noncomputable def m6635 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6636 in the degree row witness data. -/
noncomputable def m6636 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6637 in the degree row witness data. -/
noncomputable def m6637 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6638 in the degree row witness data. -/
noncomputable def m6638 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6639 in the degree row witness data. -/
noncomputable def m6639 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6640 in the degree row witness data. -/
noncomputable def m6640 : CheckedMaskMove where
  level := 3
  source := 155
  destination := 59
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6641 in the degree row witness data. -/
noncomputable def m6641 : CheckedMaskMove where
  level := 3
  source := 155
  destination := 59
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6642 in the degree row witness data. -/
noncomputable def m6642 : CheckedMaskMove where
  level := 3
  source := 211
  destination := 59
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6643 in the degree row witness data. -/
noncomputable def m6643 : CheckedMaskMove where
  level := 3
  source := 211
  destination := 59
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6644 in the degree row witness data. -/
noncomputable def m6644 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6645 in the degree row witness data. -/
noncomputable def m6645 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6646 in the degree row witness data. -/
noncomputable def m6646 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6647 in the degree row witness data. -/
noncomputable def m6647 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6648 in the degree row witness data. -/
noncomputable def m6648 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6649 in the degree row witness data. -/
noncomputable def m6649 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6650 in the degree row witness data. -/
noncomputable def m6650 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6651 in the degree row witness data. -/
noncomputable def m6651 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6652 in the degree row witness data. -/
noncomputable def m6652 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6653 in the degree row witness data. -/
noncomputable def m6653 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6654 in the degree row witness data. -/
noncomputable def m6654 : CheckedMaskMove where
  level := 3
  source := 403
  destination := 31
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6655 in the degree row witness data. -/
noncomputable def m6655 : CheckedMaskMove where
  level := 3
  source := 403
  destination := 31
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6656 in the degree row witness data. -/
noncomputable def m6656 : CheckedMaskMove where
  level := 3
  source := 403
  destination := 31
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6657 in the degree row witness data. -/
noncomputable def m6657 : CheckedMaskMove where
  level := 3
  source := 411
  destination := 63
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6658 in the degree row witness data. -/
noncomputable def m6658 : CheckedMaskMove where
  level := 3
  source := 411
  destination := 63
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6659 in the degree row witness data. -/
noncomputable def m6659 : CheckedMaskMove where
  level := 3
  source := 467
  destination := 63
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6660 in the degree row witness data. -/
noncomputable def m6660 : CheckedMaskMove where
  level := 3
  source := 467
  destination := 63
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6661 in the degree row witness data. -/
noncomputable def m6661 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6662 in the degree row witness data. -/
noncomputable def m6662 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6663 in the degree row witness data. -/
noncomputable def m6663 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6664 in the degree row witness data. -/
noncomputable def m6664 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6665 in the degree row witness data. -/
noncomputable def m6665 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6666 in the degree row witness data. -/
noncomputable def m6666 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6667 in the degree row witness data. -/
noncomputable def m6667 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6668 in the degree row witness data. -/
noncomputable def m6668 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6669 in the degree row witness data. -/
noncomputable def m6669 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6670 in the degree row witness data. -/
noncomputable def m6670 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6671 in the degree row witness data. -/
noncomputable def m6671 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6672 in the degree row witness data. -/
noncomputable def m6672 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6673 in the degree row witness data. -/
noncomputable def m6673 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6674 in the degree row witness data. -/
noncomputable def m6674 : CheckedMaskMove where
  level := 3
  source := 667
  destination := 221
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6675 in the degree row witness data. -/
noncomputable def m6675 : CheckedMaskMove where
  level := 3
  source := 667
  destination := 221
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6676 in the degree row witness data. -/
noncomputable def m6676 : CheckedMaskMove where
  level := 3
  source := 723
  destination := 221
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6677 in the degree row witness data. -/
noncomputable def m6677 : CheckedMaskMove where
  level := 3
  source := 723
  destination := 221
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6678 in the degree row witness data. -/
noncomputable def m6678 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6679 in the degree row witness data. -/
noncomputable def m6679 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6680 in the degree row witness data. -/
noncomputable def m6680 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6681 in the degree row witness data. -/
noncomputable def m6681 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6682 in the degree row witness data. -/
noncomputable def m6682 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6683 in the degree row witness data. -/
noncomputable def m6683 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6684 in the degree row witness data. -/
noncomputable def m6684 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6685 in the degree row witness data. -/
noncomputable def m6685 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6686 in the degree row witness data. -/
noncomputable def m6686 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6687 in the degree row witness data. -/
noncomputable def m6687 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6688 in the degree row witness data. -/
noncomputable def m6688 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6689 in the degree row witness data. -/
noncomputable def m6689 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6690 in the degree row witness data. -/
noncomputable def m6690 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6691 in the degree row witness data. -/
noncomputable def m6691 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6692 in the degree row witness data. -/
noncomputable def m6692 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6693 in the degree row witness data. -/
noncomputable def m6693 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6694 in the degree row witness data. -/
noncomputable def m6694 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6695 in the degree row witness data. -/
noncomputable def m6695 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6696 in the degree row witness data. -/
noncomputable def m6696 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6697 in the degree row witness data. -/
noncomputable def m6697 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6698 in the degree row witness data. -/
noncomputable def m6698 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6699 in the degree row witness data. -/
noncomputable def m6699 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6700 in the degree row witness data. -/
noncomputable def m6700 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6701 in the degree row witness data. -/
noncomputable def m6701 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6702 in the degree row witness data. -/
noncomputable def m6702 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6703 in the degree row witness data. -/
noncomputable def m6703 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6704 in the degree row witness data. -/
noncomputable def m6704 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6705 in the degree row witness data. -/
noncomputable def m6705 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6706 in the degree row witness data. -/
noncomputable def m6706 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6707 in the degree row witness data. -/
noncomputable def m6707 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6708 in the degree row witness data. -/
noncomputable def m6708 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6709 in the degree row witness data. -/
noncomputable def m6709 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6710 in the degree row witness data. -/
noncomputable def m6710 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6711 in the degree row witness data. -/
noncomputable def m6711 : CheckedMaskMove where
  level := 3
  source := 923
  destination := 223
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6712 in the degree row witness data. -/
noncomputable def m6712 : CheckedMaskMove where
  level := 3
  source := 923
  destination := 223
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6713 in the degree row witness data. -/
noncomputable def m6713 : CheckedMaskMove where
  level := 3
  source := 979
  destination := 223
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6714 in the degree row witness data. -/
noncomputable def m6714 : CheckedMaskMove where
  level := 3
  source := 979
  destination := 223
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6715 in the degree row witness data. -/
noncomputable def m6715 : CheckedMaskMove where
  level := 3
  source := 987
  destination := 255
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6716 in the degree row witness data. -/
noncomputable def m6716 : CheckedMaskMove where
  level := 3
  source := 987
  destination := 255
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6717 in the degree row witness data. -/
noncomputable def m6717 : CheckedMaskMove where
  level := 3
  source := 987
  destination := 255
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6718 in the degree row witness data. -/
noncomputable def m6718 : CheckedMaskMove where
  level := 3
  source := 987
  destination := 255
  witness := ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6719 in the degree row witness data. -/
noncomputable def m6719 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6720 in the degree row witness data. -/
noncomputable def m6720 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6721 in the degree row witness data. -/
noncomputable def m6721 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6722 in the degree row witness data. -/
noncomputable def m6722 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6723 in the degree row witness data. -/
noncomputable def m6723 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6724 in the degree row witness data. -/
noncomputable def m6724 : CheckedMaskMove where
  level := 4
  source := 247
  destination := 247
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6725 in the degree row witness data. -/
noncomputable def m6725 : CheckedMaskMove where
  level := 4
  source := 571
  destination := 123
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6726 in the degree row witness data. -/
noncomputable def m6726 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6727 in the degree row witness data. -/
noncomputable def m6727 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6728 in the degree row witness data. -/
noncomputable def m6728 : CheckedMaskMove where
  level := 4
  source := 4223
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6729 in the degree row witness data. -/
noncomputable def m6729 : CheckedMaskMove where
  level := 4
  source := 4223
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6730 in the degree row witness data. -/
noncomputable def m6730 : CheckedMaskMove where
  level := 4
  source := 4343
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6731 in the degree row witness data. -/
noncomputable def m6731 : CheckedMaskMove where
  level := 4
  source := 4667
  destination := 701
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6732 in the degree row witness data. -/
noncomputable def m6732 : CheckedMaskMove where
  level := 4
  source := 4787
  destination := 1749
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6733 in the degree row witness data. -/
noncomputable def m6733 : CheckedMaskMove where
  level := 4
  source := 4787
  destination := 1749
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6734 in the degree row witness data. -/
noncomputable def m6734 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6735 in the degree row witness data. -/
noncomputable def m6735 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6736 in the degree row witness data. -/
noncomputable def m6736 : CheckedMaskMove where
  level := 4
  source := 8439
  destination := 763
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6737 in the degree row witness data. -/
noncomputable def m6737 : CheckedMaskMove where
  level := 4
  source := 8763
  destination := 701
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6738 in the degree row witness data. -/
noncomputable def m6738 : CheckedMaskMove where
  level := 4
  source := 8883
  destination := 1749
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6739 in the degree row witness data. -/
noncomputable def m6739 : CheckedMaskMove where
  level := 4
  source := 12415
  destination := 959
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6740 in the degree row witness data. -/
noncomputable def m6740 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6741 in the degree row witness data. -/
noncomputable def m6741 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6742 in the degree row witness data. -/
noncomputable def m6742 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6743 in the degree row witness data. -/
noncomputable def m6743 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[2, 0, 4, 1, 5, 3], #[1, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6744 in the degree row witness data. -/
noncomputable def m6744 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6745 in the degree row witness data. -/
noncomputable def m6745 : CheckedMaskMove where
  level := 4
  source := 12859
  destination := 958
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6746 in the degree row witness data. -/
noncomputable def m6746 : CheckedMaskMove where
  level := 4
  source := 12979
  destination := 1916
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6747 in the degree row witness data. -/
noncomputable def m6747 : CheckedMaskMove where
  level := 4
  source := 12979
  destination := 1916
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6748 in the degree row witness data. -/
noncomputable def m6748 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 1, 3, 0], #[3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6749 in the degree row witness data. -/
noncomputable def m6749 : CheckedMaskMove where
  level := 3
  source := 159
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6750 in the degree row witness data. -/
noncomputable def m6750 : CheckedMaskMove where
  level := 3
  source := 159
  destination := 63
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6751 in the degree row witness data. -/
noncomputable def m6751 : CheckedMaskMove where
  level := 3
  source := 215
  destination := 187
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6752 in the degree row witness data. -/
noncomputable def m6752 : CheckedMaskMove where
  level := 3
  source := 215
  destination := 187
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6753 in the degree row witness data. -/
noncomputable def m6753 : CheckedMaskMove where
  level := 3
  source := 403
  destination := 31
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6754 in the degree row witness data. -/
noncomputable def m6754 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6755 in the degree row witness data. -/
noncomputable def m6755 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6756 in the degree row witness data. -/
noncomputable def m6756 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6757 in the degree row witness data. -/
noncomputable def m6757 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6758 in the degree row witness data. -/
noncomputable def m6758 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6759 in the degree row witness data. -/
noncomputable def m6759 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6760 in the degree row witness data. -/
noncomputable def m6760 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6761 in the degree row witness data. -/
noncomputable def m6761 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6762 in the degree row witness data. -/
noncomputable def m6762 : CheckedMaskMove where
  level := 3
  source := 471
  destination := 223
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6763 in the degree row witness data. -/
noncomputable def m6763 : CheckedMaskMove where
  level := 3
  source := 471
  destination := 223
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6764 in the degree row witness data. -/
noncomputable def m6764 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6765 in the degree row witness data. -/
noncomputable def m6765 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6766 in the degree row witness data. -/
noncomputable def m6766 : CheckedMaskMove where
  level := 3
  source := 475
  destination := 191
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6767 in the degree row witness data. -/
noncomputable def m6767 : CheckedMaskMove where
  level := 3
  source := 479
  destination := 255
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6768 in the degree row witness data. -/
noncomputable def m6768 : CheckedMaskMove where
  level := 3
  source := 479
  destination := 255
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6769 in the degree row witness data. -/
noncomputable def m6769 : CheckedMaskMove where
  level := 3
  source := 479
  destination := 255
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6770 in the degree row witness data. -/
noncomputable def m6770 : CheckedMaskMove where
  level := 3
  source := 479
  destination := 255
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6771 in the degree row witness data. -/
noncomputable def m6771 : CheckedMaskMove where
  level := 3
  source := 671
  destination := 223
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6772 in the degree row witness data. -/
noncomputable def m6772 : CheckedMaskMove where
  level := 3
  source := 671
  destination := 223
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6773 in the degree row witness data. -/
noncomputable def m6773 : CheckedMaskMove where
  level := 3
  source := 727
  destination := 254
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6774 in the degree row witness data. -/
noncomputable def m6774 : CheckedMaskMove where
  level := 3
  source := 727
  destination := 254
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6775 in the degree row witness data. -/
noncomputable def m6775 : CheckedMaskMove where
  level := 3
  source := 727
  destination := 254
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6776 in the degree row witness data. -/
noncomputable def m6776 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6777 in the degree row witness data. -/
noncomputable def m6777 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6778 in the degree row witness data. -/
noncomputable def m6778 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6779 in the degree row witness data. -/
noncomputable def m6779 : CheckedMaskMove where
  level := 3
  source := 927
  destination := 255
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6780 in the degree row witness data. -/
noncomputable def m6780 : CheckedMaskMove where
  level := 3
  source := 927
  destination := 255
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6781 in the degree row witness data. -/
noncomputable def m6781 : CheckedMaskMove where
  level := 3
  source := 927
  destination := 255
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6782 in the degree row witness data. -/
noncomputable def m6782 : CheckedMaskMove where
  level := 3
  source := 927
  destination := 255
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6783 in the degree row witness data. -/
noncomputable def m6783 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6784 in the degree row witness data. -/
noncomputable def m6784 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6785 in the degree row witness data. -/
noncomputable def m6785 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6786 in the degree row witness data. -/
noncomputable def m6786 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[2, 4, 0, 3, 1], #[2, 4, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6787 in the degree row witness data. -/
noncomputable def m6787 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6788 in the degree row witness data. -/
noncomputable def m6788 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6789 in the degree row witness data. -/
noncomputable def m6789 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6790 in the degree row witness data. -/
noncomputable def m6790 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6791 in the degree row witness data. -/
noncomputable def m6791 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6792 in the degree row witness data. -/
noncomputable def m6792 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6793 in the degree row witness data. -/
noncomputable def m6793 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6794 in the degree row witness data. -/
noncomputable def m6794 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6795 in the degree row witness data. -/
noncomputable def m6795 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[2, 4, 1, 3, 0], #[4, 2, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6796 in the degree row witness data. -/
noncomputable def m6796 : CheckedMaskMove where
  level := 4
  source := 575
  destination := 127
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6797 in the degree row witness data. -/
noncomputable def m6797 : CheckedMaskMove where
  level := 4
  source := 575
  destination := 127
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6798 in the degree row witness data. -/
noncomputable def m6798 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6799 in the degree row witness data. -/
noncomputable def m6799 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P017 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 6800 in the degree row witness data. -/
noncomputable def m6800 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6801 in the degree row witness data. -/
noncomputable def m6801 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6802 in the degree row witness data. -/
noncomputable def m6802 : CheckedMaskMove where
  level := 4
  source := 4671
  destination := 703
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6803 in the degree row witness data. -/
noncomputable def m6803 : CheckedMaskMove where
  level := 4
  source := 4671
  destination := 703
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6804 in the degree row witness data. -/
noncomputable def m6804 : CheckedMaskMove where
  level := 4
  source := 4791
  destination := 1751
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6805 in the degree row witness data. -/
noncomputable def m6805 : CheckedMaskMove where
  level := 4
  source := 4791
  destination := 1751
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6806 in the degree row witness data. -/
noncomputable def m6806 : CheckedMaskMove where
  level := 4
  source := 8767
  destination := 703
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6807 in the degree row witness data. -/
noncomputable def m6807 : CheckedMaskMove where
  level := 4
  source := 8767
  destination := 703
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6808 in the degree row witness data. -/
noncomputable def m6808 : CheckedMaskMove where
  level := 4
  source := 8883
  destination := 1749
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6809 in the degree row witness data. -/
noncomputable def m6809 : CheckedMaskMove where
  level := 4
  source := 8887
  destination := 1781
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6810 in the degree row witness data. -/
noncomputable def m6810 : CheckedMaskMove where
  level := 4
  source := 12863
  destination := 959
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6811 in the degree row witness data. -/
noncomputable def m6811 : CheckedMaskMove where
  level := 4
  source := 12983
  destination := 1917
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6812 in the degree row witness data. -/
noncomputable def m6812 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6813 in the degree row witness data. -/
noncomputable def m6813 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6814 in the degree row witness data. -/
noncomputable def m6814 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6815 in the degree row witness data. -/
noncomputable def m6815 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6816 in the degree row witness data. -/
noncomputable def m6816 : CheckedMaskMove where
  level := 3
  source := 243
  destination := 63
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6817 in the degree row witness data. -/
noncomputable def m6817 : CheckedMaskMove where
  level := 3
  source := 243
  destination := 63
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6818 in the degree row witness data. -/
noncomputable def m6818 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6819 in the degree row witness data. -/
noncomputable def m6819 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6820 in the degree row witness data. -/
noncomputable def m6820 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6821 in the degree row witness data. -/
noncomputable def m6821 : CheckedMaskMove where
  level := 3
  source := 415
  destination := 127
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6822 in the degree row witness data. -/
noncomputable def m6822 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6823 in the degree row witness data. -/
noncomputable def m6823 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6824 in the degree row witness data. -/
noncomputable def m6824 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6825 in the degree row witness data. -/
noncomputable def m6825 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6826 in the degree row witness data. -/
noncomputable def m6826 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6827 in the degree row witness data. -/
noncomputable def m6827 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6828 in the degree row witness data. -/
noncomputable def m6828 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6829 in the degree row witness data. -/
noncomputable def m6829 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6830 in the degree row witness data. -/
noncomputable def m6830 : CheckedMaskMove where
  level := 3
  source := 499
  destination := 127
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6831 in the degree row witness data. -/
noncomputable def m6831 : CheckedMaskMove where
  level := 3
  source := 507
  destination := 255
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6832 in the degree row witness data. -/
noncomputable def m6832 : CheckedMaskMove where
  level := 3
  source := 507
  destination := 255
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6833 in the degree row witness data. -/
noncomputable def m6833 : CheckedMaskMove where
  level := 3
  source := 507
  destination := 255
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6834 in the degree row witness data. -/
noncomputable def m6834 : CheckedMaskMove where
  level := 3
  source := 507
  destination := 255
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6835 in the degree row witness data. -/
noncomputable def m6835 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6836 in the degree row witness data. -/
noncomputable def m6836 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6837 in the degree row witness data. -/
noncomputable def m6837 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6838 in the degree row witness data. -/
noncomputable def m6838 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6839 in the degree row witness data. -/
noncomputable def m6839 : CheckedMaskMove where
  level := 3
  source := 699
  destination := 254
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6840 in the degree row witness data. -/
noncomputable def m6840 : CheckedMaskMove where
  level := 3
  source := 699
  destination := 254
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6841 in the degree row witness data. -/
noncomputable def m6841 : CheckedMaskMove where
  level := 3
  source := 699
  destination := 254
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6842 in the degree row witness data. -/
noncomputable def m6842 : CheckedMaskMove where
  level := 3
  source := 699
  destination := 254
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6843 in the degree row witness data. -/
noncomputable def m6843 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6844 in the degree row witness data. -/
noncomputable def m6844 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6845 in the degree row witness data. -/
noncomputable def m6845 : CheckedMaskMove where
  level := 3
  source := 727
  destination := 254
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6846 in the degree row witness data. -/
noncomputable def m6846 : CheckedMaskMove where
  level := 3
  source := 755
  destination := 223
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6847 in the degree row witness data. -/
noncomputable def m6847 : CheckedMaskMove where
  level := 3
  source := 755
  destination := 223
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6848 in the degree row witness data. -/
noncomputable def m6848 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6849 in the degree row witness data. -/
noncomputable def m6849 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6850 in the degree row witness data. -/
noncomputable def m6850 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6851 in the degree row witness data. -/
noncomputable def m6851 : CheckedMaskMove where
  level := 3
  source := 983
  destination := 495
  witness := ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6852 in the degree row witness data. -/
noncomputable def m6852 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6853 in the degree row witness data. -/
noncomputable def m6853 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6854 in the degree row witness data. -/
noncomputable def m6854 : CheckedMaskMove where
  level := 3
  source := 991
  destination := 511
  witness := ⟨#[2, 4, 0, 3, 1], #[2, 4, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6855 in the degree row witness data. -/
noncomputable def m6855 : CheckedMaskMove where
  level := 3
  source := 1011
  destination := 255
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6856 in the degree row witness data. -/
noncomputable def m6856 : CheckedMaskMove where
  level := 3
  source := 1011
  destination := 255
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6857 in the degree row witness data. -/
noncomputable def m6857 : CheckedMaskMove where
  level := 3
  source := 1011
  destination := 255
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6858 in the degree row witness data. -/
noncomputable def m6858 : CheckedMaskMove where
  level := 3
  source := 1011
  destination := 255
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6859 in the degree row witness data. -/
noncomputable def m6859 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6860 in the degree row witness data. -/
noncomputable def m6860 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6861 in the degree row witness data. -/
noncomputable def m6861 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6862 in the degree row witness data. -/
noncomputable def m6862 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6863 in the degree row witness data. -/
noncomputable def m6863 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6864 in the degree row witness data. -/
noncomputable def m6864 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6865 in the degree row witness data. -/
noncomputable def m6865 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6866 in the degree row witness data. -/
noncomputable def m6866 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6867 in the degree row witness data. -/
noncomputable def m6867 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[4, 2, 0, 3, 1], #[2, 4, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6868 in the degree row witness data. -/
noncomputable def m6868 : CheckedMaskMove where
  level := 3
  source := 1019
  destination := 511
  witness := ⟨#[4, 2, 1, 3, 0], #[4, 2, 1, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6869 in the degree row witness data. -/
noncomputable def m6869 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6870 in the degree row witness data. -/
noncomputable def m6870 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6871 in the degree row witness data. -/
noncomputable def m6871 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6872 in the degree row witness data. -/
noncomputable def m6872 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6873 in the degree row witness data. -/
noncomputable def m6873 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6874 in the degree row witness data. -/
noncomputable def m6874 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6875 in the degree row witness data. -/
noncomputable def m6875 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6876 in the degree row witness data. -/
noncomputable def m6876 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6877 in the degree row witness data. -/
noncomputable def m6877 : CheckedMaskMove where
  level := 4
  source := 755
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6878 in the degree row witness data. -/
noncomputable def m6878 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6879 in the degree row witness data. -/
noncomputable def m6879 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6880 in the degree row witness data. -/
noncomputable def m6880 : CheckedMaskMove where
  level := 4
  source := 4731
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6881 in the degree row witness data. -/
noncomputable def m6881 : CheckedMaskMove where
  level := 4
  source := 4731
  destination := 766
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6882 in the degree row witness data. -/
noncomputable def m6882 : CheckedMaskMove where
  level := 4
  source := 4735
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6883 in the degree row witness data. -/
noncomputable def m6883 : CheckedMaskMove where
  level := 4
  source := 4851
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6884 in the degree row witness data. -/
noncomputable def m6884 : CheckedMaskMove where
  level := 4
  source := 4855
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6885 in the degree row witness data. -/
noncomputable def m6885 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6886 in the degree row witness data. -/
noncomputable def m6886 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6887 in the degree row witness data. -/
noncomputable def m6887 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6888 in the degree row witness data. -/
noncomputable def m6888 : CheckedMaskMove where
  level := 4
  source := 8947
  destination := 1751
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6889 in the degree row witness data. -/
noncomputable def m6889 : CheckedMaskMove where
  level := 4
  source := 8947
  destination := 1751
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6890 in the degree row witness data. -/
noncomputable def m6890 : CheckedMaskMove where
  level := 4
  source := 8951
  destination := 1783
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6891 in the degree row witness data. -/
noncomputable def m6891 : CheckedMaskMove where
  level := 4
  source := 12923
  destination := 1022
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6892 in the degree row witness data. -/
noncomputable def m6892 : CheckedMaskMove where
  level := 4
  source := 12923
  destination := 1022
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6893 in the degree row witness data. -/
noncomputable def m6893 : CheckedMaskMove where
  level := 4
  source := 12923
  destination := 1022
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6894 in the degree row witness data. -/
noncomputable def m6894 : CheckedMaskMove where
  level := 4
  source := 12923
  destination := 1022
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6895 in the degree row witness data. -/
noncomputable def m6895 : CheckedMaskMove where
  level := 4
  source := 12927
  destination := 1023
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6896 in the degree row witness data. -/
noncomputable def m6896 : CheckedMaskMove where
  level := 4
  source := 13043
  destination := 1917
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6897 in the degree row witness data. -/
noncomputable def m6897 : CheckedMaskMove where
  level := 4
  source := 13047
  destination := 1919
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6898 in the degree row witness data. -/
noncomputable def m6898 : CheckedMaskMove where
  level := 4
  source := 13047
  destination := 1919
  witness := ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6899 in the degree row witness data. -/
noncomputable def m6899 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6900 in the degree row witness data. -/
noncomputable def m6900 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6901 in the degree row witness data. -/
noncomputable def m6901 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6902 in the degree row witness data. -/
noncomputable def m6902 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6903 in the degree row witness data. -/
noncomputable def m6903 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6904 in the degree row witness data. -/
noncomputable def m6904 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6905 in the degree row witness data. -/
noncomputable def m6905 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6906 in the degree row witness data. -/
noncomputable def m6906 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6907 in the degree row witness data. -/
noncomputable def m6907 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6908 in the degree row witness data. -/
noncomputable def m6908 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6909 in the degree row witness data. -/
noncomputable def m6909 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6910 in the degree row witness data. -/
noncomputable def m6910 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6911 in the degree row witness data. -/
noncomputable def m6911 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6912 in the degree row witness data. -/
noncomputable def m6912 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6913 in the degree row witness data. -/
noncomputable def m6913 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6914 in the degree row witness data. -/
noncomputable def m6914 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6915 in the degree row witness data. -/
noncomputable def m6915 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6916 in the degree row witness data. -/
noncomputable def m6916 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6917 in the degree row witness data. -/
noncomputable def m6917 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6918 in the degree row witness data. -/
noncomputable def m6918 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6919 in the degree row witness data. -/
noncomputable def m6919 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6920 in the degree row witness data. -/
noncomputable def m6920 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6921 in the degree row witness data. -/
noncomputable def m6921 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6922 in the degree row witness data. -/
noncomputable def m6922 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6923 in the degree row witness data. -/
noncomputable def m6923 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6924 in the degree row witness data. -/
noncomputable def m6924 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6925 in the degree row witness data. -/
noncomputable def m6925 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6926 in the degree row witness data. -/
noncomputable def m6926 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6927 in the degree row witness data. -/
noncomputable def m6927 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6928 in the degree row witness data. -/
noncomputable def m6928 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6929 in the degree row witness data. -/
noncomputable def m6929 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6930 in the degree row witness data. -/
noncomputable def m6930 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6931 in the degree row witness data. -/
noncomputable def m6931 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6932 in the degree row witness data. -/
noncomputable def m6932 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[3, 4, 0, 2, 1], #[2, 4, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6933 in the degree row witness data. -/
noncomputable def m6933 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6934 in the degree row witness data. -/
noncomputable def m6934 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6935 in the degree row witness data. -/
noncomputable def m6935 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6936 in the degree row witness data. -/
noncomputable def m6936 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6937 in the degree row witness data. -/
noncomputable def m6937 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6938 in the degree row witness data. -/
noncomputable def m6938 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6939 in the degree row witness data. -/
noncomputable def m6939 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6940 in the degree row witness data. -/
noncomputable def m6940 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6941 in the degree row witness data. -/
noncomputable def m6941 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6942 in the degree row witness data. -/
noncomputable def m6942 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6943 in the degree row witness data. -/
noncomputable def m6943 : CheckedMaskMove where
  level := 4
  source := 4735
  destination := 767
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6944 in the degree row witness data. -/
noncomputable def m6944 : CheckedMaskMove where
  level := 4
  source := 4855
  destination := 1783
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6945 in the degree row witness data. -/
noncomputable def m6945 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6946 in the degree row witness data. -/
noncomputable def m6946 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6947 in the degree row witness data. -/
noncomputable def m6947 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6948 in the degree row witness data. -/
noncomputable def m6948 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6949 in the degree row witness data. -/
noncomputable def m6949 : CheckedMaskMove where
  level := 4
  source := 8951
  destination := 1783
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6950 in the degree row witness data. -/
noncomputable def m6950 : CheckedMaskMove where
  level := 4
  source := 12927
  destination := 1023
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6951 in the degree row witness data. -/
noncomputable def m6951 : CheckedMaskMove where
  level := 4
  source := 12927
  destination := 1023
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6952 in the degree row witness data. -/
noncomputable def m6952 : CheckedMaskMove where
  level := 4
  source := 12927
  destination := 1023
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6953 in the degree row witness data. -/
noncomputable def m6953 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6954 in the degree row witness data. -/
noncomputable def m6954 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6955 in the degree row witness data. -/
noncomputable def m6955 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6956 in the degree row witness data. -/
noncomputable def m6956 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6957 in the degree row witness data. -/
noncomputable def m6957 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6958 in the degree row witness data. -/
noncomputable def m6958 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6959 in the degree row witness data. -/
noncomputable def m6959 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6960 in the degree row witness data. -/
noncomputable def m6960 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6961 in the degree row witness data. -/
noncomputable def m6961 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6962 in the degree row witness data. -/
noncomputable def m6962 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6963 in the degree row witness data. -/
noncomputable def m6963 : CheckedMaskMove where
  level := 5
  source := 623
  destination := 251
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6964 in the degree row witness data. -/
noncomputable def m6964 : CheckedMaskMove where
  level := 5
  source := 623
  destination := 251
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6965 in the degree row witness data. -/
noncomputable def m6965 : CheckedMaskMove where
  level := 5
  source := 65663
  destination := 2367
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6966 in the degree row witness data. -/
noncomputable def m6966 : CheckedMaskMove where
  level := 5
  source := 65663
  destination := 2367
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6967 in the degree row witness data. -/
noncomputable def m6967 : CheckedMaskMove where
  level := 5
  source := 66159
  destination := 2429
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6968 in the degree row witness data. -/
noncomputable def m6968 : CheckedMaskMove where
  level := 5
  source := 66159
  destination := 2429
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6969 in the degree row witness data. -/
noncomputable def m6969 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6970 in the degree row witness data. -/
noncomputable def m6970 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6971 in the degree row witness data. -/
noncomputable def m6971 : CheckedMaskMove where
  level := 5
  source := 131695
  destination := 2863
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6972 in the degree row witness data. -/
noncomputable def m6972 : CheckedMaskMove where
  level := 5
  source := 131695
  destination := 2863
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6973 in the degree row witness data. -/
noncomputable def m6973 : CheckedMaskMove where
  level := 5
  source := 196735
  destination := 2879
  witness := ⟨#[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6974 in the degree row witness data. -/
noncomputable def m6974 : CheckedMaskMove where
  level := 5
  source := 197231
  destination := 6843
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6975 in the degree row witness data. -/
noncomputable def m6975 : CheckedMaskMove where
  level := 5
  source := 262271
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6976 in the degree row witness data. -/
noncomputable def m6976 : CheckedMaskMove where
  level := 5
  source := 262271
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6977 in the degree row witness data. -/
noncomputable def m6977 : CheckedMaskMove where
  level := 5
  source := 262767
  destination := 2429
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6978 in the degree row witness data. -/
noncomputable def m6978 : CheckedMaskMove where
  level := 5
  source := 262767
  destination := 2429
  witness := ⟨#[0, 1, 4, 6, 3, 2, 5], #[0, 1, 5, 4, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6979 in the degree row witness data. -/
noncomputable def m6979 : CheckedMaskMove where
  level := 5
  source := 327807
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6980 in the degree row witness data. -/
noncomputable def m6980 : CheckedMaskMove where
  level := 5
  source := 328303
  destination := 2942
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6981 in the degree row witness data. -/
noncomputable def m6981 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6982 in the degree row witness data. -/
noncomputable def m6982 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6983 in the degree row witness data. -/
noncomputable def m6983 : CheckedMaskMove where
  level := 5
  source := 393839
  destination := 42109
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6984 in the degree row witness data. -/
noncomputable def m6984 : CheckedMaskMove where
  level := 5
  source := 393839
  destination := 42109
  witness := ⟨#[0, 1, 6, 4, 5, 2, 3], #[0, 1, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6985 in the degree row witness data. -/
noncomputable def m6985 : CheckedMaskMove where
  level := 5
  source := 458879
  destination := 42111
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6986 in the degree row witness data. -/
noncomputable def m6986 : CheckedMaskMove where
  level := 5
  source := 459375
  destination := 42238
  witness := ⟨#[0, 2, 5, 3, 6, 1, 4], #[0, 5, 1, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6987 in the degree row witness data. -/
noncomputable def m6987 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 1, 4, 5, 2, 6, 3], #[0, 1, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6988 in the degree row witness data. -/
noncomputable def m6988 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 1, 4, 6, 2, 5, 3], #[0, 1, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6989 in the degree row witness data. -/
noncomputable def m6989 : CheckedMaskMove where
  level := 5
  source := 524911
  destination := 2863
  witness := ⟨#[0, 1, 4, 6, 2, 5, 3], #[0, 1, 4, 6, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6990 in the degree row witness data. -/
noncomputable def m6990 : CheckedMaskMove where
  level := 5
  source := 524911
  destination := 2863
  witness := ⟨#[0, 1, 4, 6, 3, 5, 2], #[0, 1, 6, 4, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6991 in the degree row witness data. -/
noncomputable def m6991 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 1, 6, 3, 2, 4, 5], #[0, 1, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6992 in the degree row witness data. -/
noncomputable def m6992 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6993 in the degree row witness data. -/
noncomputable def m6993 : CheckedMaskMove where
  level := 5
  source := 590447
  destination := 42109
  witness := ⟨#[0, 1, 6, 5, 3, 2, 4], #[0, 1, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6994 in the degree row witness data. -/
noncomputable def m6994 : CheckedMaskMove where
  level := 5
  source := 590447
  destination := 42109
  witness := ⟨#[0, 1, 6, 5, 4, 2, 3], #[0, 1, 5, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6995 in the degree row witness data. -/
noncomputable def m6995 : CheckedMaskMove where
  level := 5
  source := 655487
  destination := 2879
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6996 in the degree row witness data. -/
noncomputable def m6996 : CheckedMaskMove where
  level := 5
  source := 655983
  destination := 7153
  witness := ⟨#[1, 0, 5, 3, 4, 6, 2], #[1, 0, 6, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6997 in the degree row witness data. -/
noncomputable def m6997 : CheckedMaskMove where
  level := 5
  source := 721023
  destination := 42111
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6998 in the degree row witness data. -/
noncomputable def m6998 : CheckedMaskMove where
  level := 5
  source := 721023
  destination := 42111
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 6999 in the degree row witness data. -/
noncomputable def m6999 : CheckedMaskMove where
  level := 5
  source := 721519
  destination := 44343
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7000 in the degree row witness data. -/
noncomputable def m7000 : CheckedMaskMove where
  level := 5
  source := 786559
  destination := 2879
  witness := ⟨#[0, 2, 3, 6, 1, 4, 5], #[0, 4, 1, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7001 in the degree row witness data. -/
noncomputable def m7001 : CheckedMaskMove where
  level := 5
  source := 787055
  destination := 6843
  witness := ⟨#[0, 1, 5, 6, 2, 3, 4], #[0, 1, 4, 5, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7002 in the degree row witness data. -/
noncomputable def m7002 : CheckedMaskMove where
  level := 5
  source := 852095
  destination := 42111
  witness := ⟨#[0, 3, 4, 6, 2, 1, 5], #[0, 5, 4, 1, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7003 in the degree row witness data. -/
noncomputable def m7003 : CheckedMaskMove where
  level := 5
  source := 852591
  destination := 42238
  witness := ⟨#[0, 2, 5, 6, 3, 1, 4], #[0, 5, 1, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7004 in the degree row witness data. -/
noncomputable def m7004 : CheckedMaskMove where
  level := 5
  source := 917631
  destination := 42111
  witness := ⟨#[0, 3, 4, 5, 1, 6, 2], #[0, 4, 6, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7005 in the degree row witness data. -/
noncomputable def m7005 : CheckedMaskMove where
  level := 5
  source := 917631
  destination := 42111
  witness := ⟨#[0, 3, 4, 6, 2, 5, 1], #[0, 6, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7006 in the degree row witness data. -/
noncomputable def m7006 : CheckedMaskMove where
  level := 5
  source := 918127
  destination := 44343
  witness := ⟨#[0, 1, 6, 5, 3, 4, 2], #[0, 1, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7007 in the degree row witness data. -/
noncomputable def m7007 : CheckedMaskMove where
  level := 5
  source := 983167
  destination := 58943
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7008 in the degree row witness data. -/
noncomputable def m7008 : CheckedMaskMove where
  level := 5
  source := 983167
  destination := 58943
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7009 in the degree row witness data. -/
noncomputable def m7009 : CheckedMaskMove where
  level := 5
  source := 983663
  destination := 59070
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7010 in the degree row witness data. -/
noncomputable def m7010 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7011 in the degree row witness data. -/
noncomputable def m7011 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7012 in the degree row witness data. -/
noncomputable def m7012 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7013 in the degree row witness data. -/
noncomputable def m7013 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7014 in the degree row witness data. -/
noncomputable def m7014 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7015 in the degree row witness data. -/
noncomputable def m7015 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7016 in the degree row witness data. -/
noncomputable def m7016 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7017 in the degree row witness data. -/
noncomputable def m7017 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7018 in the degree row witness data. -/
noncomputable def m7018 : CheckedMaskMove where
  level := 5
  source := 127
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7019 in the degree row witness data. -/
noncomputable def m7019 : CheckedMaskMove where
  level := 5
  source := 623
  destination := 251
  witness := ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7020 in the degree row witness data. -/
noncomputable def m7020 : CheckedMaskMove where
  level := 5
  source := 65663
  destination := 2367
  witness := ⟨#[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7021 in the degree row witness data. -/
noncomputable def m7021 : CheckedMaskMove where
  level := 5
  source := 65663
  destination := 2367
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7022 in the degree row witness data. -/
noncomputable def m7022 : CheckedMaskMove where
  level := 5
  source := 65663
  destination := 2367
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7023 in the degree row witness data. -/
noncomputable def m7023 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7024 in the degree row witness data. -/
noncomputable def m7024 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 2, 3, 1, 6, 5, 4], #[0, 3, 1, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7025 in the degree row witness data. -/
noncomputable def m7025 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7026 in the degree row witness data. -/
noncomputable def m7026 : CheckedMaskMove where
  level := 5
  source := 131199
  destination := 2367
  witness := ⟨#[0, 4, 1, 2, 6, 5, 3], #[0, 2, 3, 6, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7027 in the degree row witness data. -/
noncomputable def m7027 : CheckedMaskMove where
  level := 5
  source := 196735
  destination := 2879
  witness := ⟨#[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7028 in the degree row witness data. -/
noncomputable def m7028 : CheckedMaskMove where
  level := 5
  source := 197231
  destination := 6843
  witness := ⟨#[0, 2, 4, 1, 6, 3, 5], #[0, 3, 1, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7029 in the degree row witness data. -/
noncomputable def m7029 : CheckedMaskMove where
  level := 5
  source := 262271
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 4, 1, 6], #[0, 5, 1, 2, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7030 in the degree row witness data. -/
noncomputable def m7030 : CheckedMaskMove where
  level := 5
  source := 262271
  destination := 2367
  witness := ⟨#[0, 4, 1, 5, 2, 3, 6], #[0, 2, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7031 in the degree row witness data. -/
noncomputable def m7031 : CheckedMaskMove where
  level := 5
  source := 262271
  destination := 2367
  witness := ⟨#[0, 4, 1, 5, 3, 2, 6], #[0, 2, 5, 4, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7032 in the degree row witness data. -/
noncomputable def m7032 : CheckedMaskMove where
  level := 5
  source := 327807
  destination := 2879
  witness := ⟨#[0, 3, 2, 4, 5, 1, 6], #[0, 5, 2, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7033 in the degree row witness data. -/
noncomputable def m7033 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 2, 5, 1, 3, 4, 6], #[0, 3, 1, 4, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7034 in the degree row witness data. -/
noncomputable def m7034 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7035 in the degree row witness data. -/
noncomputable def m7035 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7036 in the degree row witness data. -/
noncomputable def m7036 : CheckedMaskMove where
  level := 5
  source := 393343
  destination := 42047
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7037 in the degree row witness data. -/
noncomputable def m7037 : CheckedMaskMove where
  level := 5
  source := 458879
  destination := 42111
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7038 in the degree row witness data. -/
noncomputable def m7038 : CheckedMaskMove where
  level := 5
  source := 458879
  destination := 42111
  witness := ⟨#[0, 4, 3, 2, 6, 1, 5], #[0, 5, 3, 2, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7039 in the degree row witness data. -/
noncomputable def m7039 : CheckedMaskMove where
  level := 5
  source := 459375
  destination := 42238
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7040 in the degree row witness data. -/
noncomputable def m7040 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 2, 3, 5, 1, 6, 4], #[0, 4, 1, 2, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7041 in the degree row witness data. -/
noncomputable def m7041 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7042 in the degree row witness data. -/
noncomputable def m7042 : CheckedMaskMove where
  level := 5
  source := 524415
  destination := 2367
  witness := ⟨#[0, 4, 1, 6, 2, 5, 3], #[0, 2, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7043 in the degree row witness data. -/
noncomputable def m7043 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7044 in the degree row witness data. -/
noncomputable def m7044 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7045 in the degree row witness data. -/
noncomputable def m7045 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7046 in the degree row witness data. -/
noncomputable def m7046 : CheckedMaskMove where
  level := 5
  source := 589951
  destination := 42047
  witness := ⟨#[0, 6, 1, 5, 3, 2, 4], #[0, 2, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7047 in the degree row witness data. -/
noncomputable def m7047 : CheckedMaskMove where
  level := 5
  source := 655487
  destination := 2879
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7048 in the degree row witness data. -/
noncomputable def m7048 : CheckedMaskMove where
  level := 5
  source := 721023
  destination := 42111
  witness := ⟨#[0, 4, 3, 1, 5, 6, 2], #[0, 3, 6, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7049 in the degree row witness data. -/
noncomputable def m7049 : CheckedMaskMove where
  level := 5
  source := 721023
  destination := 42111
  witness := ⟨#[0, 4, 3, 2, 6, 5, 1], #[0, 6, 3, 2, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7050 in the degree row witness data. -/
noncomputable def m7050 : CheckedMaskMove where
  level := 5
  source := 786559
  destination := 2879
  witness := ⟨#[0, 3, 2, 6, 1, 4, 5], #[0, 4, 2, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7051 in the degree row witness data. -/
noncomputable def m7051 : CheckedMaskMove where
  level := 5
  source := 787055
  destination := 6843
  witness := ⟨#[0, 2, 4, 6, 1, 3, 5], #[0, 4, 1, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7052 in the degree row witness data. -/
noncomputable def m7052 : CheckedMaskMove where
  level := 5
  source := 852095
  destination := 42111
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7053 in the degree row witness data. -/
noncomputable def m7053 : CheckedMaskMove where
  level := 5
  source := 852095
  destination := 42111
  witness := ⟨#[0, 4, 3, 6, 2, 1, 5], #[0, 5, 4, 2, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7054 in the degree row witness data. -/
noncomputable def m7054 : CheckedMaskMove where
  level := 5
  source := 852591
  destination := 42238
  witness := ⟨#[0, 3, 4, 6, 2, 1, 5], #[0, 5, 4, 1, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7055 in the degree row witness data. -/
noncomputable def m7055 : CheckedMaskMove where
  level := 5
  source := 917631
  destination := 42111
  witness := ⟨#[0, 4, 3, 5, 1, 6, 2], #[0, 4, 6, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7056 in the degree row witness data. -/
noncomputable def m7056 : CheckedMaskMove where
  level := 5
  source := 917631
  destination := 42111
  witness := ⟨#[0, 4, 3, 6, 2, 5, 1], #[0, 6, 4, 2, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7057 in the degree row witness data. -/
noncomputable def m7057 : CheckedMaskMove where
  level := 5
  source := 983167
  destination := 58943
  witness := ⟨#[0, 4, 3, 1, 2, 5, 6], #[0, 3, 4, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7058 in the degree row witness data. -/
noncomputable def m7058 : CheckedMaskMove where
  level := 5
  source := 983167
  destination := 58943
  witness := ⟨#[0, 4, 3, 5, 6, 1, 2], #[0, 5, 6, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7059 in the degree row witness data. -/
noncomputable def m7059 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7060 in the degree row witness data. -/
noncomputable def m7060 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7061 in the degree row witness data. -/
noncomputable def m7061 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7062 in the degree row witness data. -/
noncomputable def m7062 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7063 in the degree row witness data. -/
noncomputable def m7063 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7064 in the degree row witness data. -/
noncomputable def m7064 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7065 in the degree row witness data. -/
noncomputable def m7065 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7066 in the degree row witness data. -/
noncomputable def m7066 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7067 in the degree row witness data. -/
noncomputable def m7067 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7068 in the degree row witness data. -/
noncomputable def m7068 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7069 in the degree row witness data. -/
noncomputable def m7069 : CheckedMaskMove where
  level := 5
  source := 747
  destination := 499
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7070 in the degree row witness data. -/
noncomputable def m7070 : CheckedMaskMove where
  level := 5
  source := 747
  destination := 499
  witness := ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7071 in the degree row witness data. -/
noncomputable def m7071 : CheckedMaskMove where
  level := 5
  source := 747
  destination := 499
  witness := ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7072 in the degree row witness data. -/
noncomputable def m7072 : CheckedMaskMove where
  level := 5
  source := 66283
  destination := 2553
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7073 in the degree row witness data. -/
noncomputable def m7073 : CheckedMaskMove where
  level := 5
  source := 66283
  destination := 2553
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7074 in the degree row witness data. -/
noncomputable def m7074 : CheckedMaskMove where
  level := 5
  source := 131819
  destination := 2925
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7075 in the degree row witness data. -/
noncomputable def m7075 : CheckedMaskMove where
  level := 5
  source := 131819
  destination := 2925
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7076 in the degree row witness data. -/
noncomputable def m7076 : CheckedMaskMove where
  level := 5
  source := 197355
  destination := 6905
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7077 in the degree row witness data. -/
noncomputable def m7077 : CheckedMaskMove where
  level := 5
  source := 262891
  destination := 2925
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7078 in the degree row witness data. -/
noncomputable def m7078 : CheckedMaskMove where
  level := 5
  source := 262891
  destination := 2925
  witness := ⟨#[1, 0, 4, 6, 2, 3, 5], #[1, 0, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7079 in the degree row witness data. -/
noncomputable def m7079 : CheckedMaskMove where
  level := 5
  source := 328427
  destination := 6905
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7080 in the degree row witness data. -/
noncomputable def m7080 : CheckedMaskMove where
  level := 5
  source := 393963
  destination := 42233
  witness := ⟨#[0, 1, 6, 2, 4, 3, 5], #[0, 1, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7081 in the degree row witness data. -/
noncomputable def m7081 : CheckedMaskMove where
  level := 5
  source := 393963
  destination := 42233
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7082 in the degree row witness data. -/
noncomputable def m7082 : CheckedMaskMove where
  level := 5
  source := 393963
  destination := 42233
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7083 in the degree row witness data. -/
noncomputable def m7083 : CheckedMaskMove where
  level := 5
  source := 459499
  destination := 44281
  witness := ⟨#[0, 1, 6, 3, 5, 2, 4], #[0, 1, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7084 in the degree row witness data. -/
noncomputable def m7084 : CheckedMaskMove where
  level := 5
  source := 525035
  destination := 2553
  witness := ⟨#[1, 0, 4, 5, 2, 6, 3], #[1, 0, 4, 6, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7085 in the degree row witness data. -/
noncomputable def m7085 : CheckedMaskMove where
  level := 5
  source := 525035
  destination := 2553
  witness := ⟨#[1, 0, 4, 5, 3, 6, 2], #[1, 0, 6, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7086 in the degree row witness data. -/
noncomputable def m7086 : CheckedMaskMove where
  level := 5
  source := 590571
  destination := 42419
  witness := ⟨#[0, 1, 6, 3, 2, 4, 5], #[0, 1, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7087 in the degree row witness data. -/
noncomputable def m7087 : CheckedMaskMove where
  level := 5
  source := 590571
  destination := 42419
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7088 in the degree row witness data. -/
noncomputable def m7088 : CheckedMaskMove where
  level := 5
  source := 656107
  destination := 6905
  witness := ⟨#[1, 0, 5, 4, 3, 6, 2], #[1, 0, 6, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7089 in the degree row witness data. -/
noncomputable def m7089 : CheckedMaskMove where
  level := 5
  source := 721643
  destination := 44467
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7090 in the degree row witness data. -/
noncomputable def m7090 : CheckedMaskMove where
  level := 5
  source := 787179
  destination := 6905
  witness := ⟨#[1, 0, 5, 6, 2, 4, 3], #[1, 0, 4, 6, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7091 in the degree row witness data. -/
noncomputable def m7091 : CheckedMaskMove where
  level := 5
  source := 852715
  destination := 44467
  witness := ⟨#[0, 1, 6, 4, 2, 3, 5], #[0, 1, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7092 in the degree row witness data. -/
noncomputable def m7092 : CheckedMaskMove where
  level := 5
  source := 852715
  destination := 44467
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7093 in the degree row witness data. -/
noncomputable def m7093 : CheckedMaskMove where
  level := 5
  source := 918251
  destination := 44281
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7094 in the degree row witness data. -/
noncomputable def m7094 : CheckedMaskMove where
  level := 5
  source := 918251
  destination := 44281
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7095 in the degree row witness data. -/
noncomputable def m7095 : CheckedMaskMove where
  level := 5
  source := 983787
  destination := 111989
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7096 in the degree row witness data. -/
noncomputable def m7096 : CheckedMaskMove where
  level := 5
  source := 983787
  destination := 111989
  witness := ⟨#[0, 1, 6, 4, 5, 2, 3], #[0, 1, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7097 in the degree row witness data. -/
noncomputable def m7097 : CheckedMaskMove where
  level := 5
  source := 983787
  destination := 111989
  witness := ⟨#[1, 0, 6, 3, 2, 5, 4], #[1, 0, 4, 3, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7098 in the degree row witness data. -/
noncomputable def m7098 : CheckedMaskMove where
  level := 4
  source := 423
  destination := 123
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7099 in the degree row witness data. -/
noncomputable def m7099 : CheckedMaskMove where
  level := 4
  source := 1079
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7100 in the degree row witness data. -/
noncomputable def m7100 : CheckedMaskMove where
  level := 4
  source := 1079
  destination := 123
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7101 in the degree row witness data. -/
noncomputable def m7101 : CheckedMaskMove where
  level := 4
  source := 4519
  destination := 701
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7102 in the degree row witness data. -/
noncomputable def m7102 : CheckedMaskMove where
  level := 4
  source := 5175
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7103 in the degree row witness data. -/
noncomputable def m7103 : CheckedMaskMove where
  level := 4
  source := 8615
  destination := 701
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7104 in the degree row witness data. -/
noncomputable def m7104 : CheckedMaskMove where
  level := 4
  source := 9271
  destination := 761
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7105 in the degree row witness data. -/
noncomputable def m7105 : CheckedMaskMove where
  level := 4
  source := 9271
  destination := 761
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7106 in the degree row witness data. -/
noncomputable def m7106 : CheckedMaskMove where
  level := 4
  source := 12711
  destination := 958
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7107 in the degree row witness data. -/
noncomputable def m7107 : CheckedMaskMove where
  level := 4
  source := 13367
  destination := 1883
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7108 in the degree row witness data. -/
noncomputable def m7108 : CheckedMaskMove where
  level := 4
  source := 13367
  destination := 1883
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7109 in the degree row witness data. -/
noncomputable def m7109 : CheckedMaskMove where
  level := 3
  source := 627
  destination := 207
  witness := ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7110 in the degree row witness data. -/
noncomputable def m7110 : CheckedMaskMove where
  level := 4
  source := 243
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7111 in the degree row witness data. -/
noncomputable def m7111 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7112 in the degree row witness data. -/
noncomputable def m7112 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7113 in the degree row witness data. -/
noncomputable def m7113 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7114 in the degree row witness data. -/
noncomputable def m7114 : CheckedMaskMove where
  level := 4
  source := 483
  destination := 63
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7115 in the degree row witness data. -/
noncomputable def m7115 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7116 in the degree row witness data. -/
noncomputable def m7116 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7117 in the degree row witness data. -/
noncomputable def m7117 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7118 in the degree row witness data. -/
noncomputable def m7118 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7119 in the degree row witness data. -/
noncomputable def m7119 : CheckedMaskMove where
  level := 4
  source := 1139
  destination := 691
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7120 in the degree row witness data. -/
noncomputable def m7120 : CheckedMaskMove where
  level := 4
  source := 4339
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7121 in the degree row witness data. -/
noncomputable def m7121 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7122 in the degree row witness data. -/
noncomputable def m7122 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7123 in the degree row witness data. -/
noncomputable def m7123 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7124 in the degree row witness data. -/
noncomputable def m7124 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7125 in the degree row witness data. -/
noncomputable def m7125 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7126 in the degree row witness data. -/
noncomputable def m7126 : CheckedMaskMove where
  level := 4
  source := 5235
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7127 in the degree row witness data. -/
noncomputable def m7127 : CheckedMaskMove where
  level := 4
  source := 5235
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7128 in the degree row witness data. -/
noncomputable def m7128 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7129 in the degree row witness data. -/
noncomputable def m7129 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7130 in the degree row witness data. -/
noncomputable def m7130 : CheckedMaskMove where
  level := 4
  source := 9331
  destination := 1749
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7131 in the degree row witness data. -/
noncomputable def m7131 : CheckedMaskMove where
  level := 4
  source := 9331
  destination := 1749
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7132 in the degree row witness data. -/
noncomputable def m7132 : CheckedMaskMove where
  level := 4
  source := 12771
  destination := 927
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7133 in the degree row witness data. -/
noncomputable def m7133 : CheckedMaskMove where
  level := 4
  source := 12771
  destination := 927
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7134 in the degree row witness data. -/
noncomputable def m7134 : CheckedMaskMove where
  level := 4
  source := 13427
  destination := 1916
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7135 in the degree row witness data. -/
noncomputable def m7135 : CheckedMaskMove where
  level := 4
  source := 13427
  destination := 1916
  witness := ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7136 in the degree row witness data. -/
noncomputable def m7136 : CheckedMaskMove where
  level := 4
  source := 487
  destination := 127
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7137 in the degree row witness data. -/
noncomputable def m7137 : CheckedMaskMove where
  level := 4
  source := 487
  destination := 127
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7138 in the degree row witness data. -/
noncomputable def m7138 : CheckedMaskMove where
  level := 4
  source := 691
  destination := 691
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7139 in the degree row witness data. -/
noncomputable def m7139 : CheckedMaskMove where
  level := 4
  source := 931
  destination := 123
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7140 in the degree row witness data. -/
noncomputable def m7140 : CheckedMaskMove where
  level := 4
  source := 1143
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7141 in the degree row witness data. -/
noncomputable def m7141 : CheckedMaskMove where
  level := 4
  source := 1587
  destination := 123
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7142 in the degree row witness data. -/
noncomputable def m7142 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7143 in the degree row witness data. -/
noncomputable def m7143 : CheckedMaskMove where
  level := 4
  source := 4579
  destination := 671
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7144 in the degree row witness data. -/
noncomputable def m7144 : CheckedMaskMove where
  level := 4
  source := 4583
  destination := 703
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7145 in the degree row witness data. -/
noncomputable def m7145 : CheckedMaskMove where
  level := 4
  source := 4583
  destination := 703
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7146 in the degree row witness data. -/
noncomputable def m7146 : CheckedMaskMove where
  level := 4
  source := 5027
  destination := 701
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7147 in the degree row witness data. -/
noncomputable def m7147 : CheckedMaskMove where
  level := 4
  source := 5239
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7148 in the degree row witness data. -/
noncomputable def m7148 : CheckedMaskMove where
  level := 4
  source := 5239
  destination := 1751
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7149 in the degree row witness data. -/
noncomputable def m7149 : CheckedMaskMove where
  level := 4
  source := 5683
  destination := 761
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7150 in the degree row witness data. -/
noncomputable def m7150 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7151 in the degree row witness data. -/
noncomputable def m7151 : CheckedMaskMove where
  level := 4
  source := 8675
  destination := 671
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7152 in the degree row witness data. -/
noncomputable def m7152 : CheckedMaskMove where
  level := 4
  source := 8679
  destination := 703
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7153 in the degree row witness data. -/
noncomputable def m7153 : CheckedMaskMove where
  level := 4
  source := 8679
  destination := 703
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7154 in the degree row witness data. -/
noncomputable def m7154 : CheckedMaskMove where
  level := 4
  source := 9123
  destination := 701
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7155 in the degree row witness data. -/
noncomputable def m7155 : CheckedMaskMove where
  level := 4
  source := 9335
  destination := 1781
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7156 in the degree row witness data. -/
noncomputable def m7156 : CheckedMaskMove where
  level := 4
  source := 9779
  destination := 701
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7157 in the degree row witness data. -/
noncomputable def m7157 : CheckedMaskMove where
  level := 4
  source := 12535
  destination := 1915
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7158 in the degree row witness data. -/
noncomputable def m7158 : CheckedMaskMove where
  level := 4
  source := 12775
  destination := 959
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7159 in the degree row witness data. -/
noncomputable def m7159 : CheckedMaskMove where
  level := 4
  source := 13219
  destination := 958
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7160 in the degree row witness data. -/
noncomputable def m7160 : CheckedMaskMove where
  level := 4
  source := 13431
  destination := 1917
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7161 in the degree row witness data. -/
noncomputable def m7161 : CheckedMaskMove where
  level := 4
  source := 13875
  destination := 1883
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7162 in the degree row witness data. -/
noncomputable def m7162 : CheckedMaskMove where
  level := 3
  source := 407
  destination := 63
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7163 in the degree row witness data. -/
noncomputable def m7163 : CheckedMaskMove where
  level := 3
  source := 407
  destination := 63
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7164 in the degree row witness data. -/
noncomputable def m7164 : CheckedMaskMove where
  level := 3
  source := 915
  destination := 207
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7165 in the degree row witness data. -/
noncomputable def m7165 : CheckedMaskMove where
  level := 3
  source := 919
  destination := 223
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7166 in the degree row witness data. -/
noncomputable def m7166 : CheckedMaskMove where
  level := 4
  source := 935
  destination := 635
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7167 in the degree row witness data. -/
noncomputable def m7167 : CheckedMaskMove where
  level := 4
  source := 935
  destination := 635
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7168 in the degree row witness data. -/
noncomputable def m7168 : CheckedMaskMove where
  level := 4
  source := 1591
  destination := 247
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7169 in the degree row witness data. -/
noncomputable def m7169 : CheckedMaskMove where
  level := 4
  source := 1591
  destination := 247
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7170 in the degree row witness data. -/
noncomputable def m7170 : CheckedMaskMove where
  level := 4
  source := 1591
  destination := 247
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7171 in the degree row witness data. -/
noncomputable def m7171 : CheckedMaskMove where
  level := 4
  source := 5031
  destination := 766
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7172 in the degree row witness data. -/
noncomputable def m7172 : CheckedMaskMove where
  level := 4
  source := 5031
  destination := 766
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7173 in the degree row witness data. -/
noncomputable def m7173 : CheckedMaskMove where
  level := 4
  source := 5687
  destination := 763
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7174 in the degree row witness data. -/
noncomputable def m7174 : CheckedMaskMove where
  level := 4
  source := 9127
  destination := 766
  witness := ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7175 in the degree row witness data. -/
noncomputable def m7175 : CheckedMaskMove where
  level := 4
  source := 9127
  destination := 766
  witness := ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7176 in the degree row witness data. -/
noncomputable def m7176 : CheckedMaskMove where
  level := 4
  source := 9783
  destination := 763
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7177 in the degree row witness data. -/
noncomputable def m7177 : CheckedMaskMove where
  level := 4
  source := 13223
  destination := 1022
  witness := ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7178 in the degree row witness data. -/
noncomputable def m7178 : CheckedMaskMove where
  level := 4
  source := 13223
  destination := 1022
  witness := ⟨#[2, 1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7179 in the degree row witness data. -/
noncomputable def m7179 : CheckedMaskMove where
  level := 4
  source := 13223
  destination := 1022
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7180 in the degree row witness data. -/
noncomputable def m7180 : CheckedMaskMove where
  level := 4
  source := 13875
  destination := 1883
  witness := ⟨#[2, 4, 0, 1, 5, 3], #[2, 3, 0, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7181 in the degree row witness data. -/
noncomputable def m7181 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7182 in the degree row witness data. -/
noncomputable def m7182 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7183 in the degree row witness data. -/
noncomputable def m7183 : CheckedMaskMove where
  level := 4
  source := 13879
  destination := 1915
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7184 in the degree row witness data. -/
noncomputable def m7184 : CheckedMaskMove where
  level := 3
  source := 435
  destination := 63
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7185 in the degree row witness data. -/
noncomputable def m7185 : CheckedMaskMove where
  level := 3
  source := 435
  destination := 63
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7186 in the degree row witness data. -/
noncomputable def m7186 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7187 in the degree row witness data. -/
noncomputable def m7187 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7188 in the degree row witness data. -/
noncomputable def m7188 : CheckedMaskMove where
  level := 3
  source := 919
  destination := 223
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7189 in the degree row witness data. -/
noncomputable def m7189 : CheckedMaskMove where
  level := 3
  source := 947
  destination := 223
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7190 in the degree row witness data. -/
noncomputable def m7190 : CheckedMaskMove where
  level := 3
  source := 947
  destination := 223
  witness := ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7191 in the degree row witness data. -/
noncomputable def m7191 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7192 in the degree row witness data. -/
noncomputable def m7192 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7193 in the degree row witness data. -/
noncomputable def m7193 : CheckedMaskMove where
  level := 4
  source := 995
  destination := 127
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7194 in the degree row witness data. -/
noncomputable def m7194 : CheckedMaskMove where
  level := 4
  source := 995
  destination := 127
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7195 in the degree row witness data. -/
noncomputable def m7195 : CheckedMaskMove where
  level := 4
  source := 999
  destination := 639
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7196 in the degree row witness data. -/
noncomputable def m7196 : CheckedMaskMove where
  level := 4
  source := 1591
  destination := 247
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7197 in the degree row witness data. -/
noncomputable def m7197 : CheckedMaskMove where
  level := 4
  source := 1651
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7198 in the degree row witness data. -/
noncomputable def m7198 : CheckedMaskMove where
  level := 4
  source := 1655
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 7199 in the degree row witness data. -/
noncomputable def m7199 : CheckedMaskMove where
  level := 4
  source := 5091
  destination := 703
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
