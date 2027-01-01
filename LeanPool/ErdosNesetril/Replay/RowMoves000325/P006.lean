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

/- ENReplay.RowMoves000325.P006 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 2400 in the degree row witness data. -/
noncomputable def m2400 : CheckedMaskMove where
  level := 5
  source := 864039
  destination := 378358
  witness := ⟨#[0, 3, 2, 6, 4, 1, 5], #[0, 5, 2, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2401 in the degree row witness data. -/
noncomputable def m2401 : CheckedMaskMove where
  level := 5
  source := 864039
  destination := 378358
  witness := ⟨#[1, 3, 2, 6, 5, 0, 4], #[5, 0, 2, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2402 in the degree row witness data. -/
noncomputable def m2402 : CheckedMaskMove where
  level := 5
  source := 864043
  destination := 375917
  witness := ⟨#[2, 3, 1, 6, 4, 0, 5], #[5, 2, 0, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2403 in the degree row witness data. -/
noncomputable def m2403 : CheckedMaskMove where
  level := 5
  source := 929063
  destination := 114036
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2404 in the degree row witness data. -/
noncomputable def m2404 : CheckedMaskMove where
  level := 5
  source := 929067
  destination := 48628
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2405 in the degree row witness data. -/
noncomputable def m2405 : CheckedMaskMove where
  level := 5
  source := 929067
  destination := 48628
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2406 in the degree row witness data. -/
noncomputable def m2406 : CheckedMaskMove where
  level := 5
  source := 929543
  destination := 120444
  witness := ⟨#[6, 0, 1, 2, 3, 5, 4], #[1, 2, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2407 in the degree row witness data. -/
noncomputable def m2407 : CheckedMaskMove where
  level := 5
  source := 929543
  destination := 120444
  witness := ⟨#[6, 0, 2, 1, 3, 4, 5], #[1, 3, 2, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2408 in the degree row witness data. -/
noncomputable def m2408 : CheckedMaskMove where
  level := 5
  source := 929547
  destination := 61176
  witness := ⟨#[5, 1, 0, 4, 2, 6, 3], #[2, 1, 4, 6, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2409 in the degree row witness data. -/
noncomputable def m2409 : CheckedMaskMove where
  level := 5
  source := 929547
  destination := 61176
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2410 in the degree row witness data. -/
noncomputable def m2410 : CheckedMaskMove where
  level := 5
  source := 929575
  destination := 380278
  witness := ⟨#[2, 3, 1, 6, 5, 4, 0], #[6, 2, 0, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2411 in the degree row witness data. -/
noncomputable def m2411 : CheckedMaskMove where
  level := 5
  source := 929575
  destination := 380278
  witness := ⟨#[3, 2, 4, 5, 6, 1, 0], #[6, 5, 1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2412 in the degree row witness data. -/
noncomputable def m2412 : CheckedMaskMove where
  level := 5
  source := 929579
  destination := 114168
  witness := ⟨#[4, 2, 0, 6, 3, 5, 1], #[2, 6, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2413 in the degree row witness data. -/
noncomputable def m2413 : CheckedMaskMove where
  level := 5
  source := 994583
  destination := 380275
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2414 in the degree row witness data. -/
noncomputable def m2414 : CheckedMaskMove where
  level := 5
  source := 994599
  destination := 380278
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2415 in the degree row witness data. -/
noncomputable def m2415 : CheckedMaskMove where
  level := 5
  source := 994599
  destination := 380278
  witness := ⟨#[0, 6, 5, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2416 in the degree row witness data. -/
noncomputable def m2416 : CheckedMaskMove where
  level := 5
  source := 994603
  destination := 380275
  witness := ⟨#[0, 6, 5, 3, 1, 4, 2], #[0, 4, 6, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2417 in the degree row witness data. -/
noncomputable def m2417 : CheckedMaskMove where
  level := 5
  source := 994603
  destination := 380275
  witness := ⟨#[0, 6, 5, 4, 2, 3, 1], #[0, 6, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2418 in the degree row witness data. -/
noncomputable def m2418 : CheckedMaskMove where
  level := 5
  source := 994603
  destination := 380275
  witness := ⟨#[1, 6, 4, 5, 2, 3, 0], #[6, 0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2419 in the degree row witness data. -/
noncomputable def m2419 : CheckedMaskMove where
  level := 5
  source := 995079
  destination := 120700
  witness := ⟨#[5, 1, 3, 0, 2, 4, 6], #[3, 1, 4, 2, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2420 in the degree row witness data. -/
noncomputable def m2420 : CheckedMaskMove where
  level := 5
  source := 995083
  destination := 122681
  witness := ⟨#[5, 0, 3, 2, 1, 4, 6], #[1, 4, 3, 2, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2421 in the degree row witness data. -/
noncomputable def m2421 : CheckedMaskMove where
  level := 5
  source := 995083
  destination := 122681
  witness := ⟨#[6, 0, 2, 3, 1, 4, 5], #[1, 4, 2, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2422 in the degree row witness data. -/
noncomputable def m2422 : CheckedMaskMove where
  level := 5
  source := 995111
  destination := 380410
  witness := ⟨#[1, 4, 6, 2, 5, 0, 3], #[5, 0, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2423 in the degree row witness data. -/
noncomputable def m2423 : CheckedMaskMove where
  level := 5
  source := 995111
  destination := 380410
  witness := ⟨#[3, 2, 5, 4, 6, 0, 1], #[5, 6, 1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2424 in the degree row witness data. -/
noncomputable def m2424 : CheckedMaskMove where
  level := 5
  source := 995115
  destination := 380796
  witness := ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2425 in the degree row witness data. -/
noncomputable def m2425 : CheckedMaskMove where
  level := 5
  source := 995115
  destination := 380796
  witness := ⟨#[3, 4, 2, 6, 5, 1, 0], #[6, 5, 2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2426 in the degree row witness data. -/
noncomputable def m2426 : CheckedMaskMove where
  level := 4
  source := 3011
  destination := 254
  witness := ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2427 in the degree row witness data. -/
noncomputable def m2427 : CheckedMaskMove where
  level := 4
  source := 3011
  destination := 254
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2428 in the degree row witness data. -/
noncomputable def m2428 : CheckedMaskMove where
  level := 4
  source := 3011
  destination := 254
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2429 in the degree row witness data. -/
noncomputable def m2429 : CheckedMaskMove where
  level := 4
  source := 11203
  destination := 766
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2430 in the degree row witness data. -/
noncomputable def m2430 : CheckedMaskMove where
  level := 4
  source := 11203
  destination := 766
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2431 in the degree row witness data. -/
noncomputable def m2431 : CheckedMaskMove where
  level := 4
  source := 17307
  destination := 5873
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2432 in the degree row witness data. -/
noncomputable def m2432 : CheckedMaskMove where
  level := 4
  source := 19339
  destination := 1788
  witness := ⟨#[4, 2, 0, 5, 1, 3], #[2, 4, 1, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2433 in the degree row witness data. -/
noncomputable def m2433 : CheckedMaskMove where
  level := 4
  source := 19395
  destination := 958
  witness := ⟨#[4, 0, 1, 5, 3, 2], #[1, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2434 in the degree row witness data. -/
noncomputable def m2434 : CheckedMaskMove where
  level := 4
  source := 25499
  destination := 5950
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2435 in the degree row witness data. -/
noncomputable def m2435 : CheckedMaskMove where
  level := 4
  source := 27587
  destination := 1917
  witness := ⟨#[4, 0, 2, 3, 5, 1], #[1, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2436 in the degree row witness data. -/
noncomputable def m2436 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2437 in the degree row witness data. -/
noncomputable def m2437 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2438 in the degree row witness data. -/
noncomputable def m2438 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2439 in the degree row witness data. -/
noncomputable def m2439 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2440 in the degree row witness data. -/
noncomputable def m2440 : CheckedMaskMove where
  level := 5
  source := 12195
  destination := 2942
  witness := ⟨#[2, 0, 1, 4, 6, 5, 3], #[1, 2, 0, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2441 in the degree row witness data. -/
noncomputable def m2441 : CheckedMaskMove where
  level := 5
  source := 12195
  destination := 2942
  witness := ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2442 in the degree row witness data. -/
noncomputable def m2442 : CheckedMaskMove where
  level := 5
  source := 77699
  destination := 2558
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2443 in the degree row witness data. -/
noncomputable def m2443 : CheckedMaskMove where
  level := 5
  source := 77699
  destination := 2558
  witness := ⟨#[4, 0, 1, 2, 6, 3, 5], #[1, 2, 3, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2444 in the degree row witness data. -/
noncomputable def m2444 : CheckedMaskMove where
  level := 5
  source := 77699
  destination := 2558
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2445 in the degree row witness data. -/
noncomputable def m2445 : CheckedMaskMove where
  level := 5
  source := 77731
  destination := 39549
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2446 in the degree row witness data. -/
noncomputable def m2446 : CheckedMaskMove where
  level := 5
  source := 77731
  destination := 39549
  witness := ⟨#[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2447 in the degree row witness data. -/
noncomputable def m2447 : CheckedMaskMove where
  level := 5
  source := 143235
  destination := 2942
  witness := ⟨#[4, 0, 1, 2, 6, 5, 3], #[1, 2, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2448 in the degree row witness data. -/
noncomputable def m2448 : CheckedMaskMove where
  level := 5
  source := 143235
  destination := 2942
  witness := ⟨#[5, 0, 1, 2, 6, 4, 3], #[1, 2, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2449 in the degree row witness data. -/
noncomputable def m2449 : CheckedMaskMove where
  level := 5
  source := 143267
  destination := 7102
  witness := ⟨#[3, 0, 1, 4, 6, 5, 2], #[1, 2, 6, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2450 in the degree row witness data. -/
noncomputable def m2450 : CheckedMaskMove where
  level := 5
  source := 208771
  destination := 6909
  witness := ⟨#[4, 0, 2, 1, 6, 3, 5], #[1, 3, 2, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2451 in the degree row witness data. -/
noncomputable def m2451 : CheckedMaskMove where
  level := 5
  source := 208803
  destination := 43901
  witness := ⟨#[3, 0, 2, 1, 6, 5, 4], #[1, 3, 2, 0, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2452 in the degree row witness data. -/
noncomputable def m2452 : CheckedMaskMove where
  level := 5
  source := 274307
  destination := 2942
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2453 in the degree row witness data. -/
noncomputable def m2453 : CheckedMaskMove where
  level := 5
  source := 274339
  destination := 42238
  witness := ⟨#[2, 0, 1, 6, 4, 3, 5], #[1, 2, 0, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2454 in the degree row witness data. -/
noncomputable def m2454 : CheckedMaskMove where
  level := 5
  source := 274339
  destination := 42238
  witness := ⟨#[3, 0, 1, 6, 5, 2, 4], #[1, 2, 5, 0, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2455 in the degree row witness data. -/
noncomputable def m2455 : CheckedMaskMove where
  level := 5
  source := 339843
  destination := 6909
  witness := ⟨#[4, 0, 2, 3, 5, 1, 6], #[1, 5, 2, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2456 in the degree row witness data. -/
noncomputable def m2456 : CheckedMaskMove where
  level := 5
  source := 339875
  destination := 44475
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2457 in the degree row witness data. -/
noncomputable def m2457 : CheckedMaskMove where
  level := 5
  source := 405379
  destination := 42238
  witness := ⟨#[6, 0, 1, 3, 5, 2, 4], #[1, 2, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2458 in the degree row witness data. -/
noncomputable def m2458 : CheckedMaskMove where
  level := 5
  source := 405411
  destination := 59070
  witness := ⟨#[5, 0, 1, 6, 4, 3, 2], #[1, 2, 6, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2459 in the degree row witness data. -/
noncomputable def m2459 : CheckedMaskMove where
  level := 5
  source := 470315
  destination := 120444
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2460 in the degree row witness data. -/
noncomputable def m2460 : CheckedMaskMove where
  level := 5
  source := 470915
  destination := 44283
  witness := ⟨#[4, 0, 3, 2, 6, 1, 5], #[1, 5, 3, 2, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2461 in the degree row witness data. -/
noncomputable def m2461 : CheckedMaskMove where
  level := 5
  source := 470947
  destination := 111991
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2462 in the degree row witness data. -/
noncomputable def m2462 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 3, 0, 5, 2, 6, 4], #[2, 0, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2463 in the degree row witness data. -/
noncomputable def m2463 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 3, 0, 6, 2, 5, 4], #[2, 0, 4, 1, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2464 in the degree row witness data. -/
noncomputable def m2464 : CheckedMaskMove where
  level := 5
  source := 535851
  destination := 39409
  witness := ⟨#[1, 4, 0, 5, 3, 6, 2], #[2, 0, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2465 in the degree row witness data. -/
noncomputable def m2465 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[4, 0, 1, 5, 2, 6, 3], #[1, 2, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2466 in the degree row witness data. -/
noncomputable def m2466 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[4, 0, 1, 5, 3, 6, 2], #[1, 2, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2467 in the degree row witness data. -/
noncomputable def m2467 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[4, 0, 1, 6, 2, 5, 3], #[1, 2, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2468 in the degree row witness data. -/
noncomputable def m2468 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[5, 0, 1, 6, 2, 4, 3], #[1, 2, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2469 in the degree row witness data. -/
noncomputable def m2469 : CheckedMaskMove where
  level := 5
  source := 536483
  destination := 7870
  witness := ⟨#[3, 0, 1, 5, 4, 6, 2], #[1, 2, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2470 in the degree row witness data. -/
noncomputable def m2470 : CheckedMaskMove where
  level := 5
  source := 536483
  destination := 7870
  witness := ⟨#[3, 0, 1, 6, 4, 5, 2], #[1, 2, 6, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2471 in the degree row witness data. -/
noncomputable def m2471 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 4, 0, 1, 3, 6, 5], #[2, 3, 0, 4, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2472 in the degree row witness data. -/
noncomputable def m2472 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 4, 0, 6, 3, 1, 5], #[2, 5, 0, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2473 in the degree row witness data. -/
noncomputable def m2473 : CheckedMaskMove where
  level := 5
  source := 601387
  destination := 375843
  witness := ⟨#[2, 5, 0, 1, 4, 6, 3], #[2, 3, 0, 6, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2474 in the degree row witness data. -/
noncomputable def m2474 : CheckedMaskMove where
  level := 5
  source := 601987
  destination := 42430
  witness := ⟨#[6, 0, 1, 3, 2, 4, 5], #[1, 2, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2475 in the degree row witness data. -/
noncomputable def m2475 : CheckedMaskMove where
  level := 5
  source := 601987
  destination := 42430
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2476 in the degree row witness data. -/
noncomputable def m2476 : CheckedMaskMove where
  level := 5
  source := 601987
  destination := 42430
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2477 in the degree row witness data. -/
noncomputable def m2477 : CheckedMaskMove where
  level := 5
  source := 602019
  destination := 48701
  witness := ⟨#[5, 0, 2, 3, 6, 4, 1], #[1, 6, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2478 in the degree row witness data. -/
noncomputable def m2478 : CheckedMaskMove where
  level := 5
  source := 602019
  destination := 48701
  witness := ⟨#[5, 0, 2, 4, 6, 3, 1], #[1, 6, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2479 in the degree row witness data. -/
noncomputable def m2479 : CheckedMaskMove where
  level := 5
  source := 666923
  destination := 39922
  witness := ⟨#[2, 4, 0, 5, 3, 6, 1], #[2, 6, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2480 in the degree row witness data. -/
noncomputable def m2480 : CheckedMaskMove where
  level := 5
  source := 667523
  destination := 7870
  witness := ⟨#[5, 0, 1, 3, 4, 6, 2], #[1, 2, 6, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2481 in the degree row witness data. -/
noncomputable def m2481 : CheckedMaskMove where
  level := 5
  source := 667523
  destination := 7870
  witness := ⟨#[6, 0, 1, 3, 4, 5, 2], #[1, 2, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2482 in the degree row witness data. -/
noncomputable def m2482 : CheckedMaskMove where
  level := 5
  source := 667555
  destination := 15805
  witness := ⟨#[3, 0, 2, 4, 6, 5, 1], #[1, 6, 2, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2483 in the degree row witness data. -/
noncomputable def m2483 : CheckedMaskMove where
  level := 5
  source := 732459
  destination := 375909
  witness := ⟨#[2, 5, 1, 0, 4, 6, 3], #[3, 2, 0, 6, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2484 in the degree row witness data. -/
noncomputable def m2484 : CheckedMaskMove where
  level := 5
  source := 732459
  destination := 375909
  witness := ⟨#[3, 5, 0, 1, 4, 6, 2], #[2, 3, 6, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2485 in the degree row witness data. -/
noncomputable def m2485 : CheckedMaskMove where
  level := 5
  source := 732971
  destination := 380275
  witness := ⟨#[1, 2, 4, 5, 6, 3, 0], #[6, 0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2486 in the degree row witness data. -/
noncomputable def m2486 : CheckedMaskMove where
  level := 5
  source := 733059
  destination := 44478
  witness := ⟨#[6, 0, 1, 3, 5, 4, 2], #[1, 2, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2487 in the degree row witness data. -/
noncomputable def m2487 : CheckedMaskMove where
  level := 5
  source := 733091
  destination := 48829
  witness := ⟨#[5, 0, 2, 3, 6, 4, 1], #[1, 6, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2488 in the degree row witness data. -/
noncomputable def m2488 : CheckedMaskMove where
  level := 5
  source := 798475
  destination := 15340
  witness := ⟨#[3, 2, 0, 6, 1, 4, 5], #[2, 4, 1, 0, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2489 in the degree row witness data. -/
noncomputable def m2489 : CheckedMaskMove where
  level := 5
  source := 798475
  destination := 15340
  witness := ⟨#[4, 2, 0, 6, 1, 3, 5], #[2, 4, 1, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2490 in the degree row witness data. -/
noncomputable def m2490 : CheckedMaskMove where
  level := 5
  source := 798507
  destination := 48116
  witness := ⟨#[3, 2, 0, 6, 1, 5, 4], #[2, 4, 1, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2491 in the degree row witness data. -/
noncomputable def m2491 : CheckedMaskMove where
  level := 5
  source := 798595
  destination := 7870
  witness := ⟨#[5, 0, 1, 6, 2, 3, 4], #[1, 2, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2492 in the degree row witness data. -/
noncomputable def m2492 : CheckedMaskMove where
  level := 5
  source := 798627
  destination := 44862
  witness := ⟨#[4, 0, 1, 6, 2, 5, 3], #[1, 2, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2493 in the degree row witness data. -/
noncomputable def m2493 : CheckedMaskMove where
  level := 5
  source := 798627
  destination := 44862
  witness := ⟨#[5, 0, 1, 6, 3, 4, 2], #[1, 2, 6, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2494 in the degree row witness data. -/
noncomputable def m2494 : CheckedMaskMove where
  level := 5
  source := 863531
  destination := 375909
  witness := ⟨#[2, 5, 1, 6, 3, 0, 4], #[5, 2, 0, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2495 in the degree row witness data. -/
noncomputable def m2495 : CheckedMaskMove where
  level := 5
  source := 864011
  destination := 48821
  witness := ⟨#[5, 1, 2, 4, 0, 3, 6], #[4, 1, 2, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2496 in the degree row witness data. -/
noncomputable def m2496 : CheckedMaskMove where
  level := 5
  source := 864043
  destination := 375917
  witness := ⟨#[2, 4, 1, 6, 3, 0, 5], #[5, 2, 0, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2497 in the degree row witness data. -/
noncomputable def m2497 : CheckedMaskMove where
  level := 5
  source := 864131
  destination := 44478
  witness := ⟨#[6, 0, 1, 4, 2, 3, 5], #[1, 2, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2498 in the degree row witness data. -/
noncomputable def m2498 : CheckedMaskMove where
  level := 5
  source := 864163
  destination := 120445
  witness := ⟨#[4, 0, 2, 6, 5, 1, 3], #[1, 5, 2, 6, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2499 in the degree row witness data. -/
noncomputable def m2499 : CheckedMaskMove where
  level := 5
  source := 929547
  destination := 61176
  witness := ⟨#[5, 2, 0, 4, 1, 6, 3], #[2, 4, 1, 6, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2500 in the degree row witness data. -/
noncomputable def m2500 : CheckedMaskMove where
  level := 5
  source := 929547
  destination := 61176
  witness := ⟨#[6, 2, 0, 4, 1, 5, 3], #[2, 4, 1, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2501 in the degree row witness data. -/
noncomputable def m2501 : CheckedMaskMove where
  level := 5
  source := 929579
  destination := 114168
  witness := ⟨#[4, 3, 0, 6, 2, 5, 1], #[2, 6, 4, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2502 in the degree row witness data. -/
noncomputable def m2502 : CheckedMaskMove where
  level := 5
  source := 929667
  destination := 44862
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2503 in the degree row witness data. -/
noncomputable def m2503 : CheckedMaskMove where
  level := 5
  source := 929667
  destination := 44862
  witness := ⟨#[6, 0, 1, 5, 3, 4, 2], #[1, 2, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2504 in the degree row witness data. -/
noncomputable def m2504 : CheckedMaskMove where
  level := 5
  source := 929699
  destination := 61245
  witness := ⟨#[5, 0, 2, 6, 4, 3, 1], #[1, 6, 2, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2505 in the degree row witness data. -/
noncomputable def m2505 : CheckedMaskMove where
  level := 5
  source := 994603
  destination := 380275
  witness := ⟨#[1, 6, 4, 3, 0, 5, 2], #[4, 0, 6, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2506 in the degree row witness data. -/
noncomputable def m2506 : CheckedMaskMove where
  level := 5
  source := 994603
  destination := 380275
  witness := ⟨#[2, 6, 3, 4, 0, 5, 1], #[4, 6, 0, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2507 in the degree row witness data. -/
noncomputable def m2507 : CheckedMaskMove where
  level := 5
  source := 995083
  destination := 122681
  witness := ⟨#[5, 1, 3, 2, 0, 4, 6], #[4, 1, 3, 2, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2508 in the degree row witness data. -/
noncomputable def m2508 : CheckedMaskMove where
  level := 5
  source := 995115
  destination := 380796
  witness := ⟨#[0, 5, 6, 2, 4, 1, 3], #[0, 5, 3, 6, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2509 in the degree row witness data. -/
noncomputable def m2509 : CheckedMaskMove where
  level := 5
  source := 995203
  destination := 111998
  witness := ⟨#[6, 0, 1, 4, 5, 2, 3], #[1, 2, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2510 in the degree row witness data. -/
noncomputable def m2510 : CheckedMaskMove where
  level := 5
  source := 995235
  destination := 122683
  witness := ⟨#[5, 0, 3, 4, 6, 2, 1], #[1, 6, 5, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2511 in the degree row witness data. -/
noncomputable def m2511 : CheckedMaskMove where
  level := 4
  source := 3011
  destination := 254
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2512 in the degree row witness data. -/
noncomputable def m2512 : CheckedMaskMove where
  level := 4
  source := 19395
  destination := 958
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2513 in the degree row witness data. -/
noncomputable def m2513 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[3, 0, 1, 2, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2514 in the degree row witness data. -/
noncomputable def m2514 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2515 in the degree row witness data. -/
noncomputable def m2515 : CheckedMaskMove where
  level := 5
  source := 12163
  destination := 510
  witness := ⟨#[4, 0, 1, 3, 5, 2, 6], #[1, 2, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2516 in the degree row witness data. -/
noncomputable def m2516 : CheckedMaskMove where
  level := 5
  source := 12203
  destination := 7805
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2517 in the degree row witness data. -/
noncomputable def m2517 : CheckedMaskMove where
  level := 5
  source := 12203
  destination := 7805
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2518 in the degree row witness data. -/
noncomputable def m2518 : CheckedMaskMove where
  level := 5
  source := 12203
  destination := 7805
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2519 in the degree row witness data. -/
noncomputable def m2519 : CheckedMaskMove where
  level := 5
  source := 77739
  destination := 40573
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2520 in the degree row witness data. -/
noncomputable def m2520 : CheckedMaskMove where
  level := 5
  source := 77739
  destination := 40573
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2521 in the degree row witness data. -/
noncomputable def m2521 : CheckedMaskMove where
  level := 5
  source := 77739
  destination := 40573
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2522 in the degree row witness data. -/
noncomputable def m2522 : CheckedMaskMove where
  level := 5
  source := 143267
  destination := 7102
  witness := ⟨#[4, 0, 1, 3, 6, 5, 2], #[1, 2, 6, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2523 in the degree row witness data. -/
noncomputable def m2523 : CheckedMaskMove where
  level := 5
  source := 143275
  destination := 44413
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2524 in the degree row witness data. -/
noncomputable def m2524 : CheckedMaskMove where
  level := 5
  source := 208811
  destination := 48827
  witness := ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2525 in the degree row witness data. -/
noncomputable def m2525 : CheckedMaskMove where
  level := 5
  source := 274307
  destination := 2942
  witness := ⟨#[5, 0, 1, 4, 3, 2, 6], #[1, 2, 5, 4, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2526 in the degree row witness data. -/
noncomputable def m2526 : CheckedMaskMove where
  level := 5
  source := 274347
  destination := 44413
  witness := ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2527 in the degree row witness data. -/
noncomputable def m2527 : CheckedMaskMove where
  level := 5
  source := 339883
  destination := 48827
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2528 in the degree row witness data. -/
noncomputable def m2528 : CheckedMaskMove where
  level := 5
  source := 405379
  destination := 42238
  witness := ⟨#[6, 0, 1, 2, 4, 3, 5], #[1, 2, 3, 5, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2529 in the degree row witness data. -/
noncomputable def m2529 : CheckedMaskMove where
  level := 5
  source := 405411
  destination := 59070
  witness := ⟨#[6, 0, 1, 5, 4, 3, 2], #[1, 2, 6, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2530 in the degree row witness data. -/
noncomputable def m2530 : CheckedMaskMove where
  level := 5
  source := 405419
  destination := 120569
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2531 in the degree row witness data. -/
noncomputable def m2531 : CheckedMaskMove where
  level := 5
  source := 405419
  destination := 120569
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2532 in the degree row witness data. -/
noncomputable def m2532 : CheckedMaskMove where
  level := 5
  source := 470915
  destination := 44283
  witness := ⟨#[4, 0, 3, 1, 5, 2, 6], #[1, 3, 5, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2533 in the degree row witness data. -/
noncomputable def m2533 : CheckedMaskMove where
  level := 5
  source := 470955
  destination := 122617
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2534 in the degree row witness data. -/
noncomputable def m2534 : CheckedMaskMove where
  level := 5
  source := 470955
  destination := 122617
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2535 in the degree row witness data. -/
noncomputable def m2535 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[5, 0, 1, 4, 3, 6, 2], #[1, 2, 6, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2536 in the degree row witness data. -/
noncomputable def m2536 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[6, 0, 1, 4, 2, 5, 3], #[1, 2, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2537 in the degree row witness data. -/
noncomputable def m2537 : CheckedMaskMove where
  level := 5
  source := 536451
  destination := 3902
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2538 in the degree row witness data. -/
noncomputable def m2538 : CheckedMaskMove where
  level := 5
  source := 536491
  destination := 40574
  witness := ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2539 in the degree row witness data. -/
noncomputable def m2539 : CheckedMaskMove where
  level := 5
  source := 536491
  destination := 40574
  witness := ⟨#[2, 0, 1, 5, 4, 6, 3], #[1, 2, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2540 in the degree row witness data. -/
noncomputable def m2540 : CheckedMaskMove where
  level := 5
  source := 536491
  destination := 40574
  witness := ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2541 in the degree row witness data. -/
noncomputable def m2541 : CheckedMaskMove where
  level := 5
  source := 602027
  destination := 378107
  witness := ⟨#[1, 0, 3, 4, 2, 5, 6], #[1, 0, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2542 in the degree row witness data. -/
noncomputable def m2542 : CheckedMaskMove where
  level := 5
  source := 602027
  destination := 378107
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2543 in the degree row witness data. -/
noncomputable def m2543 : CheckedMaskMove where
  level := 5
  source := 602027
  destination := 378107
  witness := ⟨#[1, 0, 3, 5, 2, 4, 6], #[1, 0, 4, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2544 in the degree row witness data. -/
noncomputable def m2544 : CheckedMaskMove where
  level := 5
  source := 667555
  destination := 15805
  witness := ⟨#[4, 0, 2, 3, 6, 5, 1], #[1, 6, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2545 in the degree row witness data. -/
noncomputable def m2545 : CheckedMaskMove where
  level := 5
  source := 667563
  destination := 48830
  witness := ⟨#[3, 0, 1, 5, 4, 6, 2], #[1, 2, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2546 in the degree row witness data. -/
noncomputable def m2546 : CheckedMaskMove where
  level := 5
  source := 733099
  destination := 380279
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2547 in the degree row witness data. -/
noncomputable def m2547 : CheckedMaskMove where
  level := 5
  source := 798595
  destination := 7870
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2548 in the degree row witness data. -/
noncomputable def m2548 : CheckedMaskMove where
  level := 5
  source := 798635
  destination := 48830
  witness := ⟨#[3, 0, 1, 6, 2, 5, 4], #[1, 2, 4, 0, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2549 in the degree row witness data. -/
noncomputable def m2549 : CheckedMaskMove where
  level := 5
  source := 864171
  destination := 380279
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2550 in the degree row witness data. -/
noncomputable def m2550 : CheckedMaskMove where
  level := 5
  source := 929699
  destination := 61245
  witness := ⟨#[6, 0, 2, 5, 4, 3, 1], #[1, 6, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2551 in the degree row witness data. -/
noncomputable def m2551 : CheckedMaskMove where
  level := 5
  source := 929707
  destination := 122686
  witness := ⟨#[4, 0, 1, 5, 2, 6, 3], #[1, 2, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2552 in the degree row witness data. -/
noncomputable def m2552 : CheckedMaskMove where
  level := 5
  source := 929707
  destination := 122686
  witness := ⟨#[4, 0, 1, 6, 3, 5, 2], #[1, 2, 6, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2553 in the degree row witness data. -/
noncomputable def m2553 : CheckedMaskMove where
  level := 5
  source := 995203
  destination := 111998
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2554 in the degree row witness data. -/
noncomputable def m2554 : CheckedMaskMove where
  level := 5
  source := 995243
  destination := 384764
  witness := ⟨#[0, 3, 6, 1, 4, 2, 5], #[0, 3, 5, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2555 in the degree row witness data. -/
noncomputable def m2555 : CheckedMaskMove where
  level := 5
  source := 995243
  destination := 384764
  witness := ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2556 in the degree row witness data. -/
noncomputable def m2556 : CheckedMaskMove where
  level := 4
  source := 3079
  destination := 121
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2557 in the degree row witness data. -/
noncomputable def m2557 : CheckedMaskMove where
  level := 4
  source := 3079
  destination := 121
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2558 in the degree row witness data. -/
noncomputable def m2558 : CheckedMaskMove where
  level := 4
  source := 3079
  destination := 121
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2559 in the degree row witness data. -/
noncomputable def m2559 : CheckedMaskMove where
  level := 4
  source := 3087
  destination := 123
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2560 in the degree row witness data. -/
noncomputable def m2560 : CheckedMaskMove where
  level := 4
  source := 3087
  destination := 123
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2561 in the degree row witness data. -/
noncomputable def m2561 : CheckedMaskMove where
  level := 4
  source := 3207
  destination := 693
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2562 in the degree row witness data. -/
noncomputable def m2562 : CheckedMaskMove where
  level := 4
  source := 7175
  destination := 693
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2563 in the degree row witness data. -/
noncomputable def m2563 : CheckedMaskMove where
  level := 4
  source := 7175
  destination := 693
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2564 in the degree row witness data. -/
noncomputable def m2564 : CheckedMaskMove where
  level := 4
  source := 7183
  destination := 695
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2565 in the degree row witness data. -/
noncomputable def m2565 : CheckedMaskMove where
  level := 4
  source := 7303
  destination := 954
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2566 in the degree row witness data. -/
noncomputable def m2566 : CheckedMaskMove where
  level := 4
  source := 7303
  destination := 954
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2567 in the degree row witness data. -/
noncomputable def m2567 : CheckedMaskMove where
  level := 4
  source := 11271
  destination := 693
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2568 in the degree row witness data. -/
noncomputable def m2568 : CheckedMaskMove where
  level := 4
  source := 11271
  destination := 693
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2569 in the degree row witness data. -/
noncomputable def m2569 : CheckedMaskMove where
  level := 4
  source := 11279
  destination := 701
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2570 in the degree row witness data. -/
noncomputable def m2570 : CheckedMaskMove where
  level := 4
  source := 11399
  destination := 1884
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2571 in the degree row witness data. -/
noncomputable def m2571 : CheckedMaskMove where
  level := 4
  source := 11399
  destination := 1884
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2572 in the degree row witness data. -/
noncomputable def m2572 : CheckedMaskMove where
  level := 4
  source := 11399
  destination := 1884
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2573 in the degree row witness data. -/
noncomputable def m2573 : CheckedMaskMove where
  level := 4
  source := 11399
  destination := 1884
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2574 in the degree row witness data. -/
noncomputable def m2574 : CheckedMaskMove where
  level := 4
  source := 15367
  destination := 954
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2575 in the degree row witness data. -/
noncomputable def m2575 : CheckedMaskMove where
  level := 4
  source := 15367
  destination := 954
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2576 in the degree row witness data. -/
noncomputable def m2576 : CheckedMaskMove where
  level := 4
  source := 15375
  destination := 1751
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2577 in the degree row witness data. -/
noncomputable def m2577 : CheckedMaskMove where
  level := 4
  source := 15375
  destination := 1751
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2578 in the degree row witness data. -/
noncomputable def m2578 : CheckedMaskMove where
  level := 4
  source := 15495
  destination := 2012
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2579 in the degree row witness data. -/
noncomputable def m2579 : CheckedMaskMove where
  level := 4
  source := 15495
  destination := 2012
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2580 in the degree row witness data. -/
noncomputable def m2580 : CheckedMaskMove where
  level := 4
  source := 3139
  destination := 122
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2581 in the degree row witness data. -/
noncomputable def m2581 : CheckedMaskMove where
  level := 4
  source := 3143
  destination := 633
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2582 in the degree row witness data. -/
noncomputable def m2582 : CheckedMaskMove where
  level := 4
  source := 3143
  destination := 633
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2583 in the degree row witness data. -/
noncomputable def m2583 : CheckedMaskMove where
  level := 4
  source := 3147
  destination := 694
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2584 in the degree row witness data. -/
noncomputable def m2584 : CheckedMaskMove where
  level := 4
  source := 3151
  destination := 761
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2585 in the degree row witness data. -/
noncomputable def m2585 : CheckedMaskMove where
  level := 4
  source := 3151
  destination := 761
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2586 in the degree row witness data. -/
noncomputable def m2586 : CheckedMaskMove where
  level := 4
  source := 3267
  destination := 246
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2587 in the degree row witness data. -/
noncomputable def m2587 : CheckedMaskMove where
  level := 4
  source := 3267
  destination := 246
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2588 in the degree row witness data. -/
noncomputable def m2588 : CheckedMaskMove where
  level := 4
  source := 3267
  destination := 246
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2589 in the degree row witness data. -/
noncomputable def m2589 : CheckedMaskMove where
  level := 4
  source := 3271
  destination := 762
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2590 in the degree row witness data. -/
noncomputable def m2590 : CheckedMaskMove where
  level := 4
  source := 7235
  destination := 700
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2591 in the degree row witness data. -/
noncomputable def m2591 : CheckedMaskMove where
  level := 4
  source := 7235
  destination := 700
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2592 in the degree row witness data. -/
noncomputable def m2592 : CheckedMaskMove where
  level := 4
  source := 7239
  destination := 762
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2593 in the degree row witness data. -/
noncomputable def m2593 : CheckedMaskMove where
  level := 4
  source := 7243
  destination := 1749
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2594 in the degree row witness data. -/
noncomputable def m2594 : CheckedMaskMove where
  level := 4
  source := 7243
  destination := 1749
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2595 in the degree row witness data. -/
noncomputable def m2595 : CheckedMaskMove where
  level := 4
  source := 7247
  destination := 1781
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2596 in the degree row witness data. -/
noncomputable def m2596 : CheckedMaskMove where
  level := 4
  source := 7363
  destination := 762
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2597 in the degree row witness data. -/
noncomputable def m2597 : CheckedMaskMove where
  level := 4
  source := 7367
  destination := 1788
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2598 in the degree row witness data. -/
noncomputable def m2598 : CheckedMaskMove where
  level := 4
  source := 7367
  destination := 1788
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2599 in the degree row witness data. -/
noncomputable def m2599 : CheckedMaskMove where
  level := 4
  source := 7367
  destination := 1788
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2600 in the degree row witness data. -/
noncomputable def m2600 : CheckedMaskMove where
  level := 4
  source := 11331
  destination := 700
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2601 in the degree row witness data. -/
noncomputable def m2601 : CheckedMaskMove where
  level := 4
  source := 11331
  destination := 700
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2602 in the degree row witness data. -/
noncomputable def m2602 : CheckedMaskMove where
  level := 4
  source := 11335
  destination := 762
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2603 in the degree row witness data. -/
noncomputable def m2603 : CheckedMaskMove where
  level := 4
  source := 11339
  destination := 1881
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2604 in the degree row witness data. -/
noncomputable def m2604 : CheckedMaskMove where
  level := 4
  source := 11339
  destination := 1881
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2605 in the degree row witness data. -/
noncomputable def m2605 : CheckedMaskMove where
  level := 4
  source := 11343
  destination := 1883
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2606 in the degree row witness data. -/
noncomputable def m2606 : CheckedMaskMove where
  level := 4
  source := 11343
  destination := 1883
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2607 in the degree row witness data. -/
noncomputable def m2607 : CheckedMaskMove where
  level := 4
  source := 11459
  destination := 956
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2608 in the degree row witness data. -/
noncomputable def m2608 : CheckedMaskMove where
  level := 4
  source := 11459
  destination := 956
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2609 in the degree row witness data. -/
noncomputable def m2609 : CheckedMaskMove where
  level := 4
  source := 11459
  destination := 956
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2610 in the degree row witness data. -/
noncomputable def m2610 : CheckedMaskMove where
  level := 4
  source := 11463
  destination := 1916
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2611 in the degree row witness data. -/
noncomputable def m2611 : CheckedMaskMove where
  level := 4
  source := 11463
  destination := 1916
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2612 in the degree row witness data. -/
noncomputable def m2612 : CheckedMaskMove where
  level := 4
  source := 15427
  destination := 956
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2613 in the degree row witness data. -/
noncomputable def m2613 : CheckedMaskMove where
  level := 4
  source := 15427
  destination := 956
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2614 in the degree row witness data. -/
noncomputable def m2614 : CheckedMaskMove where
  level := 4
  source := 15431
  destination := 958
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2615 in the degree row witness data. -/
noncomputable def m2615 : CheckedMaskMove where
  level := 4
  source := 15435
  destination := 1916
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2616 in the degree row witness data. -/
noncomputable def m2616 : CheckedMaskMove where
  level := 4
  source := 15435
  destination := 1916
  witness := ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2617 in the degree row witness data. -/
noncomputable def m2617 : CheckedMaskMove where
  level := 4
  source := 15439
  destination := 1917
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2618 in the degree row witness data. -/
noncomputable def m2618 : CheckedMaskMove where
  level := 4
  source := 15555
  destination := 1916
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2619 in the degree row witness data. -/
noncomputable def m2619 : CheckedMaskMove where
  level := 4
  source := 15555
  destination := 1916
  witness := ⟨#[5, 1, 0, 2, 3, 4], #[2, 1, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2620 in the degree row witness data. -/
noncomputable def m2620 : CheckedMaskMove where
  level := 4
  source := 15559
  destination := 2014
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2621 in the degree row witness data. -/
noncomputable def m2621 : CheckedMaskMove where
  level := 4
  source := 15559
  destination := 2014
  witness := ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2622 in the degree row witness data. -/
noncomputable def m2622 : CheckedMaskMove where
  level := 3
  source := 911
  destination := 191
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2623 in the degree row witness data. -/
noncomputable def m2623 : CheckedMaskMove where
  level := 4
  source := 3587
  destination := 61
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2624 in the degree row witness data. -/
noncomputable def m2624 : CheckedMaskMove where
  level := 4
  source := 3587
  destination := 61
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2625 in the degree row witness data. -/
noncomputable def m2625 : CheckedMaskMove where
  level := 4
  source := 3591
  destination := 123
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2626 in the degree row witness data. -/
noncomputable def m2626 : CheckedMaskMove where
  level := 4
  source := 3595
  destination := 123
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2627 in the degree row witness data. -/
noncomputable def m2627 : CheckedMaskMove where
  level := 4
  source := 3595
  destination := 123
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2628 in the degree row witness data. -/
noncomputable def m2628 : CheckedMaskMove where
  level := 4
  source := 3599
  destination := 247
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2629 in the degree row witness data. -/
noncomputable def m2629 : CheckedMaskMove where
  level := 4
  source := 3599
  destination := 247
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2630 in the degree row witness data. -/
noncomputable def m2630 : CheckedMaskMove where
  level := 4
  source := 3599
  destination := 247
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2631 in the degree row witness data. -/
noncomputable def m2631 : CheckedMaskMove where
  level := 4
  source := 3599
  destination := 247
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2632 in the degree row witness data. -/
noncomputable def m2632 : CheckedMaskMove where
  level := 4
  source := 3715
  destination := 126
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2633 in the degree row witness data. -/
noncomputable def m2633 : CheckedMaskMove where
  level := 4
  source := 3715
  destination := 126
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2634 in the degree row witness data. -/
noncomputable def m2634 : CheckedMaskMove where
  level := 4
  source := 3719
  destination := 701
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2635 in the degree row witness data. -/
noncomputable def m2635 : CheckedMaskMove where
  level := 4
  source := 7683
  destination := 663
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2636 in the degree row witness data. -/
noncomputable def m2636 : CheckedMaskMove where
  level := 4
  source := 7683
  destination := 663
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2637 in the degree row witness data. -/
noncomputable def m2637 : CheckedMaskMove where
  level := 4
  source := 7687
  destination := 695
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2638 in the degree row witness data. -/
noncomputable def m2638 : CheckedMaskMove where
  level := 4
  source := 7691
  destination := 695
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2639 in the degree row witness data. -/
noncomputable def m2639 : CheckedMaskMove where
  level := 4
  source := 7695
  destination := 759
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2640 in the degree row witness data. -/
noncomputable def m2640 : CheckedMaskMove where
  level := 4
  source := 7695
  destination := 759
  witness := ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2641 in the degree row witness data. -/
noncomputable def m2641 : CheckedMaskMove where
  level := 4
  source := 7695
  destination := 759
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2642 in the degree row witness data. -/
noncomputable def m2642 : CheckedMaskMove where
  level := 4
  source := 7695
  destination := 759
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2643 in the degree row witness data. -/
noncomputable def m2643 : CheckedMaskMove where
  level := 4
  source := 7811
  destination := 701
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2644 in the degree row witness data. -/
noncomputable def m2644 : CheckedMaskMove where
  level := 4
  source := 7815
  destination := 1751
  witness := ⟨#[1, 4, 0, 3, 2, 5], #[2, 0, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2645 in the degree row witness data. -/
noncomputable def m2645 : CheckedMaskMove where
  level := 4
  source := 11779
  destination := 663
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2646 in the degree row witness data. -/
noncomputable def m2646 : CheckedMaskMove where
  level := 4
  source := 11783
  destination := 695
  witness := ⟨#[1, 4, 0, 2, 5, 3], #[2, 0, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2647 in the degree row witness data. -/
noncomputable def m2647 : CheckedMaskMove where
  level := 4
  source := 11787
  destination := 761
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2648 in the degree row witness data. -/
noncomputable def m2648 : CheckedMaskMove where
  level := 4
  source := 11787
  destination := 761
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2649 in the degree row witness data. -/
noncomputable def m2649 : CheckedMaskMove where
  level := 4
  source := 11791
  destination := 763
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2650 in the degree row witness data. -/
noncomputable def m2650 : CheckedMaskMove where
  level := 4
  source := 11907
  destination := 926
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2651 in the degree row witness data. -/
noncomputable def m2651 : CheckedMaskMove where
  level := 4
  source := 11907
  destination := 926
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2652 in the degree row witness data. -/
noncomputable def m2652 : CheckedMaskMove where
  level := 4
  source := 11911
  destination := 1885
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2653 in the degree row witness data. -/
noncomputable def m2653 : CheckedMaskMove where
  level := 4
  source := 14227
  destination := 7100
  witness := ⟨#[5, 2, 0, 4, 3, 1], #[2, 5, 1, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2654 in the degree row witness data. -/
noncomputable def m2654 : CheckedMaskMove where
  level := 4
  source := 15875
  destination := 923
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2655 in the degree row witness data. -/
noncomputable def m2655 : CheckedMaskMove where
  level := 4
  source := 15879
  destination := 955
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2656 in the degree row witness data. -/
noncomputable def m2656 : CheckedMaskMove where
  level := 4
  source := 15879
  destination := 955
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2657 in the degree row witness data. -/
noncomputable def m2657 : CheckedMaskMove where
  level := 4
  source := 15883
  destination := 1781
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2658 in the degree row witness data. -/
noncomputable def m2658 : CheckedMaskMove where
  level := 4
  source := 15887
  destination := 1783
  witness := ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2659 in the degree row witness data. -/
noncomputable def m2659 : CheckedMaskMove where
  level := 4
  source := 15887
  destination := 1783
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2660 in the degree row witness data. -/
noncomputable def m2660 : CheckedMaskMove where
  level := 4
  source := 16003
  destination := 1885
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2661 in the degree row witness data. -/
noncomputable def m2661 : CheckedMaskMove where
  level := 4
  source := 16007
  destination := 2013
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2662 in the degree row witness data. -/
noncomputable def m2662 : CheckedMaskMove where
  level := 4
  source := 16007
  destination := 2013
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2663 in the degree row witness data. -/
noncomputable def m2663 : CheckedMaskMove where
  level := 3
  source := 939
  destination := 254
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2664 in the degree row witness data. -/
noncomputable def m2664 : CheckedMaskMove where
  level := 3
  source := 967
  destination := 254
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2665 in the degree row witness data. -/
noncomputable def m2665 : CheckedMaskMove where
  level := 3
  source := 999
  destination := 495
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2666 in the degree row witness data. -/
noncomputable def m2666 : CheckedMaskMove where
  level := 4
  source := 3651
  destination := 126
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2667 in the degree row witness data. -/
noncomputable def m2667 : CheckedMaskMove where
  level := 4
  source := 3651
  destination := 126
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2668 in the degree row witness data. -/
noncomputable def m2668 : CheckedMaskMove where
  level := 4
  source := 3655
  destination := 635
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2669 in the degree row witness data. -/
noncomputable def m2669 : CheckedMaskMove where
  level := 4
  source := 3659
  destination := 701
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2670 in the degree row witness data. -/
noncomputable def m2670 : CheckedMaskMove where
  level := 4
  source := 3663
  destination := 763
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2671 in the degree row witness data. -/
noncomputable def m2671 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2672 in the degree row witness data. -/
noncomputable def m2672 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2673 in the degree row witness data. -/
noncomputable def m2673 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2674 in the degree row witness data. -/
noncomputable def m2674 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2675 in the degree row witness data. -/
noncomputable def m2675 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2676 in the degree row witness data. -/
noncomputable def m2676 : CheckedMaskMove where
  level := 4
  source := 3783
  destination := 766
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2677 in the degree row witness data. -/
noncomputable def m2677 : CheckedMaskMove where
  level := 4
  source := 7747
  destination := 701
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2678 in the degree row witness data. -/
noncomputable def m2678 : CheckedMaskMove where
  level := 4
  source := 7751
  destination := 763
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2679 in the degree row witness data. -/
noncomputable def m2679 : CheckedMaskMove where
  level := 4
  source := 7755
  destination := 1751
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2680 in the degree row witness data. -/
noncomputable def m2680 : CheckedMaskMove where
  level := 4
  source := 7755
  destination := 1751
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2681 in the degree row witness data. -/
noncomputable def m2681 : CheckedMaskMove where
  level := 4
  source := 7759
  destination := 1783
  witness := ⟨#[1, 4, 0, 2, 3, 5], #[2, 0, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2682 in the degree row witness data. -/
noncomputable def m2682 : CheckedMaskMove where
  level := 4
  source := 7815
  destination := 1751
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2683 in the degree row witness data. -/
noncomputable def m2683 : CheckedMaskMove where
  level := 4
  source := 7875
  destination := 766
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2684 in the degree row witness data. -/
noncomputable def m2684 : CheckedMaskMove where
  level := 4
  source := 7875
  destination := 766
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2685 in the degree row witness data. -/
noncomputable def m2685 : CheckedMaskMove where
  level := 4
  source := 7879
  destination := 1789
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2686 in the degree row witness data. -/
noncomputable def m2686 : CheckedMaskMove where
  level := 4
  source := 11843
  destination := 701
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2687 in the degree row witness data. -/
noncomputable def m2687 : CheckedMaskMove where
  level := 4
  source := 11847
  destination := 763
  witness := ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2688 in the degree row witness data. -/
noncomputable def m2688 : CheckedMaskMove where
  level := 4
  source := 11851
  destination := 1883
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2689 in the degree row witness data. -/
noncomputable def m2689 : CheckedMaskMove where
  level := 4
  source := 11851
  destination := 1883
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2690 in the degree row witness data. -/
noncomputable def m2690 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2691 in the degree row witness data. -/
noncomputable def m2691 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2692 in the degree row witness data. -/
noncomputable def m2692 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2693 in the degree row witness data. -/
noncomputable def m2693 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2694 in the degree row witness data. -/
noncomputable def m2694 : CheckedMaskMove where
  level := 4
  source := 11971
  destination := 958
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2695 in the degree row witness data. -/
noncomputable def m2695 : CheckedMaskMove where
  level := 4
  source := 11971
  destination := 958
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2696 in the degree row witness data. -/
noncomputable def m2696 : CheckedMaskMove where
  level := 4
  source := 11975
  destination := 1917
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2697 in the degree row witness data. -/
noncomputable def m2697 : CheckedMaskMove where
  level := 4
  source := 15939
  destination := 957
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2698 in the degree row witness data. -/
noncomputable def m2698 : CheckedMaskMove where
  level := 4
  source := 15939
  destination := 957
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2699 in the degree row witness data. -/
noncomputable def m2699 : CheckedMaskMove where
  level := 4
  source := 15943
  destination := 959
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2700 in the degree row witness data. -/
noncomputable def m2700 : CheckedMaskMove where
  level := 4
  source := 15947
  destination := 1917
  witness := ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2701 in the degree row witness data. -/
noncomputable def m2701 : CheckedMaskMove where
  level := 4
  source := 15951
  destination := 1919
  witness := ⟨#[1, 5, 2, 0, 3, 4], #[3, 0, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2702 in the degree row witness data. -/
noncomputable def m2702 : CheckedMaskMove where
  level := 4
  source := 15951
  destination := 1919
  witness := ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2703 in the degree row witness data. -/
noncomputable def m2703 : CheckedMaskMove where
  level := 4
  source := 16007
  destination := 2013
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2704 in the degree row witness data. -/
noncomputable def m2704 : CheckedMaskMove where
  level := 4
  source := 16067
  destination := 1917
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2705 in the degree row witness data. -/
noncomputable def m2705 : CheckedMaskMove where
  level := 4
  source := 16071
  destination := 2015
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2706 in the degree row witness data. -/
noncomputable def m2706 : CheckedMaskMove where
  level := 3
  source := 943
  destination := 255
  witness := ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2707 in the degree row witness data. -/
noncomputable def m2707 : CheckedMaskMove where
  level := 4
  source := 2763
  destination := 762
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2708 in the degree row witness data. -/
noncomputable def m2708 : CheckedMaskMove where
  level := 4
  source := 2779
  destination := 1883
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2709 in the degree row witness data. -/
noncomputable def m2709 : CheckedMaskMove where
  level := 4
  source := 2779
  destination := 1883
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2710 in the degree row witness data. -/
noncomputable def m2710 : CheckedMaskMove where
  level := 4
  source := 3019
  destination := 958
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2711 in the degree row witness data. -/
noncomputable def m2711 : CheckedMaskMove where
  level := 4
  source := 3019
  destination := 958
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2712 in the degree row witness data. -/
noncomputable def m2712 : CheckedMaskMove where
  level := 4
  source := 3587
  destination := 61
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2713 in the degree row witness data. -/
noncomputable def m2713 : CheckedMaskMove where
  level := 4
  source := 3603
  destination := 123
  witness := ⟨#[1, 3, 0, 4, 5, 2], #[2, 0, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2714 in the degree row witness data. -/
noncomputable def m2714 : CheckedMaskMove where
  level := 4
  source := 3655
  destination := 635
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2715 in the degree row witness data. -/
noncomputable def m2715 : CheckedMaskMove where
  level := 4
  source := 3783
  destination := 766
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2716 in the degree row witness data. -/
noncomputable def m2716 : CheckedMaskMove where
  level := 4
  source := 3843
  destination := 126
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2717 in the degree row witness data. -/
noncomputable def m2717 : CheckedMaskMove where
  level := 4
  source := 7759
  destination := 1783
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2718 in the degree row witness data. -/
noncomputable def m2718 : CheckedMaskMove where
  level := 4
  source := 7879
  destination := 1789
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2719 in the degree row witness data. -/
noncomputable def m2719 : CheckedMaskMove where
  level := 4
  source := 10955
  destination := 5941
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2720 in the degree row witness data. -/
noncomputable def m2720 : CheckedMaskMove where
  level := 4
  source := 10955
  destination := 5941
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2721 in the degree row witness data. -/
noncomputable def m2721 : CheckedMaskMove where
  level := 4
  source := 10971
  destination := 5949
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2722 in the degree row witness data. -/
noncomputable def m2722 : CheckedMaskMove where
  level := 4
  source := 10971
  destination := 5949
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2723 in the degree row witness data. -/
noncomputable def m2723 : CheckedMaskMove where
  level := 4
  source := 11211
  destination := 5949
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2724 in the degree row witness data. -/
noncomputable def m2724 : CheckedMaskMove where
  level := 4
  source := 11211
  destination := 5949
  witness := ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2725 in the degree row witness data. -/
noncomputable def m2725 : CheckedMaskMove where
  level := 4
  source := 11779
  destination := 663
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2726 in the degree row witness data. -/
noncomputable def m2726 : CheckedMaskMove where
  level := 4
  source := 11795
  destination := 695
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2727 in the degree row witness data. -/
noncomputable def m2727 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2728 in the degree row witness data. -/
noncomputable def m2728 : CheckedMaskMove where
  level := 4
  source := 11855
  destination := 1915
  witness := ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2729 in the degree row witness data. -/
noncomputable def m2729 : CheckedMaskMove where
  level := 4
  source := 12035
  destination := 701
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2730 in the degree row witness data. -/
noncomputable def m2730 : CheckedMaskMove where
  level := 4
  source := 16071
  destination := 2015
  witness := ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2731 in the degree row witness data. -/
noncomputable def m2731 : CheckedMaskMove where
  level := 4
  source := 19147
  destination := 1916
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2732 in the degree row witness data. -/
noncomputable def m2732 : CheckedMaskMove where
  level := 4
  source := 19147
  destination := 1916
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2733 in the degree row witness data. -/
noncomputable def m2733 : CheckedMaskMove where
  level := 4
  source := 19163
  destination := 6010
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2734 in the degree row witness data. -/
noncomputable def m2734 : CheckedMaskMove where
  level := 4
  source := 19163
  destination := 6010
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2735 in the degree row witness data. -/
noncomputable def m2735 : CheckedMaskMove where
  level := 4
  source := 19403
  destination := 2014
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2736 in the degree row witness data. -/
noncomputable def m2736 : CheckedMaskMove where
  level := 4
  source := 19403
  destination := 2014
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2737 in the degree row witness data. -/
noncomputable def m2737 : CheckedMaskMove where
  level := 4
  source := 19971
  destination := 663
  witness := ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2738 in the degree row witness data. -/
noncomputable def m2738 : CheckedMaskMove where
  level := 4
  source := 19971
  destination := 663
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2739 in the degree row witness data. -/
noncomputable def m2739 : CheckedMaskMove where
  level := 4
  source := 19987
  destination := 695
  witness := ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2740 in the degree row witness data. -/
noncomputable def m2740 : CheckedMaskMove where
  level := 4
  source := 20227
  destination := 701
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2741 in the degree row witness data. -/
noncomputable def m2741 : CheckedMaskMove where
  level := 4
  source := 27339
  destination := 7100
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2742 in the degree row witness data. -/
noncomputable def m2742 : CheckedMaskMove where
  level := 4
  source := 27339
  destination := 7100
  witness := ⟨#[5, 2, 0, 3, 1, 4], #[2, 4, 1, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2743 in the degree row witness data. -/
noncomputable def m2743 : CheckedMaskMove where
  level := 4
  source := 27355
  destination := 7101
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2744 in the degree row witness data. -/
noncomputable def m2744 : CheckedMaskMove where
  level := 4
  source := 27355
  destination := 7101
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2745 in the degree row witness data. -/
noncomputable def m2745 : CheckedMaskMove where
  level := 4
  source := 27595
  destination := 7101
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2746 in the degree row witness data. -/
noncomputable def m2746 : CheckedMaskMove where
  level := 4
  source := 28163
  destination := 923
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2747 in the degree row witness data. -/
noncomputable def m2747 : CheckedMaskMove where
  level := 4
  source := 28179
  destination := 955
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2748 in the degree row witness data. -/
noncomputable def m2748 : CheckedMaskMove where
  level := 4
  source := 28179
  destination := 955
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2749 in the degree row witness data. -/
noncomputable def m2749 : CheckedMaskMove where
  level := 4
  source := 28419
  destination := 957
  witness := ⟨#[2, 3, 1, 4, 5, 0], #[5, 2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2750 in the degree row witness data. -/
noncomputable def m2750 : CheckedMaskMove where
  level := 4
  source := 28419
  destination := 957
  witness := ⟨#[3, 2, 0, 4, 5, 1], #[2, 5, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2751 in the degree row witness data. -/
noncomputable def m2751 : CheckedMaskMove where
  level := 5
  source := 27019
  destination := 2554
  witness := ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2752 in the degree row witness data. -/
noncomputable def m2752 : CheckedMaskMove where
  level := 5
  source := 27035
  destination := 6905
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2753 in the degree row witness data. -/
noncomputable def m2753 : CheckedMaskMove where
  level := 5
  source := 27531
  destination := 3066
  witness := ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2754 in the degree row witness data. -/
noncomputable def m2754 : CheckedMaskMove where
  level := 5
  source := 30723
  destination := 125
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2755 in the degree row witness data. -/
noncomputable def m2755 : CheckedMaskMove where
  level := 5
  source := 30723
  destination := 125
  witness := ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2756 in the degree row witness data. -/
noncomputable def m2756 : CheckedMaskMove where
  level := 5
  source := 30739
  destination := 251
  witness := ⟨#[1, 3, 0, 4, 5, 2, 6], #[2, 0, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2757 in the degree row witness data. -/
noncomputable def m2757 : CheckedMaskMove where
  level := 5
  source := 30739
  destination := 251
  witness := ⟨#[1, 3, 0, 5, 6, 2, 4], #[2, 0, 5, 1, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2758 in the degree row witness data. -/
noncomputable def m2758 : CheckedMaskMove where
  level := 5
  source := 31235
  destination := 254
  witness := ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2759 in the degree row witness data. -/
noncomputable def m2759 : CheckedMaskMove where
  level := 5
  source := 92555
  destination := 39541
  witness := ⟨#[3, 2, 0, 1, 4, 5, 6], #[2, 3, 1, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2760 in the degree row witness data. -/
noncomputable def m2760 : CheckedMaskMove where
  level := 5
  source := 92571
  destination := 43885
  witness := ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2761 in the degree row witness data. -/
noncomputable def m2761 : CheckedMaskMove where
  level := 5
  source := 93067
  destination := 41966
  witness := ⟨#[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2762 in the degree row witness data. -/
noncomputable def m2762 : CheckedMaskMove where
  level := 5
  source := 96259
  destination := 2359
  witness := ⟨#[1, 4, 0, 2, 5, 3, 6], #[2, 0, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2763 in the degree row witness data. -/
noncomputable def m2763 : CheckedMaskMove where
  level := 5
  source := 96259
  destination := 2359
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2764 in the degree row witness data. -/
noncomputable def m2764 : CheckedMaskMove where
  level := 5
  source := 96275
  destination := 2423
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2765 in the degree row witness data. -/
noncomputable def m2765 : CheckedMaskMove where
  level := 5
  source := 96275
  destination := 2423
  witness := ⟨#[1, 4, 0, 3, 6, 2, 5], #[2, 0, 5, 3, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2766 in the degree row witness data. -/
noncomputable def m2766 : CheckedMaskMove where
  level := 5
  source := 96771
  destination := 2429
  witness := ⟨#[3, 2, 0, 4, 5, 1, 6], #[2, 5, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2767 in the degree row witness data. -/
noncomputable def m2767 : CheckedMaskMove where
  level := 5
  source := 158091
  destination := 39541
  witness := ⟨#[3, 2, 0, 1, 4, 6, 5], #[2, 3, 1, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2768 in the degree row witness data. -/
noncomputable def m2768 : CheckedMaskMove where
  level := 5
  source := 158107
  destination := 44467
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2769 in the degree row witness data. -/
noncomputable def m2769 : CheckedMaskMove where
  level := 5
  source := 158107
  destination := 44467
  witness := ⟨#[1, 3, 0, 2, 4, 6, 5], #[2, 0, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2770 in the degree row witness data. -/
noncomputable def m2770 : CheckedMaskMove where
  level := 5
  source := 158603
  destination := 42486
  witness := ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2771 in the degree row witness data. -/
noncomputable def m2771 : CheckedMaskMove where
  level := 5
  source := 158603
  destination := 42486
  witness := ⟨#[3, 1, 0, 2, 4, 6, 5], #[2, 1, 3, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2772 in the degree row witness data. -/
noncomputable def m2772 : CheckedMaskMove where
  level := 5
  source := 161795
  destination := 2359
  witness := ⟨#[1, 4, 0, 2, 5, 6, 3], #[2, 0, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2773 in the degree row witness data. -/
noncomputable def m2773 : CheckedMaskMove where
  level := 5
  source := 161795
  destination := 2359
  witness := ⟨#[1, 4, 0, 2, 6, 5, 3], #[2, 0, 3, 6, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2774 in the degree row witness data. -/
noncomputable def m2774 : CheckedMaskMove where
  level := 5
  source := 161811
  destination := 2863
  witness := ⟨#[1, 5, 0, 2, 6, 4, 3], #[2, 0, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2775 in the degree row witness data. -/
noncomputable def m2775 : CheckedMaskMove where
  level := 5
  source := 161811
  destination := 2863
  witness := ⟨#[1, 5, 0, 3, 6, 4, 2], #[2, 0, 6, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2776 in the degree row witness data. -/
noncomputable def m2776 : CheckedMaskMove where
  level := 5
  source := 162307
  destination := 2878
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2777 in the degree row witness data. -/
noncomputable def m2777 : CheckedMaskMove where
  level := 5
  source := 223627
  destination := 40565
  witness := ⟨#[3, 2, 0, 1, 4, 5, 6], #[2, 3, 1, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2778 in the degree row witness data. -/
noncomputable def m2778 : CheckedMaskMove where
  level := 5
  source := 223643
  destination := 48757
  witness := ⟨#[2, 3, 1, 0, 4, 5, 6], #[3, 2, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2779 in the degree row witness data. -/
noncomputable def m2779 : CheckedMaskMove where
  level := 5
  source := 224139
  destination := 48757
  witness := ⟨#[3, 2, 0, 1, 4, 5, 6], #[2, 3, 1, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2780 in the degree row witness data. -/
noncomputable def m2780 : CheckedMaskMove where
  level := 5
  source := 227331
  destination := 2875
  witness := ⟨#[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2781 in the degree row witness data. -/
noncomputable def m2781 : CheckedMaskMove where
  level := 5
  source := 227347
  destination := 6831
  witness := ⟨#[1, 5, 0, 2, 6, 3, 4], #[2, 0, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2782 in the degree row witness data. -/
noncomputable def m2782 : CheckedMaskMove where
  level := 5
  source := 227843
  destination := 6845
  witness := ⟨#[4, 2, 0, 1, 6, 3, 5], #[2, 3, 1, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2783 in the degree row witness data. -/
noncomputable def m2783 : CheckedMaskMove where
  level := 5
  source := 289163
  destination := 6908
  witness := ⟨#[3, 1, 0, 5, 2, 4, 6], #[2, 1, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2784 in the degree row witness data. -/
noncomputable def m2784 : CheckedMaskMove where
  level := 5
  source := 289163
  destination := 6908
  witness := ⟨#[3, 2, 0, 4, 1, 5, 6], #[2, 4, 1, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2785 in the degree row witness data. -/
noncomputable def m2785 : CheckedMaskMove where
  level := 5
  source := 289179
  destination := 39674
  witness := ⟨#[2, 1, 0, 5, 3, 4, 6], #[2, 1, 0, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2786 in the degree row witness data. -/
noncomputable def m2786 : CheckedMaskMove where
  level := 5
  source := 289675
  destination := 7164
  witness := ⟨#[3, 1, 0, 5, 2, 4, 6], #[2, 1, 4, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2787 in the degree row witness data. -/
noncomputable def m2787 : CheckedMaskMove where
  level := 5
  source := 289675
  destination := 7164
  witness := ⟨#[4, 1, 0, 5, 2, 3, 6], #[2, 1, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2788 in the degree row witness data. -/
noncomputable def m2788 : CheckedMaskMove where
  level := 5
  source := 292867
  destination := 2359
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2789 in the degree row witness data. -/
noncomputable def m2789 : CheckedMaskMove where
  level := 5
  source := 292867
  destination := 2359
  witness := ⟨#[1, 4, 0, 5, 3, 2, 6], #[2, 0, 5, 4, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2790 in the degree row witness data. -/
noncomputable def m2790 : CheckedMaskMove where
  level := 5
  source := 292883
  destination := 2423
  witness := ⟨#[1, 4, 0, 5, 3, 2, 6], #[2, 0, 5, 4, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2791 in the degree row witness data. -/
noncomputable def m2791 : CheckedMaskMove where
  level := 5
  source := 292883
  destination := 2423
  witness := ⟨#[1, 4, 0, 6, 3, 2, 5], #[2, 0, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2792 in the degree row witness data. -/
noncomputable def m2792 : CheckedMaskMove where
  level := 5
  source := 293379
  destination := 2429
  witness := ⟨#[3, 2, 0, 5, 4, 1, 6], #[2, 5, 1, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2793 in the degree row witness data. -/
noncomputable def m2793 : CheckedMaskMove where
  level := 5
  source := 354699
  destination := 43900
  witness := ⟨#[5, 2, 0, 3, 1, 4, 6], #[2, 4, 1, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2794 in the degree row witness data. -/
noncomputable def m2794 : CheckedMaskMove where
  level := 5
  source := 354715
  destination := 48053
  witness := ⟨#[3, 2, 0, 5, 4, 1, 6], #[2, 5, 1, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2795 in the degree row witness data. -/
noncomputable def m2795 : CheckedMaskMove where
  level := 5
  source := 355211
  destination := 44026
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2796 in the degree row witness data. -/
noncomputable def m2796 : CheckedMaskMove where
  level := 5
  source := 358403
  destination := 2875
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2797 in the degree row witness data. -/
noncomputable def m2797 : CheckedMaskMove where
  level := 5
  source := 358419
  destination := 2939
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2798 in the degree row witness data. -/
noncomputable def m2798 : CheckedMaskMove where
  level := 5
  source := 358915
  destination := 2941
  witness := ⟨#[3, 2, 0, 4, 5, 1, 6], #[2, 5, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2799 in the degree row witness data. -/
noncomputable def m2799 : CheckedMaskMove where
  level := 5
  source := 420235
  destination := 44474
  witness := ⟨#[4, 3, 0, 2, 1, 6, 5], #[2, 4, 3, 1, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end

/- ENReplay.RowMoves000325.P007 -/
section
namespace EN.Certificate.RowMoves000325

/-- The checked relabeling at position 2800 in the degree row witness data. -/
noncomputable def m2800 : CheckedMaskMove where
  level := 5
  source := 420251
  destination := 113971
  witness := ⟨#[2, 4, 0, 1, 3, 5, 6], #[2, 3, 0, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2801 in the degree row witness data. -/
noncomputable def m2801 : CheckedMaskMove where
  level := 5
  source := 420747
  destination := 59132
  witness := ⟨#[5, 1, 0, 3, 2, 6, 4], #[2, 1, 4, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2802 in the degree row witness data. -/
noncomputable def m2802 : CheckedMaskMove where
  level := 5
  source := 420747
  destination := 59132
  witness := ⟨#[6, 1, 0, 3, 2, 5, 4], #[2, 1, 4, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2803 in the degree row witness data. -/
noncomputable def m2803 : CheckedMaskMove where
  level := 5
  source := 423939
  destination := 41953
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2804 in the degree row witness data. -/
noncomputable def m2804 : CheckedMaskMove where
  level := 5
  source := 423939
  destination := 41953
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2805 in the degree row witness data. -/
noncomputable def m2805 : CheckedMaskMove where
  level := 5
  source := 423955
  destination := 41955
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2806 in the degree row witness data. -/
noncomputable def m2806 : CheckedMaskMove where
  level := 5
  source := 423955
  destination := 41955
  witness := ⟨#[0, 6, 1, 4, 5, 2, 3], #[0, 2, 5, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2807 in the degree row witness data. -/
noncomputable def m2807 : CheckedMaskMove where
  level := 5
  source := 424451
  destination := 42109
  witness := ⟨#[5, 2, 0, 3, 6, 1, 4], #[2, 5, 1, 3, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2808 in the degree row witness data. -/
noncomputable def m2808 : CheckedMaskMove where
  level := 5
  source := 485771
  destination := 48825
  witness := ⟨#[4, 3, 0, 1, 2, 5, 6], #[2, 3, 4, 1, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2809 in the degree row witness data. -/
noncomputable def m2809 : CheckedMaskMove where
  level := 5
  source := 485787
  destination := 114041
  witness := ⟨#[2, 5, 1, 0, 3, 4, 6], #[3, 2, 0, 4, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2810 in the degree row witness data. -/
noncomputable def m2810 : CheckedMaskMove where
  level := 5
  source := 486283
  destination := 114041
  witness := ⟨#[5, 2, 0, 1, 3, 4, 6], #[2, 3, 1, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2811 in the degree row witness data. -/
noncomputable def m2811 : CheckedMaskMove where
  level := 5
  source := 489475
  destination := 42103
  witness := ⟨#[3, 4, 0, 2, 6, 1, 5], #[2, 5, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2812 in the degree row witness data. -/
noncomputable def m2812 : CheckedMaskMove where
  level := 5
  source := 489491
  destination := 42223
  witness := ⟨#[2, 5, 0, 3, 6, 1, 4], #[2, 5, 0, 3, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2813 in the degree row witness data. -/
noncomputable def m2813 : CheckedMaskMove where
  level := 5
  source := 489987
  destination := 42235
  witness := ⟨#[4, 3, 0, 2, 6, 1, 5], #[2, 5, 3, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2814 in the degree row witness data. -/
noncomputable def m2814 : CheckedMaskMove where
  level := 5
  source := 551307
  destination := 6908
  witness := ⟨#[3, 2, 0, 4, 1, 6, 5], #[2, 4, 1, 0, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2815 in the degree row witness data. -/
noncomputable def m2815 : CheckedMaskMove where
  level := 5
  source := 551323
  destination := 44281
  witness := ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2816 in the degree row witness data. -/
noncomputable def m2816 : CheckedMaskMove where
  level := 5
  source := 551323
  destination := 44281
  witness := ⟨#[1, 3, 0, 4, 2, 6, 5], #[2, 0, 4, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2817 in the degree row witness data. -/
noncomputable def m2817 : CheckedMaskMove where
  level := 5
  source := 551819
  destination := 7932
  witness := ⟨#[3, 1, 0, 5, 2, 6, 4], #[2, 1, 4, 0, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2818 in the degree row witness data. -/
noncomputable def m2818 : CheckedMaskMove where
  level := 5
  source := 555011
  destination := 2359
  witness := ⟨#[1, 4, 0, 5, 2, 6, 3], #[2, 0, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2819 in the degree row witness data. -/
noncomputable def m2819 : CheckedMaskMove where
  level := 5
  source := 555011
  destination := 2359
  witness := ⟨#[1, 4, 0, 6, 2, 5, 3], #[2, 0, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2820 in the degree row witness data. -/
noncomputable def m2820 : CheckedMaskMove where
  level := 5
  source := 555027
  destination := 2863
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2821 in the degree row witness data. -/
noncomputable def m2821 : CheckedMaskMove where
  level := 5
  source := 555027
  destination := 2863
  witness := ⟨#[1, 5, 0, 6, 3, 4, 2], #[2, 0, 6, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2822 in the degree row witness data. -/
noncomputable def m2822 : CheckedMaskMove where
  level := 5
  source := 555523
  destination := 2878
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2823 in the degree row witness data. -/
noncomputable def m2823 : CheckedMaskMove where
  level := 5
  source := 616843
  destination := 44474
  witness := ⟨#[4, 3, 0, 2, 1, 5, 6], #[2, 4, 3, 1, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2824 in the degree row witness data. -/
noncomputable def m2824 : CheckedMaskMove where
  level := 5
  source := 616859
  destination := 111990
  witness := ⟨#[2, 4, 0, 3, 1, 5, 6], #[2, 4, 0, 3, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2825 in the degree row witness data. -/
noncomputable def m2825 : CheckedMaskMove where
  level := 5
  source := 617355
  destination := 48764
  witness := ⟨#[5, 2, 0, 3, 1, 4, 6], #[2, 4, 1, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2826 in the degree row witness data. -/
noncomputable def m2826 : CheckedMaskMove where
  level := 5
  source := 620547
  destination := 41953
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2827 in the degree row witness data. -/
noncomputable def m2827 : CheckedMaskMove where
  level := 5
  source := 620547
  destination := 41953
  witness := ⟨#[0, 6, 1, 5, 3, 2, 4], #[0, 2, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2828 in the degree row witness data. -/
noncomputable def m2828 : CheckedMaskMove where
  level := 5
  source := 620563
  destination := 41955
  witness := ⟨#[0, 6, 1, 5, 3, 2, 4], #[0, 2, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2829 in the degree row witness data. -/
noncomputable def m2829 : CheckedMaskMove where
  level := 5
  source := 620563
  destination := 41955
  witness := ⟨#[0, 6, 1, 5, 4, 2, 3], #[0, 2, 5, 6, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2830 in the degree row witness data. -/
noncomputable def m2830 : CheckedMaskMove where
  level := 5
  source := 621059
  destination := 42109
  witness := ⟨#[5, 2, 0, 6, 3, 1, 4], #[2, 5, 1, 4, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2831 in the degree row witness data. -/
noncomputable def m2831 : CheckedMaskMove where
  level := 5
  source := 682379
  destination := 43900
  witness := ⟨#[5, 2, 0, 3, 1, 6, 4], #[2, 4, 1, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2832 in the degree row witness data. -/
noncomputable def m2832 : CheckedMaskMove where
  level := 5
  source := 682395
  destination := 111989
  witness := ⟨#[0, 3, 1, 4, 5, 6, 2], #[0, 2, 6, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2833 in the degree row witness data. -/
noncomputable def m2833 : CheckedMaskMove where
  level := 5
  source := 682395
  destination := 111989
  witness := ⟨#[1, 4, 0, 3, 2, 6, 5], #[2, 0, 4, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2834 in the degree row witness data. -/
noncomputable def m2834 : CheckedMaskMove where
  level := 5
  source := 682891
  destination := 44924
  witness := ⟨#[4, 0, 1, 5, 3, 6, 2], #[1, 2, 6, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2835 in the degree row witness data. -/
noncomputable def m2835 : CheckedMaskMove where
  level := 5
  source := 682891
  destination := 44924
  witness := ⟨#[5, 1, 0, 4, 2, 6, 3], #[2, 1, 4, 6, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2836 in the degree row witness data. -/
noncomputable def m2836 : CheckedMaskMove where
  level := 5
  source := 686083
  destination := 2875
  witness := ⟨#[2, 3, 0, 4, 5, 6, 1], #[2, 6, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2837 in the degree row witness data. -/
noncomputable def m2837 : CheckedMaskMove where
  level := 5
  source := 686099
  destination := 7153
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2838 in the degree row witness data. -/
noncomputable def m2838 : CheckedMaskMove where
  level := 5
  source := 686595
  destination := 7741
  witness := ⟨#[3, 2, 0, 5, 6, 4, 1], #[2, 6, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2839 in the degree row witness data. -/
noncomputable def m2839 : CheckedMaskMove where
  level := 5
  source := 747915
  destination := 48825
  witness := ⟨#[4, 3, 0, 1, 2, 6, 5], #[2, 3, 4, 1, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2840 in the degree row witness data. -/
noncomputable def m2840 : CheckedMaskMove where
  level := 5
  source := 747931
  destination := 120570
  witness := ⟨#[1, 5, 2, 0, 3, 6, 4], #[3, 0, 2, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2841 in the degree row witness data. -/
noncomputable def m2841 : CheckedMaskMove where
  level := 5
  source := 748427
  destination := 120570
  witness := ⟨#[5, 1, 0, 2, 3, 6, 4], #[2, 1, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2842 in the degree row witness data. -/
noncomputable def m2842 : CheckedMaskMove where
  level := 5
  source := 751619
  destination := 42103
  witness := ⟨#[3, 4, 0, 1, 5, 6, 2], #[2, 3, 6, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2843 in the degree row witness data. -/
noncomputable def m2843 : CheckedMaskMove where
  level := 5
  source := 751619
  destination := 42103
  witness := ⟨#[3, 4, 0, 2, 6, 5, 1], #[2, 6, 3, 0, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2844 in the degree row witness data. -/
noncomputable def m2844 : CheckedMaskMove where
  level := 5
  source := 751635
  destination := 44009
  witness := ⟨#[0, 6, 1, 3, 5, 4, 2], #[0, 2, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2845 in the degree row witness data. -/
noncomputable def m2845 : CheckedMaskMove where
  level := 5
  source := 752131
  destination := 44349
  witness := ⟨#[5, 2, 0, 4, 6, 3, 1], #[2, 6, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2846 in the degree row witness data. -/
noncomputable def m2846 : CheckedMaskMove where
  level := 5
  source := 813451
  destination := 7932
  witness := ⟨#[3, 2, 0, 4, 1, 5, 6], #[2, 4, 1, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2847 in the degree row witness data. -/
noncomputable def m2847 : CheckedMaskMove where
  level := 5
  source := 813467
  destination := 44540
  witness := ⟨#[3, 2, 0, 5, 1, 4, 6], #[2, 4, 1, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2848 in the degree row witness data. -/
noncomputable def m2848 : CheckedMaskMove where
  level := 5
  source := 813963
  destination := 15868
  witness := ⟨#[3, 2, 0, 5, 1, 4, 6], #[2, 4, 1, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2849 in the degree row witness data. -/
noncomputable def m2849 : CheckedMaskMove where
  level := 5
  source := 813963
  destination := 15868
  witness := ⟨#[4, 2, 0, 5, 1, 3, 6], #[2, 4, 1, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2850 in the degree row witness data. -/
noncomputable def m2850 : CheckedMaskMove where
  level := 5
  source := 817155
  destination := 2875
  witness := ⟨#[2, 3, 0, 6, 1, 4, 5], #[2, 4, 0, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2851 in the degree row witness data. -/
noncomputable def m2851 : CheckedMaskMove where
  level := 5
  source := 817171
  destination := 6831
  witness := ⟨#[1, 5, 0, 6, 2, 3, 4], #[2, 0, 4, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2852 in the degree row witness data. -/
noncomputable def m2852 : CheckedMaskMove where
  level := 5
  source := 817667
  destination := 6845
  witness := ⟨#[4, 2, 0, 6, 1, 3, 5], #[2, 4, 1, 5, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2853 in the degree row witness data. -/
noncomputable def m2853 : CheckedMaskMove where
  level := 5
  source := 878987
  destination := 44924
  witness := ⟨#[5, 2, 0, 3, 1, 4, 6], #[2, 4, 1, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2854 in the degree row witness data. -/
noncomputable def m2854 : CheckedMaskMove where
  level := 5
  source := 879003
  destination := 112122
  witness := ⟨#[4, 3, 0, 5, 1, 2, 6], #[2, 4, 5, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2855 in the degree row witness data. -/
noncomputable def m2855 : CheckedMaskMove where
  level := 5
  source := 879499
  destination := 48892
  witness := ⟨#[5, 2, 0, 4, 1, 3, 6], #[2, 4, 1, 5, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2856 in the degree row witness data. -/
noncomputable def m2856 : CheckedMaskMove where
  level := 5
  source := 882691
  destination := 42103
  witness := ⟨#[3, 4, 0, 6, 2, 1, 5], #[2, 5, 4, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2857 in the degree row witness data. -/
noncomputable def m2857 : CheckedMaskMove where
  level := 5
  source := 882707
  destination := 42223
  witness := ⟨#[2, 5, 0, 6, 3, 1, 4], #[2, 5, 0, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2858 in the degree row witness data. -/
noncomputable def m2858 : CheckedMaskMove where
  level := 5
  source := 883203
  destination := 42235
  witness := ⟨#[4, 3, 0, 6, 2, 1, 5], #[2, 5, 4, 1, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2859 in the degree row witness data. -/
noncomputable def m2859 : CheckedMaskMove where
  level := 5
  source := 944523
  destination := 44924
  witness := ⟨#[5, 2, 0, 3, 1, 6, 4], #[2, 4, 1, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2860 in the degree row witness data. -/
noncomputable def m2860 : CheckedMaskMove where
  level := 5
  source := 944539
  destination := 120570
  witness := ⟨#[2, 4, 1, 3, 0, 6, 5], #[4, 2, 0, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2861 in the degree row witness data. -/
noncomputable def m2861 : CheckedMaskMove where
  level := 5
  source := 945035
  destination := 61308
  witness := ⟨#[5, 2, 0, 3, 1, 6, 4], #[2, 4, 1, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2862 in the degree row witness data. -/
noncomputable def m2862 : CheckedMaskMove where
  level := 5
  source := 945035
  destination := 61308
  witness := ⟨#[6, 2, 0, 3, 1, 5, 4], #[2, 4, 1, 3, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2863 in the degree row witness data. -/
noncomputable def m2863 : CheckedMaskMove where
  level := 5
  source := 948227
  destination := 42103
  witness := ⟨#[3, 4, 0, 5, 1, 6, 2], #[2, 4, 6, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2864 in the degree row witness data. -/
noncomputable def m2864 : CheckedMaskMove where
  level := 5
  source := 948227
  destination := 42103
  witness := ⟨#[3, 4, 0, 6, 2, 5, 1], #[2, 6, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2865 in the degree row witness data. -/
noncomputable def m2865 : CheckedMaskMove where
  level := 5
  source := 948243
  destination := 44009
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2866 in the degree row witness data. -/
noncomputable def m2866 : CheckedMaskMove where
  level := 5
  source := 948739
  destination := 44349
  witness := ⟨#[5, 2, 0, 6, 4, 3, 1], #[2, 6, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2867 in the degree row witness data. -/
noncomputable def m2867 : CheckedMaskMove where
  level := 5
  source := 1010059
  destination := 61308
  witness := ⟨#[4, 3, 1, 2, 0, 5, 6], #[4, 2, 3, 1, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2868 in the degree row witness data. -/
noncomputable def m2868 : CheckedMaskMove where
  level := 5
  source := 1010075
  destination := 122748
  witness := ⟨#[2, 6, 3, 0, 1, 4, 5], #[3, 4, 0, 2, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2869 in the degree row witness data. -/
noncomputable def m2869 : CheckedMaskMove where
  level := 5
  source := 1010571
  destination := 122748
  witness := ⟨#[6, 2, 0, 3, 1, 4, 5], #[2, 4, 1, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2870 in the degree row witness data. -/
noncomputable def m2870 : CheckedMaskMove where
  level := 5
  source := 1013763
  destination := 58935
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2871 in the degree row witness data. -/
noncomputable def m2871 : CheckedMaskMove where
  level := 5
  source := 1013763
  destination := 58935
  witness := ⟨#[3, 4, 0, 5, 6, 1, 2], #[2, 5, 6, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2872 in the degree row witness data. -/
noncomputable def m2872 : CheckedMaskMove where
  level := 5
  source := 1013779
  destination := 59063
  witness := ⟨#[3, 4, 0, 5, 6, 1, 2], #[2, 5, 6, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2873 in the degree row witness data. -/
noncomputable def m2873 : CheckedMaskMove where
  level := 5
  source := 1014275
  destination := 59067
  witness := ⟨#[4, 3, 0, 5, 6, 1, 2], #[2, 5, 6, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2874 in the degree row witness data. -/
noncomputable def m2874 : CheckedMaskMove where
  level := 4
  source := 3607
  destination := 247
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2875 in the degree row witness data. -/
noncomputable def m2875 : CheckedMaskMove where
  level := 4
  source := 3607
  destination := 247
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2876 in the degree row witness data. -/
noncomputable def m2876 : CheckedMaskMove where
  level := 4
  source := 3607
  destination := 247
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2877 in the degree row witness data. -/
noncomputable def m2877 : CheckedMaskMove where
  level := 4
  source := 3843
  destination := 126
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2878 in the degree row witness data. -/
noncomputable def m2878 : CheckedMaskMove where
  level := 4
  source := 3847
  destination := 701
  witness := ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2879 in the degree row witness data. -/
noncomputable def m2879 : CheckedMaskMove where
  level := 4
  source := 11799
  destination := 759
  witness := ⟨#[0, 5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2880 in the degree row witness data. -/
noncomputable def m2880 : CheckedMaskMove where
  level := 4
  source := 11799
  destination := 759
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2881 in the degree row witness data. -/
noncomputable def m2881 : CheckedMaskMove where
  level := 4
  source := 11799
  destination := 759
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2882 in the degree row witness data. -/
noncomputable def m2882 : CheckedMaskMove where
  level := 4
  source := 12039
  destination := 1751
  witness := ⟨#[1, 4, 0, 3, 5, 2], #[2, 0, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2883 in the degree row witness data. -/
noncomputable def m2883 : CheckedMaskMove where
  level := 4
  source := 19991
  destination := 763
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2884 in the degree row witness data. -/
noncomputable def m2884 : CheckedMaskMove where
  level := 4
  source := 20231
  destination := 1883
  witness := ⟨#[1, 3, 0, 5, 4, 2], #[2, 0, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2885 in the degree row witness data. -/
noncomputable def m2885 : CheckedMaskMove where
  level := 4
  source := 28183
  destination := 1783
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2886 in the degree row witness data. -/
noncomputable def m2886 : CheckedMaskMove where
  level := 4
  source := 28183
  destination := 1783
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2887 in the degree row witness data. -/
noncomputable def m2887 : CheckedMaskMove where
  level := 4
  source := 28423
  destination := 1917
  witness := ⟨#[2, 4, 1, 3, 5, 0], #[5, 2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2888 in the degree row witness data. -/
noncomputable def m2888 : CheckedMaskMove where
  level := 5
  source := 30723
  destination := 125
  witness := ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2889 in the degree row witness data. -/
noncomputable def m2889 : CheckedMaskMove where
  level := 5
  source := 30739
  destination := 251
  witness := ⟨#[1, 3, 0, 4, 6, 2, 5], #[2, 0, 5, 1, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2890 in the degree row witness data. -/
noncomputable def m2890 : CheckedMaskMove where
  level := 5
  source := 30743
  destination := 503
  witness := ⟨#[1, 4, 0, 2, 5, 3, 6], #[2, 0, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2891 in the degree row witness data. -/
noncomputable def m2891 : CheckedMaskMove where
  level := 5
  source := 30743
  destination := 503
  witness := ⟨#[1, 4, 0, 2, 6, 3, 5], #[2, 0, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2892 in the degree row witness data. -/
noncomputable def m2892 : CheckedMaskMove where
  level := 5
  source := 30743
  destination := 503
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2893 in the degree row witness data. -/
noncomputable def m2893 : CheckedMaskMove where
  level := 5
  source := 31235
  destination := 254
  witness := ⟨#[3, 1, 0, 4, 5, 2, 6], #[2, 1, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2894 in the degree row witness data. -/
noncomputable def m2894 : CheckedMaskMove where
  level := 5
  source := 31239
  destination := 2429
  witness := ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2895 in the degree row witness data. -/
noncomputable def m2895 : CheckedMaskMove where
  level := 5
  source := 96279
  destination := 2551
  witness := ⟨#[1, 4, 0, 2, 5, 3, 6], #[2, 0, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2896 in the degree row witness data. -/
noncomputable def m2896 : CheckedMaskMove where
  level := 5
  source := 96279
  destination := 2551
  witness := ⟨#[1, 4, 0, 2, 6, 3, 5], #[2, 0, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2897 in the degree row witness data. -/
noncomputable def m2897 : CheckedMaskMove where
  level := 5
  source := 96279
  destination := 2551
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2898 in the degree row witness data. -/
noncomputable def m2898 : CheckedMaskMove where
  level := 5
  source := 96775
  destination := 6583
  witness := ⟨#[1, 4, 0, 3, 5, 2, 6], #[2, 0, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2899 in the degree row witness data. -/
noncomputable def m2899 : CheckedMaskMove where
  level := 5
  source := 161815
  destination := 2927
  witness := ⟨#[1, 5, 0, 2, 6, 4, 3], #[2, 0, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2900 in the degree row witness data. -/
noncomputable def m2900 : CheckedMaskMove where
  level := 5
  source := 162307
  destination := 2878
  witness := ⟨#[5, 1, 0, 2, 6, 4, 3], #[2, 1, 3, 6, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2901 in the degree row witness data. -/
noncomputable def m2901 : CheckedMaskMove where
  level := 5
  source := 162311
  destination := 6845
  witness := ⟨#[3, 2, 0, 1, 6, 4, 5], #[2, 3, 1, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2902 in the degree row witness data. -/
noncomputable def m2902 : CheckedMaskMove where
  level := 5
  source := 227351
  destination := 6895
  witness := ⟨#[1, 5, 0, 2, 6, 3, 4], #[2, 0, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2903 in the degree row witness data. -/
noncomputable def m2903 : CheckedMaskMove where
  level := 5
  source := 227847
  destination := 7101
  witness := ⟨#[3, 2, 0, 1, 6, 4, 5], #[2, 3, 1, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2904 in the degree row witness data. -/
noncomputable def m2904 : CheckedMaskMove where
  level := 5
  source := 292887
  destination := 2927
  witness := ⟨#[1, 5, 0, 4, 3, 2, 6], #[2, 0, 5, 4, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2905 in the degree row witness data. -/
noncomputable def m2905 : CheckedMaskMove where
  level := 5
  source := 293383
  destination := 6843
  witness := ⟨#[1, 3, 0, 5, 4, 2, 6], #[2, 0, 5, 1, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2906 in the degree row witness data. -/
noncomputable def m2906 : CheckedMaskMove where
  level := 5
  source := 358423
  destination := 6895
  witness := ⟨#[1, 5, 0, 3, 4, 2, 6], #[2, 0, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2907 in the degree row witness data. -/
noncomputable def m2907 : CheckedMaskMove where
  level := 5
  source := 358919
  destination := 7095
  witness := ⟨#[2, 4, 0, 3, 5, 1, 6], #[2, 5, 0, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2908 in the degree row witness data. -/
noncomputable def m2908 : CheckedMaskMove where
  level := 5
  source := 423939
  destination := 41953
  witness := ⟨#[0, 6, 1, 2, 4, 3, 5], #[0, 2, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2909 in the degree row witness data. -/
noncomputable def m2909 : CheckedMaskMove where
  level := 5
  source := 423959
  destination := 41959
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2910 in the degree row witness data. -/
noncomputable def m2910 : CheckedMaskMove where
  level := 5
  source := 424455
  destination := 44343
  witness := ⟨#[3, 4, 0, 2, 6, 1, 5], #[2, 5, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2911 in the degree row witness data. -/
noncomputable def m2911 : CheckedMaskMove where
  level := 5
  source := 489495
  destination := 44007
  witness := ⟨#[0, 6, 1, 3, 5, 2, 4], #[0, 2, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2912 in the degree row witness data. -/
noncomputable def m2912 : CheckedMaskMove where
  level := 5
  source := 489991
  destination := 44407
  witness := ⟨#[3, 4, 0, 2, 6, 1, 5], #[2, 5, 3, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2913 in the degree row witness data. -/
noncomputable def m2913 : CheckedMaskMove where
  level := 5
  source := 555031
  destination := 3065
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2914 in the degree row witness data. -/
noncomputable def m2914 : CheckedMaskMove where
  level := 5
  source := 555031
  destination := 3065
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2915 in the degree row witness data. -/
noncomputable def m2915 : CheckedMaskMove where
  level := 5
  source := 555031
  destination := 3065
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2916 in the degree row witness data. -/
noncomputable def m2916 : CheckedMaskMove where
  level := 5
  source := 555523
  destination := 2878
  witness := ⟨#[5, 1, 0, 6, 2, 4, 3], #[2, 1, 4, 6, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2917 in the degree row witness data. -/
noncomputable def m2917 : CheckedMaskMove where
  level := 5
  source := 555527
  destination := 42109
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2918 in the degree row witness data. -/
noncomputable def m2918 : CheckedMaskMove where
  level := 5
  source := 620547
  destination := 41953
  witness := ⟨#[0, 6, 1, 2, 3, 5, 4], #[0, 2, 3, 4, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2919 in the degree row witness data. -/
noncomputable def m2919 : CheckedMaskMove where
  level := 5
  source := 620567
  destination := 41965
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2920 in the degree row witness data. -/
noncomputable def m2920 : CheckedMaskMove where
  level := 5
  source := 620567
  destination := 41965
  witness := ⟨#[0, 6, 1, 3, 5, 4, 2], #[0, 2, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2921 in the degree row witness data. -/
noncomputable def m2921 : CheckedMaskMove where
  level := 5
  source := 620567
  destination := 41965
  witness := ⟨#[0, 6, 1, 4, 2, 3, 5], #[0, 2, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2922 in the degree row witness data. -/
noncomputable def m2922 : CheckedMaskMove where
  level := 5
  source := 621063
  destination := 48754
  witness := ⟨#[0, 6, 2, 5, 3, 1, 4], #[0, 5, 2, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2923 in the degree row witness data. -/
noncomputable def m2923 : CheckedMaskMove where
  level := 5
  source := 686103
  destination := 7157
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2924 in the degree row witness data. -/
noncomputable def m2924 : CheckedMaskMove where
  level := 5
  source := 686595
  destination := 7741
  witness := ⟨#[4, 2, 0, 5, 6, 3, 1], #[2, 6, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2925 in the degree row witness data. -/
noncomputable def m2925 : CheckedMaskMove where
  level := 5
  source := 686599
  destination := 44349
  witness := ⟨#[3, 2, 0, 4, 6, 5, 1], #[2, 6, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2926 in the degree row witness data. -/
noncomputable def m2926 : CheckedMaskMove where
  level := 5
  source := 751639
  destination := 44013
  witness := ⟨#[0, 6, 1, 3, 5, 4, 2], #[0, 2, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2927 in the degree row witness data. -/
noncomputable def m2927 : CheckedMaskMove where
  level := 5
  source := 752135
  destination := 59069
  witness := ⟨#[5, 2, 0, 1, 4, 6, 3], #[2, 3, 1, 6, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2928 in the degree row witness data. -/
noncomputable def m2928 : CheckedMaskMove where
  level := 5
  source := 817175
  destination := 7157
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2929 in the degree row witness data. -/
noncomputable def m2929 : CheckedMaskMove where
  level := 5
  source := 817671
  destination := 44343
  witness := ⟨#[1, 4, 0, 6, 2, 3, 5], #[2, 0, 4, 5, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2930 in the degree row witness data. -/
noncomputable def m2930 : CheckedMaskMove where
  level := 5
  source := 882711
  destination := 44013
  witness := ⟨#[0, 6, 1, 4, 2, 3, 5], #[0, 2, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2931 in the degree row witness data. -/
noncomputable def m2931 : CheckedMaskMove where
  level := 5
  source := 883207
  destination := 48758
  witness := ⟨#[1, 6, 2, 5, 3, 0, 4], #[5, 0, 2, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2932 in the degree row witness data. -/
noncomputable def m2932 : CheckedMaskMove where
  level := 5
  source := 948247
  destination := 44025
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2933 in the degree row witness data. -/
noncomputable def m2933 : CheckedMaskMove where
  level := 5
  source := 948247
  destination := 44025
  witness := ⟨#[0, 6, 1, 5, 3, 4, 2], #[0, 2, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2934 in the degree row witness data. -/
noncomputable def m2934 : CheckedMaskMove where
  level := 5
  source := 948743
  destination := 114034
  witness := ⟨#[0, 6, 2, 5, 4, 1, 3], #[0, 5, 2, 6, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2935 in the degree row witness data. -/
noncomputable def m2935 : CheckedMaskMove where
  level := 5
  source := 1013783
  destination := 111595
  witness := ⟨#[0, 6, 1, 4, 5, 2, 3], #[0, 2, 5, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2936 in the degree row witness data. -/
noncomputable def m2936 : CheckedMaskMove where
  level := 5
  source := 1014279
  destination := 114042
  witness := ⟨#[1, 6, 2, 4, 5, 0, 3], #[5, 0, 2, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2937 in the degree row witness data. -/
noncomputable def m2937 : CheckedMaskMove where
  level := 4
  source := 3907
  destination := 254
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2938 in the degree row witness data. -/
noncomputable def m2938 : CheckedMaskMove where
  level := 4
  source := 3907
  destination := 254
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2939 in the degree row witness data. -/
noncomputable def m2939 : CheckedMaskMove where
  level := 4
  source := 12039
  destination := 1751
  witness := ⟨#[2, 4, 0, 3, 5, 1], #[2, 5, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2940 in the degree row witness data. -/
noncomputable def m2940 : CheckedMaskMove where
  level := 4
  source := 12099
  destination := 766
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2941 in the degree row witness data. -/
noncomputable def m2941 : CheckedMaskMove where
  level := 4
  source := 12099
  destination := 766
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2942 in the degree row witness data. -/
noncomputable def m2942 : CheckedMaskMove where
  level := 4
  source := 16007
  destination := 2013
  witness := ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2943 in the degree row witness data. -/
noncomputable def m2943 : CheckedMaskMove where
  level := 4
  source := 20231
  destination := 1883
  witness := ⟨#[2, 3, 0, 4, 5, 1], #[2, 5, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2944 in the degree row witness data. -/
noncomputable def m2944 : CheckedMaskMove where
  level := 4
  source := 20291
  destination := 958
  witness := ⟨#[4, 1, 0, 5, 3, 2], #[2, 1, 5, 4, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2945 in the degree row witness data. -/
noncomputable def m2945 : CheckedMaskMove where
  level := 4
  source := 28483
  destination := 1917
  witness := ⟨#[4, 2, 0, 3, 5, 1], #[2, 5, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2946 in the degree row witness data. -/
noncomputable def m2946 : CheckedMaskMove where
  level := 5
  source := 31363
  destination := 510
  witness := ⟨#[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2947 in the degree row witness data. -/
noncomputable def m2947 : CheckedMaskMove where
  level := 5
  source := 31363
  destination := 510
  witness := ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2948 in the degree row witness data. -/
noncomputable def m2948 : CheckedMaskMove where
  level := 5
  source := 96775
  destination := 6583
  witness := ⟨#[2, 4, 0, 3, 5, 1, 6], #[2, 5, 0, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2949 in the degree row witness data. -/
noncomputable def m2949 : CheckedMaskMove where
  level := 5
  source := 96899
  destination := 2558
  witness := ⟨#[4, 1, 0, 2, 5, 3, 6], #[2, 1, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2950 in the degree row witness data. -/
noncomputable def m2950 : CheckedMaskMove where
  level := 5
  source := 96899
  destination := 2558
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2951 in the degree row witness data. -/
noncomputable def m2951 : CheckedMaskMove where
  level := 5
  source := 162435
  destination := 2942
  witness := ⟨#[4, 1, 0, 2, 6, 5, 3], #[2, 1, 3, 6, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2952 in the degree row witness data. -/
noncomputable def m2952 : CheckedMaskMove where
  level := 5
  source := 227847
  destination := 7101
  witness := ⟨#[4, 2, 0, 1, 6, 3, 5], #[2, 3, 1, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2953 in the degree row witness data. -/
noncomputable def m2953 : CheckedMaskMove where
  level := 5
  source := 227971
  destination := 6909
  witness := ⟨#[4, 2, 0, 1, 6, 3, 5], #[2, 3, 1, 5, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2954 in the degree row witness data. -/
noncomputable def m2954 : CheckedMaskMove where
  level := 5
  source := 293383
  destination := 6843
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2955 in the degree row witness data. -/
noncomputable def m2955 : CheckedMaskMove where
  level := 5
  source := 293507
  destination := 2942
  witness := ⟨#[4, 1, 0, 5, 3, 2, 6], #[2, 1, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2956 in the degree row witness data. -/
noncomputable def m2956 : CheckedMaskMove where
  level := 5
  source := 359043
  destination := 6909
  witness := ⟨#[4, 2, 0, 3, 5, 1, 6], #[2, 5, 1, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2957 in the degree row witness data. -/
noncomputable def m2957 : CheckedMaskMove where
  level := 5
  source := 423959
  destination := 41959
  witness := ⟨#[0, 6, 1, 2, 4, 3, 5], #[0, 2, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2958 in the degree row witness data. -/
noncomputable def m2958 : CheckedMaskMove where
  level := 5
  source := 424579
  destination := 42238
  witness := ⟨#[6, 1, 0, 3, 5, 2, 4], #[2, 1, 5, 3, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2959 in the degree row witness data. -/
noncomputable def m2959 : CheckedMaskMove where
  level := 5
  source := 489495
  destination := 44007
  witness := ⟨#[0, 6, 1, 2, 4, 3, 5], #[0, 2, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2960 in the degree row witness data. -/
noncomputable def m2960 : CheckedMaskMove where
  level := 5
  source := 490115
  destination := 44283
  witness := ⟨#[4, 3, 0, 2, 6, 1, 5], #[2, 5, 3, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2961 in the degree row witness data. -/
noncomputable def m2961 : CheckedMaskMove where
  level := 5
  source := 555651
  destination := 3902
  witness := ⟨#[4, 1, 0, 5, 2, 6, 3], #[2, 1, 4, 6, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2962 in the degree row witness data. -/
noncomputable def m2962 : CheckedMaskMove where
  level := 5
  source := 555651
  destination := 3902
  witness := ⟨#[4, 1, 0, 6, 2, 5, 3], #[2, 1, 4, 6, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2963 in the degree row witness data. -/
noncomputable def m2963 : CheckedMaskMove where
  level := 5
  source := 621063
  destination := 48754
  witness := ⟨#[1, 6, 2, 5, 3, 0, 4], #[5, 0, 2, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2964 in the degree row witness data. -/
noncomputable def m2964 : CheckedMaskMove where
  level := 5
  source := 621187
  destination := 42430
  witness := ⟨#[6, 1, 0, 3, 2, 4, 5], #[2, 1, 4, 3, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2965 in the degree row witness data. -/
noncomputable def m2965 : CheckedMaskMove where
  level := 5
  source := 621187
  destination := 42430
  witness := ⟨#[6, 1, 0, 4, 2, 3, 5], #[2, 1, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2966 in the degree row witness data. -/
noncomputable def m2966 : CheckedMaskMove where
  level := 5
  source := 686723
  destination := 7870
  witness := ⟨#[5, 1, 0, 3, 4, 6, 2], #[2, 1, 6, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2967 in the degree row witness data. -/
noncomputable def m2967 : CheckedMaskMove where
  level := 5
  source := 752135
  destination := 59069
  witness := ⟨#[6, 2, 0, 1, 4, 5, 3], #[2, 3, 1, 6, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2968 in the degree row witness data. -/
noncomputable def m2968 : CheckedMaskMove where
  level := 5
  source := 752259
  destination := 44478
  witness := ⟨#[6, 1, 0, 3, 5, 4, 2], #[2, 1, 6, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2969 in the degree row witness data. -/
noncomputable def m2969 : CheckedMaskMove where
  level := 5
  source := 817795
  destination := 7870
  witness := ⟨#[5, 1, 0, 6, 2, 3, 4], #[2, 1, 4, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2970 in the degree row witness data. -/
noncomputable def m2970 : CheckedMaskMove where
  level := 5
  source := 883331
  destination := 44478
  witness := ⟨#[6, 1, 0, 4, 2, 3, 5], #[2, 1, 4, 5, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2971 in the degree row witness data. -/
noncomputable def m2971 : CheckedMaskMove where
  level := 5
  source := 948743
  destination := 114034
  witness := ⟨#[1, 6, 2, 4, 5, 0, 3], #[5, 0, 2, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2972 in the degree row witness data. -/
noncomputable def m2972 : CheckedMaskMove where
  level := 5
  source := 948867
  destination := 44862
  witness := ⟨#[6, 1, 0, 4, 2, 5, 3], #[2, 1, 4, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2973 in the degree row witness data. -/
noncomputable def m2973 : CheckedMaskMove where
  level := 5
  source := 948867
  destination := 44862
  witness := ⟨#[6, 1, 0, 5, 3, 4, 2], #[2, 1, 6, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2974 in the degree row witness data. -/
noncomputable def m2974 : CheckedMaskMove where
  level := 5
  source := 1013783
  destination := 111595
  witness := ⟨#[0, 6, 1, 2, 3, 4, 5], #[0, 2, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2975 in the degree row witness data. -/
noncomputable def m2975 : CheckedMaskMove where
  level := 5
  source := 1014403
  destination := 111998
  witness := ⟨#[6, 1, 0, 4, 5, 2, 3], #[2, 1, 5, 6, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2976 in the degree row witness data. -/
noncomputable def m2976 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2977 in the degree row witness data. -/
noncomputable def m2977 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2978 in the degree row witness data. -/
noncomputable def m2978 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2979 in the degree row witness data. -/
noncomputable def m2979 : CheckedMaskMove where
  level := 4
  source := 3207
  destination := 693
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2980 in the degree row witness data. -/
noncomputable def m2980 : CheckedMaskMove where
  level := 4
  source := 3223
  destination := 701
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2981 in the degree row witness data. -/
noncomputable def m2981 : CheckedMaskMove where
  level := 4
  source := 3463
  destination := 954
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2982 in the degree row witness data. -/
noncomputable def m2982 : CheckedMaskMove where
  level := 4
  source := 3463
  destination := 954
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2983 in the degree row witness data. -/
noncomputable def m2983 : CheckedMaskMove where
  level := 4
  source := 7303
  destination := 954
  witness := ⟨#[1, 4, 2, 5, 0, 3], #[4, 0, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2984 in the degree row witness data. -/
noncomputable def m2984 : CheckedMaskMove where
  level := 4
  source := 7303
  destination := 954
  witness := ⟨#[1, 5, 2, 4, 0, 3], #[4, 0, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2985 in the degree row witness data. -/
noncomputable def m2985 : CheckedMaskMove where
  level := 4
  source := 7319
  destination := 958
  witness := ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2986 in the degree row witness data. -/
noncomputable def m2986 : CheckedMaskMove where
  level := 4
  source := 7319
  destination := 958
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2987 in the degree row witness data. -/
noncomputable def m2987 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2988 in the degree row witness data. -/
noncomputable def m2988 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2989 in the degree row witness data. -/
noncomputable def m2989 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[1, 3, 4, 5, 0, 2], #[4, 0, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2990 in the degree row witness data. -/
noncomputable def m2990 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[1, 4, 3, 5, 0, 2], #[4, 0, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2991 in the degree row witness data. -/
noncomputable def m2991 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2992 in the degree row witness data. -/
noncomputable def m2992 : CheckedMaskMove where
  level := 4
  source := 7559
  destination := 2012
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2993 in the degree row witness data. -/
noncomputable def m2993 : CheckedMaskMove where
  level := 4
  source := 11415
  destination := 1885
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2994 in the degree row witness data. -/
noncomputable def m2994 : CheckedMaskMove where
  level := 4
  source := 11655
  destination := 2012
  witness := ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2995 in the degree row witness data. -/
noncomputable def m2995 : CheckedMaskMove where
  level := 4
  source := 11655
  destination := 2012
  witness := ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2996 in the degree row witness data. -/
noncomputable def m2996 : CheckedMaskMove where
  level := 4
  source := 11655
  destination := 2012
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2997 in the degree row witness data. -/
noncomputable def m2997 : CheckedMaskMove where
  level := 4
  source := 11655
  destination := 2012
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2998 in the degree row witness data. -/
noncomputable def m2998 : CheckedMaskMove where
  level := 4
  source := 15495
  destination := 2012
  witness := ⟨#[1, 5, 3, 4, 0, 2], #[4, 0, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 2999 in the degree row witness data. -/
noncomputable def m2999 : CheckedMaskMove where
  level := 4
  source := 15495
  destination := 2012
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3000 in the degree row witness data. -/
noncomputable def m3000 : CheckedMaskMove where
  level := 4
  source := 15495
  destination := 2012
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3001 in the degree row witness data. -/
noncomputable def m3001 : CheckedMaskMove where
  level := 4
  source := 15511
  destination := 2014
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3002 in the degree row witness data. -/
noncomputable def m3002 : CheckedMaskMove where
  level := 4
  source := 15511
  destination := 2014
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3003 in the degree row witness data. -/
noncomputable def m3003 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3004 in the degree row witness data. -/
noncomputable def m3004 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[0, 3, 5, 4, 2, 1], #[0, 5, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3005 in the degree row witness data. -/
noncomputable def m3005 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3006 in the degree row witness data. -/
noncomputable def m3006 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3007 in the degree row witness data. -/
noncomputable def m3007 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3008 in the degree row witness data. -/
noncomputable def m3008 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3009 in the degree row witness data. -/
noncomputable def m3009 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3010 in the degree row witness data. -/
noncomputable def m3010 : CheckedMaskMove where
  level := 4
  source := 15751
  destination := 4060
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3011 in the degree row witness data. -/
noncomputable def m3011 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3012 in the degree row witness data. -/
noncomputable def m3012 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3013 in the degree row witness data. -/
noncomputable def m3013 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3014 in the degree row witness data. -/
noncomputable def m3014 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3015 in the degree row witness data. -/
noncomputable def m3015 : CheckedMaskMove where
  level := 4
  source := 16399
  destination := 61
  witness := ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3016 in the degree row witness data. -/
noncomputable def m3016 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3017 in the degree row witness data. -/
noncomputable def m3017 : CheckedMaskMove where
  level := 4
  source := 20495
  destination := 123
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3018 in the degree row witness data. -/
noncomputable def m3018 : CheckedMaskMove where
  level := 4
  source := 20495
  destination := 123
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3019 in the degree row witness data. -/
noncomputable def m3019 : CheckedMaskMove where
  level := 4
  source := 20511
  destination := 127
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3020 in the degree row witness data. -/
noncomputable def m3020 : CheckedMaskMove where
  level := 4
  source := 20511
  destination := 127
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3021 in the degree row witness data. -/
noncomputable def m3021 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3022 in the degree row witness data. -/
noncomputable def m3022 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 3, 2, 1], #[0, 5, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3023 in the degree row witness data. -/
noncomputable def m3023 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3024 in the degree row witness data. -/
noncomputable def m3024 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3025 in the degree row witness data. -/
noncomputable def m3025 : CheckedMaskMove where
  level := 4
  source := 28687
  destination := 635
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3026 in the degree row witness data. -/
noncomputable def m3026 : CheckedMaskMove where
  level := 4
  source := 28687
  destination := 635
  witness := ⟨#[0, 4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3027 in the degree row witness data. -/
noncomputable def m3027 : CheckedMaskMove where
  level := 4
  source := 28687
  destination := 635
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3028 in the degree row witness data. -/
noncomputable def m3028 : CheckedMaskMove where
  level := 4
  source := 28687
  destination := 635
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3029 in the degree row witness data. -/
noncomputable def m3029 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3030 in the degree row witness data. -/
noncomputable def m3030 : CheckedMaskMove where
  level := 4
  source := 28703
  destination := 639
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3031 in the degree row witness data. -/
noncomputable def m3031 : CheckedMaskMove where
  level := 4
  source := 3267
  destination := 246
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3032 in the degree row witness data. -/
noncomputable def m3032 : CheckedMaskMove where
  level := 4
  source := 3283
  destination := 762
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3033 in the degree row witness data. -/
noncomputable def m3033 : CheckedMaskMove where
  level := 4
  source := 3287
  destination := 1883
  witness := ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3034 in the degree row witness data. -/
noncomputable def m3034 : CheckedMaskMove where
  level := 4
  source := 3287
  destination := 1883
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3035 in the degree row witness data. -/
noncomputable def m3035 : CheckedMaskMove where
  level := 4
  source := 3523
  destination := 254
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3036 in the degree row witness data. -/
noncomputable def m3036 : CheckedMaskMove where
  level := 4
  source := 3523
  destination := 254
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3037 in the degree row witness data. -/
noncomputable def m3037 : CheckedMaskMove where
  level := 4
  source := 3527
  destination := 958
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3038 in the degree row witness data. -/
noncomputable def m3038 : CheckedMaskMove where
  level := 4
  source := 7367
  destination := 1788
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3039 in the degree row witness data. -/
noncomputable def m3039 : CheckedMaskMove where
  level := 4
  source := 7379
  destination := 5941
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3040 in the degree row witness data. -/
noncomputable def m3040 : CheckedMaskMove where
  level := 4
  source := 7379
  destination := 5941
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3041 in the degree row witness data. -/
noncomputable def m3041 : CheckedMaskMove where
  level := 4
  source := 7379
  destination := 5941
  witness := ⟨#[2, 1, 3, 5, 0, 4], #[4, 1, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3042 in the degree row witness data. -/
noncomputable def m3042 : CheckedMaskMove where
  level := 4
  source := 7379
  destination := 5941
  witness := ⟨#[3, 0, 2, 5, 1, 4], #[1, 4, 2, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3043 in the degree row witness data. -/
noncomputable def m3043 : CheckedMaskMove where
  level := 4
  source := 7383
  destination := 5949
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3044 in the degree row witness data. -/
noncomputable def m3044 : CheckedMaskMove where
  level := 4
  source := 7383
  destination := 5949
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3045 in the degree row witness data. -/
noncomputable def m3045 : CheckedMaskMove where
  level := 4
  source := 7619
  destination := 958
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3046 in the degree row witness data. -/
noncomputable def m3046 : CheckedMaskMove where
  level := 4
  source := 7623
  destination := 2014
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3047 in the degree row witness data. -/
noncomputable def m3047 : CheckedMaskMove where
  level := 4
  source := 7623
  destination := 2014
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3048 in the degree row witness data. -/
noncomputable def m3048 : CheckedMaskMove where
  level := 4
  source := 11475
  destination := 1916
  witness := ⟨#[3, 0, 1, 4, 5, 2], #[1, 2, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3049 in the degree row witness data. -/
noncomputable def m3049 : CheckedMaskMove where
  level := 4
  source := 11475
  destination := 1916
  witness := ⟨#[3, 0, 2, 5, 4, 1], #[1, 5, 2, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3050 in the degree row witness data. -/
noncomputable def m3050 : CheckedMaskMove where
  level := 4
  source := 11479
  destination := 6010
  witness := ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3051 in the degree row witness data. -/
noncomputable def m3051 : CheckedMaskMove where
  level := 4
  source := 11479
  destination := 6010
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3052 in the degree row witness data. -/
noncomputable def m3052 : CheckedMaskMove where
  level := 4
  source := 11715
  destination := 958
  witness := ⟨#[4, 0, 1, 3, 5, 2], #[1, 2, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3053 in the degree row witness data. -/
noncomputable def m3053 : CheckedMaskMove where
  level := 4
  source := 11715
  destination := 958
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3054 in the degree row witness data. -/
noncomputable def m3054 : CheckedMaskMove where
  level := 4
  source := 11719
  destination := 2014
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3055 in the degree row witness data. -/
noncomputable def m3055 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3056 in the degree row witness data. -/
noncomputable def m3056 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3057 in the degree row witness data. -/
noncomputable def m3057 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3058 in the degree row witness data. -/
noncomputable def m3058 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3059 in the degree row witness data. -/
noncomputable def m3059 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3060 in the degree row witness data. -/
noncomputable def m3060 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3061 in the degree row witness data. -/
noncomputable def m3061 : CheckedMaskMove where
  level := 4
  source := 15571
  destination := 7100
  witness := ⟨#[5, 0, 2, 4, 3, 1], #[1, 5, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3062 in the degree row witness data. -/
noncomputable def m3062 : CheckedMaskMove where
  level := 4
  source := 15575
  destination := 7101
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3063 in the degree row witness data. -/
noncomputable def m3063 : CheckedMaskMove where
  level := 4
  source := 15575
  destination := 7101
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3064 in the degree row witness data. -/
noncomputable def m3064 : CheckedMaskMove where
  level := 4
  source := 15811
  destination := 2014
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3065 in the degree row witness data. -/
noncomputable def m3065 : CheckedMaskMove where
  level := 4
  source := 15815
  destination := 4061
  witness := ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3066 in the degree row witness data. -/
noncomputable def m3066 : CheckedMaskMove where
  level := 4
  source := 15815
  destination := 4061
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3067 in the degree row witness data. -/
noncomputable def m3067 : CheckedMaskMove where
  level := 4
  source := 15815
  destination := 4061
  witness := ⟨#[4, 0, 2, 1, 3, 5], #[1, 3, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3068 in the degree row witness data. -/
noncomputable def m3068 : CheckedMaskMove where
  level := 4
  source := 16459
  destination := 659
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3069 in the degree row witness data. -/
noncomputable def m3069 : CheckedMaskMove where
  level := 4
  source := 16459
  destination := 659
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3070 in the degree row witness data. -/
noncomputable def m3070 : CheckedMaskMove where
  level := 4
  source := 16463
  destination := 663
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3071 in the degree row witness data. -/
noncomputable def m3071 : CheckedMaskMove where
  level := 4
  source := 16463
  destination := 663
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3072 in the degree row witness data. -/
noncomputable def m3072 : CheckedMaskMove where
  level := 4
  source := 16479
  destination := 671
  witness := ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3073 in the degree row witness data. -/
noncomputable def m3073 : CheckedMaskMove where
  level := 4
  source := 16479
  destination := 671
  witness := ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3074 in the degree row witness data. -/
noncomputable def m3074 : CheckedMaskMove where
  level := 4
  source := 16479
  destination := 671
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3075 in the degree row witness data. -/
noncomputable def m3075 : CheckedMaskMove where
  level := 4
  source := 20555
  destination := 693
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3076 in the degree row witness data. -/
noncomputable def m3076 : CheckedMaskMove where
  level := 4
  source := 20555
  destination := 693
  witness := ⟨#[1, 2, 4, 3, 0, 5], #[4, 0, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3077 in the degree row witness data. -/
noncomputable def m3077 : CheckedMaskMove where
  level := 4
  source := 20559
  destination := 695
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3078 in the degree row witness data. -/
noncomputable def m3078 : CheckedMaskMove where
  level := 4
  source := 20571
  destination := 701
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3079 in the degree row witness data. -/
noncomputable def m3079 : CheckedMaskMove where
  level := 4
  source := 20575
  destination := 703
  witness := ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3080 in the degree row witness data. -/
noncomputable def m3080 : CheckedMaskMove where
  level := 4
  source := 20575
  destination := 703
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3081 in the degree row witness data. -/
noncomputable def m3081 : CheckedMaskMove where
  level := 4
  source := 24651
  destination := 700
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3082 in the degree row witness data. -/
noncomputable def m3082 : CheckedMaskMove where
  level := 4
  source := 24651
  destination := 700
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3083 in the degree row witness data. -/
noncomputable def m3083 : CheckedMaskMove where
  level := 4
  source := 24655
  destination := 701
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3084 in the degree row witness data. -/
noncomputable def m3084 : CheckedMaskMove where
  level := 4
  source := 24671
  destination := 703
  witness := ⟨#[0, 3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3085 in the degree row witness data. -/
noncomputable def m3085 : CheckedMaskMove where
  level := 4
  source := 24671
  destination := 703
  witness := ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3086 in the degree row witness data. -/
noncomputable def m3086 : CheckedMaskMove where
  level := 4
  source := 28747
  destination := 762
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3087 in the degree row witness data. -/
noncomputable def m3087 : CheckedMaskMove where
  level := 4
  source := 28751
  destination := 763
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3088 in the degree row witness data. -/
noncomputable def m3088 : CheckedMaskMove where
  level := 4
  source := 28763
  destination := 766
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3089 in the degree row witness data. -/
noncomputable def m3089 : CheckedMaskMove where
  level := 4
  source := 28767
  destination := 767
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3090 in the degree row witness data. -/
noncomputable def m3090 : CheckedMaskMove where
  level := 4
  source := 3715
  destination := 126
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3091 in the degree row witness data. -/
noncomputable def m3091 : CheckedMaskMove where
  level := 4
  source := 3731
  destination := 701
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3092 in the degree row witness data. -/
noncomputable def m3092 : CheckedMaskMove where
  level := 4
  source := 3735
  destination := 957
  witness := ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3093 in the degree row witness data. -/
noncomputable def m3093 : CheckedMaskMove where
  level := 4
  source := 3735
  destination := 957
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3094 in the degree row witness data. -/
noncomputable def m3094 : CheckedMaskMove where
  level := 4
  source := 3735
  destination := 957
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3095 in the degree row witness data. -/
noncomputable def m3095 : CheckedMaskMove where
  level := 4
  source := 3735
  destination := 957
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3096 in the degree row witness data. -/
noncomputable def m3096 : CheckedMaskMove where
  level := 4
  source := 3971
  destination := 254
  witness := ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3097 in the degree row witness data. -/
noncomputable def m3097 : CheckedMaskMove where
  level := 4
  source := 3971
  destination := 254
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3098 in the degree row witness data. -/
noncomputable def m3098 : CheckedMaskMove where
  level := 4
  source := 3975
  destination := 958
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3099 in the degree row witness data. -/
noncomputable def m3099 : CheckedMaskMove where
  level := 4
  source := 7827
  destination := 1883
  witness := ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3100 in the degree row witness data. -/
noncomputable def m3100 : CheckedMaskMove where
  level := 4
  source := 7827
  destination := 1883
  witness := ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3101 in the degree row witness data. -/
noncomputable def m3101 : CheckedMaskMove where
  level := 4
  source := 7831
  destination := 1917
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3102 in the degree row witness data. -/
noncomputable def m3102 : CheckedMaskMove where
  level := 4
  source := 8067
  destination := 958
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3103 in the degree row witness data. -/
noncomputable def m3103 : CheckedMaskMove where
  level := 4
  source := 8071
  destination := 2014
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3104 in the degree row witness data. -/
noncomputable def m3104 : CheckedMaskMove where
  level := 4
  source := 8071
  destination := 2014
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3105 in the degree row witness data. -/
noncomputable def m3105 : CheckedMaskMove where
  level := 4
  source := 11907
  destination := 926
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3106 in the degree row witness data. -/
noncomputable def m3106 : CheckedMaskMove where
  level := 4
  source := 11923
  destination := 1885
  witness := ⟨#[3, 2, 0, 5, 4, 1], #[2, 5, 1, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3107 in the degree row witness data. -/
noncomputable def m3107 : CheckedMaskMove where
  level := 4
  source := 11927
  destination := 5950
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3108 in the degree row witness data. -/
noncomputable def m3108 : CheckedMaskMove where
  level := 4
  source := 11927
  destination := 5950
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3109 in the degree row witness data. -/
noncomputable def m3109 : CheckedMaskMove where
  level := 4
  source := 11927
  destination := 5950
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3110 in the degree row witness data. -/
noncomputable def m3110 : CheckedMaskMove where
  level := 4
  source := 11927
  destination := 5950
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3111 in the degree row witness data. -/
noncomputable def m3111 : CheckedMaskMove where
  level := 4
  source := 12163
  destination := 958
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3112 in the degree row witness data. -/
noncomputable def m3112 : CheckedMaskMove where
  level := 4
  source := 12163
  destination := 958
  witness := ⟨#[5, 1, 0, 3, 4, 2], #[2, 1, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3113 in the degree row witness data. -/
noncomputable def m3113 : CheckedMaskMove where
  level := 4
  source := 12167
  destination := 2014
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3114 in the degree row witness data. -/
noncomputable def m3114 : CheckedMaskMove where
  level := 4
  source := 16019
  destination := 6010
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3115 in the degree row witness data. -/
noncomputable def m3115 : CheckedMaskMove where
  level := 4
  source := 16019
  destination := 6010
  witness := ⟨#[1, 5, 2, 4, 0, 3], #[4, 0, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3116 in the degree row witness data. -/
noncomputable def m3116 : CheckedMaskMove where
  level := 4
  source := 16023
  destination := 6014
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3117 in the degree row witness data. -/
noncomputable def m3117 : CheckedMaskMove where
  level := 4
  source := 16023
  destination := 6014
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3118 in the degree row witness data. -/
noncomputable def m3118 : CheckedMaskMove where
  level := 4
  source := 16259
  destination := 2014
  witness := ⟨#[5, 1, 0, 2, 3, 4], #[2, 1, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3119 in the degree row witness data. -/
noncomputable def m3119 : CheckedMaskMove where
  level := 4
  source := 16263
  destination := 4061
  witness := ⟨#[3, 2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3120 in the degree row witness data. -/
noncomputable def m3120 : CheckedMaskMove where
  level := 4
  source := 16263
  destination := 4061
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3121 in the degree row witness data. -/
noncomputable def m3121 : CheckedMaskMove where
  level := 4
  source := 16263
  destination := 4061
  witness := ⟨#[4, 2, 0, 1, 3, 5], #[2, 3, 1, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3122 in the degree row witness data. -/
noncomputable def m3122 : CheckedMaskMove where
  level := 4
  source := 16907
  destination := 659
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3123 in the degree row witness data. -/
noncomputable def m3123 : CheckedMaskMove where
  level := 4
  source := 16907
  destination := 659
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3124 in the degree row witness data. -/
noncomputable def m3124 : CheckedMaskMove where
  level := 4
  source := 16911
  destination := 663
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3125 in the degree row witness data. -/
noncomputable def m3125 : CheckedMaskMove where
  level := 4
  source := 16911
  destination := 663
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3126 in the degree row witness data. -/
noncomputable def m3126 : CheckedMaskMove where
  level := 4
  source := 16927
  destination := 671
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3127 in the degree row witness data. -/
noncomputable def m3127 : CheckedMaskMove where
  level := 4
  source := 16927
  destination := 671
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3128 in the degree row witness data. -/
noncomputable def m3128 : CheckedMaskMove where
  level := 4
  source := 16927
  destination := 671
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3129 in the degree row witness data. -/
noncomputable def m3129 : CheckedMaskMove where
  level := 4
  source := 21003
  destination := 693
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3130 in the degree row witness data. -/
noncomputable def m3130 : CheckedMaskMove where
  level := 4
  source := 21003
  destination := 693
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3131 in the degree row witness data. -/
noncomputable def m3131 : CheckedMaskMove where
  level := 4
  source := 21007
  destination := 695
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3132 in the degree row witness data. -/
noncomputable def m3132 : CheckedMaskMove where
  level := 4
  source := 21019
  destination := 701
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3133 in the degree row witness data. -/
noncomputable def m3133 : CheckedMaskMove where
  level := 4
  source := 21023
  destination := 703
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3134 in the degree row witness data. -/
noncomputable def m3134 : CheckedMaskMove where
  level := 4
  source := 21023
  destination := 703
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3135 in the degree row witness data. -/
noncomputable def m3135 : CheckedMaskMove where
  level := 4
  source := 25099
  destination := 700
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3136 in the degree row witness data. -/
noncomputable def m3136 : CheckedMaskMove where
  level := 4
  source := 25099
  destination := 700
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3137 in the degree row witness data. -/
noncomputable def m3137 : CheckedMaskMove where
  level := 4
  source := 25103
  destination := 701
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3138 in the degree row witness data. -/
noncomputable def m3138 : CheckedMaskMove where
  level := 4
  source := 25119
  destination := 703
  witness := ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3139 in the degree row witness data. -/
noncomputable def m3139 : CheckedMaskMove where
  level := 4
  source := 25119
  destination := 703
  witness := ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3140 in the degree row witness data. -/
noncomputable def m3140 : CheckedMaskMove where
  level := 4
  source := 29195
  destination := 762
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3141 in the degree row witness data. -/
noncomputable def m3141 : CheckedMaskMove where
  level := 4
  source := 29199
  destination := 763
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3142 in the degree row witness data. -/
noncomputable def m3142 : CheckedMaskMove where
  level := 4
  source := 29211
  destination := 766
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3143 in the degree row witness data. -/
noncomputable def m3143 : CheckedMaskMove where
  level := 4
  source := 29215
  destination := 767
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3144 in the degree row witness data. -/
noncomputable def m3144 : CheckedMaskMove where
  level := 4
  source := 3779
  destination := 254
  witness := ⟨#[3, 1, 0, 4, 2, 5], #[2, 1, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3145 in the degree row witness data. -/
noncomputable def m3145 : CheckedMaskMove where
  level := 4
  source := 3795
  destination := 958
  witness := ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3146 in the degree row witness data. -/
noncomputable def m3146 : CheckedMaskMove where
  level := 4
  source := 3795
  destination := 958
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3147 in the degree row witness data. -/
noncomputable def m3147 : CheckedMaskMove where
  level := 4
  source := 3799
  destination := 1917
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3148 in the degree row witness data. -/
noncomputable def m3148 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3149 in the degree row witness data. -/
noncomputable def m3149 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3150 in the degree row witness data. -/
noncomputable def m3150 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3151 in the degree row witness data. -/
noncomputable def m3151 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3152 in the degree row witness data. -/
noncomputable def m3152 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3153 in the degree row witness data. -/
noncomputable def m3153 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3154 in the degree row witness data. -/
noncomputable def m3154 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3155 in the degree row witness data. -/
noncomputable def m3155 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3156 in the degree row witness data. -/
noncomputable def m3156 : CheckedMaskMove where
  level := 4
  source := 4035
  destination := 510
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3157 in the degree row witness data. -/
noncomputable def m3157 : CheckedMaskMove where
  level := 4
  source := 4039
  destination := 1022
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3158 in the degree row witness data. -/
noncomputable def m3158 : CheckedMaskMove where
  level := 4
  source := 4039
  destination := 1022
  witness := ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3159 in the degree row witness data. -/
noncomputable def m3159 : CheckedMaskMove where
  level := 4
  source := 7891
  destination := 5949
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3160 in the degree row witness data. -/
noncomputable def m3160 : CheckedMaskMove where
  level := 4
  source := 7891
  destination := 5949
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3161 in the degree row witness data. -/
noncomputable def m3161 : CheckedMaskMove where
  level := 4
  source := 7895
  destination := 6011
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3162 in the degree row witness data. -/
noncomputable def m3162 : CheckedMaskMove where
  level := 4
  source := 7895
  destination := 6011
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3163 in the degree row witness data. -/
noncomputable def m3163 : CheckedMaskMove where
  level := 4
  source := 8131
  destination := 1022
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3164 in the degree row witness data. -/
noncomputable def m3164 : CheckedMaskMove where
  level := 4
  source := 8131
  destination := 1022
  witness := ⟨#[4, 0, 1, 3, 2, 5], #[1, 2, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3165 in the degree row witness data. -/
noncomputable def m3165 : CheckedMaskMove where
  level := 4
  source := 8131
  destination := 1022
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3166 in the degree row witness data. -/
noncomputable def m3166 : CheckedMaskMove where
  level := 4
  source := 8131
  destination := 1022
  witness := ⟨#[4, 1, 0, 3, 2, 5], #[2, 1, 4, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3167 in the degree row witness data. -/
noncomputable def m3167 : CheckedMaskMove where
  level := 4
  source := 8135
  destination := 2046
  witness := ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3168 in the degree row witness data. -/
noncomputable def m3168 : CheckedMaskMove where
  level := 4
  source := 8135
  destination := 2046
  witness := ⟨#[3, 1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3169 in the degree row witness data. -/
noncomputable def m3169 : CheckedMaskMove where
  level := 4
  source := 8135
  destination := 2046
  witness := ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3170 in the degree row witness data. -/
noncomputable def m3170 : CheckedMaskMove where
  level := 4
  source := 8135
  destination := 2046
  witness := ⟨#[4, 1, 0, 2, 3, 5], #[2, 1, 3, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3171 in the degree row witness data. -/
noncomputable def m3171 : CheckedMaskMove where
  level := 4
  source := 11987
  destination := 2014
  witness := ⟨#[3, 1, 0, 4, 5, 2], #[2, 1, 5, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3172 in the degree row witness data. -/
noncomputable def m3172 : CheckedMaskMove where
  level := 4
  source := 11987
  destination := 2014
  witness := ⟨#[4, 1, 0, 3, 5, 2], #[2, 1, 5, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3173 in the degree row witness data. -/
noncomputable def m3173 : CheckedMaskMove where
  level := 4
  source := 11991
  destination := 6014
  witness := ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3174 in the degree row witness data. -/
noncomputable def m3174 : CheckedMaskMove where
  level := 4
  source := 12227
  destination := 1022
  witness := ⟨#[4, 0, 1, 2, 5, 3], #[1, 2, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3175 in the degree row witness data. -/
noncomputable def m3175 : CheckedMaskMove where
  level := 4
  source := 12227
  destination := 1022
  witness := ⟨#[4, 1, 0, 2, 5, 3], #[2, 1, 3, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3176 in the degree row witness data. -/
noncomputable def m3176 : CheckedMaskMove where
  level := 4
  source := 12227
  destination := 1022
  witness := ⟨#[5, 0, 1, 2, 4, 3], #[1, 2, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3177 in the degree row witness data. -/
noncomputable def m3177 : CheckedMaskMove where
  level := 4
  source := 12227
  destination := 1022
  witness := ⟨#[5, 1, 0, 2, 4, 3], #[2, 1, 3, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3178 in the degree row witness data. -/
noncomputable def m3178 : CheckedMaskMove where
  level := 4
  source := 12231
  destination := 2046
  witness := ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3179 in the degree row witness data. -/
noncomputable def m3179 : CheckedMaskMove where
  level := 4
  source := 12231
  destination := 2046
  witness := ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3180 in the degree row witness data. -/
noncomputable def m3180 : CheckedMaskMove where
  level := 4
  source := 16083
  destination := 7101
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3181 in the degree row witness data. -/
noncomputable def m3181 : CheckedMaskMove where
  level := 4
  source := 16083
  destination := 7101
  witness := ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3182 in the degree row witness data. -/
noncomputable def m3182 : CheckedMaskMove where
  level := 4
  source := 16087
  destination := 7103
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3183 in the degree row witness data. -/
noncomputable def m3183 : CheckedMaskMove where
  level := 4
  source := 16087
  destination := 7103
  witness := ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3184 in the degree row witness data. -/
noncomputable def m3184 : CheckedMaskMove where
  level := 4
  source := 16323
  destination := 2046
  witness := ⟨#[5, 0, 1, 2, 3, 4], #[1, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3185 in the degree row witness data. -/
noncomputable def m3185 : CheckedMaskMove where
  level := 4
  source := 16323
  destination := 2046
  witness := ⟨#[5, 1, 0, 2, 3, 4], #[2, 1, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3186 in the degree row witness data. -/
noncomputable def m3186 : CheckedMaskMove where
  level := 4
  source := 16327
  destination := 4063
  witness := ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3187 in the degree row witness data. -/
noncomputable def m3187 : CheckedMaskMove where
  level := 4
  source := 16327
  destination := 4063
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3188 in the degree row witness data. -/
noncomputable def m3188 : CheckedMaskMove where
  level := 4
  source := 16327
  destination := 4063
  witness := ⟨#[4, 1, 2, 0, 3, 5], #[3, 1, 2, 4, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3189 in the degree row witness data. -/
noncomputable def m3189 : CheckedMaskMove where
  level := 4
  source := 16971
  destination := 922
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3190 in the degree row witness data. -/
noncomputable def m3190 : CheckedMaskMove where
  level := 4
  source := 16971
  destination := 922
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3191 in the degree row witness data. -/
noncomputable def m3191 : CheckedMaskMove where
  level := 4
  source := 16975
  destination := 923
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3192 in the degree row witness data. -/
noncomputable def m3192 : CheckedMaskMove where
  level := 4
  source := 16975
  destination := 923
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3193 in the degree row witness data. -/
noncomputable def m3193 : CheckedMaskMove where
  level := 4
  source := 16987
  destination := 926
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3194 in the degree row witness data. -/
noncomputable def m3194 : CheckedMaskMove where
  level := 4
  source := 16987
  destination := 926
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3195 in the degree row witness data. -/
noncomputable def m3195 : CheckedMaskMove where
  level := 4
  source := 16991
  destination := 927
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3196 in the degree row witness data. -/
noncomputable def m3196 : CheckedMaskMove where
  level := 4
  source := 16991
  destination := 927
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3197 in the degree row witness data. -/
noncomputable def m3197 : CheckedMaskMove where
  level := 4
  source := 21067
  destination := 954
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3198 in the degree row witness data. -/
noncomputable def m3198 : CheckedMaskMove where
  level := 4
  source := 21067
  destination := 954
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked relabeling at position 3199 in the degree row witness data. -/
noncomputable def m3199 : CheckedMaskMove where
  level := 4
  source := 21067
  destination := 954
  witness := ⟨#[1, 4, 5, 0, 2, 3], #[3, 0, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.RowMoves000325
end
