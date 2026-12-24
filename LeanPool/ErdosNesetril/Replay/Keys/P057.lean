/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplaySevenTargets

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 49086. -/
noncomputable def group7Mask49086 : List PatternKey := [⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49086, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49086, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 10, 10, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49086, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_49086_valid : ∀ k ∈ group7Mask49086, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49086 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34460. -/
noncomputable def v34460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 0 ⟨7, 49086, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34461. -/
noncomputable def v34461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 1 ⟨7, 49086, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34462. -/
noncomputable def v34462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 2 ⟨7, 49086, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34463. -/
noncomputable def v34463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 3 ⟨7, 49086, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34464. -/
noncomputable def v34464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 4 ⟨7, 49086, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34465. -/
noncomputable def v34465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 5 ⟨7, 49086, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34466. -/
noncomputable def v34466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 6 ⟨7, 49086, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34467. -/
noncomputable def v34467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 7 ⟨7, 49086, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34468. -/
noncomputable def v34468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 8 ⟨7, 49086, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34469. -/
noncomputable def v34469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 9 ⟨7, 49086, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34470. -/
noncomputable def v34470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 10 ⟨7, 49086, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34471. -/
noncomputable def v34471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 11 ⟨7, 49086, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34472. -/
noncomputable def v34472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 12 ⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34473. -/
noncomputable def v34473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 13 ⟨7, 49086, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34474. -/
noncomputable def v34474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 14 ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34475. -/
noncomputable def v34475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 15 ⟨7, 49086, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34476. -/
noncomputable def v34476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 16 ⟨7, 49086, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34477. -/
noncomputable def v34477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 17 ⟨7, 49086, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34478. -/
noncomputable def v34478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 18 ⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34479. -/
noncomputable def v34479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 19 ⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34480. -/
noncomputable def v34480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 20 ⟨7, 49086, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34481. -/
noncomputable def v34481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 21 ⟨7, 49086, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34482. -/
noncomputable def v34482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 22 ⟨7, 49086, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34483. -/
noncomputable def v34483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 23 ⟨7, 49086, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34484. -/
noncomputable def v34484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 24 ⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34485. -/
noncomputable def v34485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 25 ⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34486. -/
noncomputable def v34486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 26 ⟨7, 49086, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34487. -/
noncomputable def v34487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 27 ⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34488. -/
noncomputable def v34488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 28 ⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34489. -/
noncomputable def v34489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 29 ⟨7, 49086, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34490. -/
noncomputable def v34490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 30 ⟨7, 49086, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34491. -/
noncomputable def v34491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 31 ⟨7, 49086, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34492. -/
noncomputable def v34492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 32 ⟨7, 49086, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34493. -/
noncomputable def v34493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 33 ⟨7, 49086, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34494. -/
noncomputable def v34494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 34 ⟨7, 49086, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34495. -/
noncomputable def v34495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 35 ⟨7, 49086, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34496. -/
noncomputable def v34496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 36 ⟨7, 49086, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34497. -/
noncomputable def v34497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 37 ⟨7, 49086, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34498. -/
noncomputable def v34498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 38 ⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34499. -/
noncomputable def v34499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 39 ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34500. -/
noncomputable def v34500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 40 ⟨7, 49086, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34501. -/
noncomputable def v34501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 41 ⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34502. -/
noncomputable def v34502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 42 ⟨7, 49086, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34503. -/
noncomputable def v34503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 43 ⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34504. -/
noncomputable def v34504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 44 ⟨7, 49086, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34505. -/
noncomputable def v34505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 45 ⟨7, 49086, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34506. -/
noncomputable def v34506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 46 ⟨7, 49086, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34507. -/
noncomputable def v34507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 47 ⟨7, 49086, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34508. -/
noncomputable def v34508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 48 ⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34509. -/
noncomputable def v34509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 49 ⟨7, 49086, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34510. -/
noncomputable def v34510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 50 ⟨7, 49086, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34511. -/
noncomputable def v34511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 51 ⟨7, 49086, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34512. -/
noncomputable def v34512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 52 ⟨7, 49086, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34513. -/
noncomputable def v34513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 53 ⟨7, 49086, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34514. -/
noncomputable def v34514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 54 ⟨7, 49086, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34515. -/
noncomputable def v34515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 55 ⟨7, 49086, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34516. -/
noncomputable def v34516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 56 ⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34517. -/
noncomputable def v34517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 57 ⟨7, 49086, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34518. -/
noncomputable def v34518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 58 ⟨7, 49086, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34519. -/
noncomputable def v34519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 59 ⟨7, 49086, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34520. -/
noncomputable def v34520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49086 group7_49086_valid 60 ⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 49087. -/
noncomputable def group7Mask49087 : List PatternKey := [⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49087, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49087, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 4, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49087, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49087, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49087, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49087, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087,
    10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 10,
    13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 11, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 11, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 13, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49087, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩]
theorem group7_49087_valid : ∀ k ∈ group7Mask49087, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49087 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34521. -/
noncomputable def v34521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 0 ⟨7, 49087, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34522. -/
noncomputable def v34522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 1 ⟨7, 49087, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34523. -/
noncomputable def v34523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 2 ⟨7, 49087, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34524. -/
noncomputable def v34524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 3 ⟨7, 49087, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34525. -/
noncomputable def v34525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 4 ⟨7, 49087, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34526. -/
noncomputable def v34526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 5 ⟨7, 49087, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34527. -/
noncomputable def v34527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 6 ⟨7, 49087, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34528. -/
noncomputable def v34528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 7 ⟨7, 49087, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34529. -/
noncomputable def v34529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 8 ⟨7, 49087, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34530. -/
noncomputable def v34530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 9 ⟨7, 49087, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34531. -/
noncomputable def v34531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 10 ⟨7, 49087, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34532. -/
noncomputable def v34532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 11 ⟨7, 49087, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34533. -/
noncomputable def v34533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 12 ⟨7, 49087, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34534. -/
noncomputable def v34534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 13 ⟨7, 49087, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34535. -/
noncomputable def v34535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 14 ⟨7, 49087, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34536. -/
noncomputable def v34536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 15 ⟨7, 49087, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34537. -/
noncomputable def v34537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 16 ⟨7, 49087, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34538. -/
noncomputable def v34538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 17 ⟨7, 49087, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34539. -/
noncomputable def v34539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 18 ⟨7, 49087, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34540. -/
noncomputable def v34540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 19 ⟨7, 49087, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34541. -/
noncomputable def v34541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 20 ⟨7, 49087, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34542. -/
noncomputable def v34542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 21 ⟨7, 49087, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34543. -/
noncomputable def v34543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 22 ⟨7, 49087, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34544. -/
noncomputable def v34544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 23 ⟨7, 49087, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34545. -/
noncomputable def v34545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 24 ⟨7, 49087, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34546. -/
noncomputable def v34546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 25 ⟨7, 49087, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34547. -/
noncomputable def v34547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 26 ⟨7, 49087, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34548. -/
noncomputable def v34548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 27 ⟨7, 49087, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34549. -/
noncomputable def v34549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 28 ⟨7, 49087, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34550. -/
noncomputable def v34550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 29 ⟨7, 49087, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34551. -/
noncomputable def v34551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 30 ⟨7, 49087, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34552. -/
noncomputable def v34552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 31 ⟨7, 49087, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34553. -/
noncomputable def v34553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 32 ⟨7, 49087, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34554. -/
noncomputable def v34554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 33 ⟨7, 49087, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34555. -/
noncomputable def v34555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 34 ⟨7, 49087, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34556. -/
noncomputable def v34556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 35 ⟨7, 49087, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34557. -/
noncomputable def v34557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 36 ⟨7, 49087, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34558. -/
noncomputable def v34558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 37 ⟨7, 49087, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34559. -/
noncomputable def v34559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 38 ⟨7, 49087, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34560. -/
noncomputable def v34560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 39 ⟨7, 49087, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34561. -/
noncomputable def v34561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 40 ⟨7, 49087, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34562. -/
noncomputable def v34562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 41 ⟨7, 49087, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34563. -/
noncomputable def v34563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 42 ⟨7, 49087, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34564. -/
noncomputable def v34564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 43 ⟨7, 49087, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34565. -/
noncomputable def v34565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 44 ⟨7, 49087, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34566. -/
noncomputable def v34566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 45 ⟨7, 49087, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34567. -/
noncomputable def v34567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 46 ⟨7, 49087, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34568. -/
noncomputable def v34568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 47 ⟨7, 49087, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34569. -/
noncomputable def v34569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 48 ⟨7, 49087, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34570. -/
noncomputable def v34570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 49 ⟨7, 49087, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34571. -/
noncomputable def v34571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 50 ⟨7, 49087, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34572. -/
noncomputable def v34572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 51 ⟨7, 49087, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34573. -/
noncomputable def v34573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 52 ⟨7, 49087, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34574. -/
noncomputable def v34574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 53 ⟨7, 49087, 7, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34575. -/
noncomputable def v34575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 54 ⟨7, 49087, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34576. -/
noncomputable def v34576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 55 ⟨7, 49087, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34577. -/
noncomputable def v34577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 56 ⟨7, 49087, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34578. -/
noncomputable def v34578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 57 ⟨7, 49087, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34579. -/
noncomputable def v34579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 58 ⟨7, 49087, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34580. -/
noncomputable def v34580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 59 ⟨7, 49087, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34581. -/
noncomputable def v34581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 60 ⟨7, 49087, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34582. -/
noncomputable def v34582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 61 ⟨7, 49087, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34583. -/
noncomputable def v34583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 62 ⟨7, 49087, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34584. -/
noncomputable def v34584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 63 ⟨7, 49087, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34585. -/
noncomputable def v34585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 64 ⟨7, 49087, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34586. -/
noncomputable def v34586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 65 ⟨7, 49087, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34587. -/
noncomputable def v34587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 66 ⟨7, 49087, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34588. -/
noncomputable def v34588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 67 ⟨7, 49087, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34589. -/
noncomputable def v34589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 68 ⟨7, 49087, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34590. -/
noncomputable def v34590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 69 ⟨7, 49087, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34591. -/
noncomputable def v34591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 70 ⟨7, 49087, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34592. -/
noncomputable def v34592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49087 group7_49087_valid 71 ⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 49150. -/
noncomputable def group7Mask49150 : List PatternKey := [⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49150, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49150, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49150, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 49150, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49150, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49150, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 11,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 11, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 13, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49150, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_49150_valid : ∀ k ∈ group7Mask49150, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49150 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34593. -/
noncomputable def v34593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 0 ⟨7, 49150, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34594. -/
noncomputable def v34594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 1 ⟨7, 49150, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34595. -/
noncomputable def v34595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 2 ⟨7, 49150, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34596. -/
noncomputable def v34596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 3 ⟨7, 49150, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34597. -/
noncomputable def v34597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 4 ⟨7, 49150, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34598. -/
noncomputable def v34598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 5 ⟨7, 49150, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34599. -/
noncomputable def v34599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 6 ⟨7, 49150, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34600. -/
noncomputable def v34600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 7 ⟨7, 49150, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34601. -/
noncomputable def v34601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 8 ⟨7, 49150, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34602. -/
noncomputable def v34602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 9 ⟨7, 49150, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34603. -/
noncomputable def v34603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 10 ⟨7, 49150, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34604. -/
noncomputable def v34604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 11 ⟨7, 49150, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34605. -/
noncomputable def v34605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 12 ⟨7, 49150, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34606. -/
noncomputable def v34606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 13 ⟨7, 49150, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34607. -/
noncomputable def v34607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 14 ⟨7, 49150, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34608. -/
noncomputable def v34608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 15 ⟨7, 49150, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34609. -/
noncomputable def v34609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 16 ⟨7, 49150, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34610. -/
noncomputable def v34610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 17 ⟨7, 49150, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34611. -/
noncomputable def v34611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 18 ⟨7, 49150, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34612. -/
noncomputable def v34612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 19 ⟨7, 49150, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34613. -/
noncomputable def v34613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 20 ⟨7, 49150, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34614. -/
noncomputable def v34614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 21 ⟨7, 49150, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34615. -/
noncomputable def v34615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 22 ⟨7, 49150, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34616. -/
noncomputable def v34616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 23 ⟨7, 49150, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34617. -/
noncomputable def v34617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 24 ⟨7, 49150, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34618. -/
noncomputable def v34618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 25 ⟨7, 49150, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34619. -/
noncomputable def v34619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 26 ⟨7, 49150, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34620. -/
noncomputable def v34620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 27 ⟨7, 49150, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34621. -/
noncomputable def v34621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 28 ⟨7, 49150, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34622. -/
noncomputable def v34622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 29 ⟨7, 49150, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34623. -/
noncomputable def v34623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 30 ⟨7, 49150, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34624. -/
noncomputable def v34624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 31 ⟨7, 49150, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34625. -/
noncomputable def v34625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 32 ⟨7, 49150, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34626. -/
noncomputable def v34626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 33 ⟨7, 49150, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34627. -/
noncomputable def v34627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 34 ⟨7, 49150, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34628. -/
noncomputable def v34628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 35 ⟨7, 49150, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34629. -/
noncomputable def v34629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 36 ⟨7, 49150, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34630. -/
noncomputable def v34630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 37 ⟨7, 49150, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34631. -/
noncomputable def v34631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 38 ⟨7, 49150, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34632. -/
noncomputable def v34632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 39 ⟨7, 49150, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34633. -/
noncomputable def v34633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 40 ⟨7, 49150, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34634. -/
noncomputable def v34634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49150 group7_49150_valid 41 ⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 49151. -/
noncomputable def group7Mask49151 : List PatternKey := [⟨7, 49151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 49151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 49151, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    49151, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_49151_valid : ∀ k ∈ group7Mask49151, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (49151 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34635. -/
noncomputable def v34635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 0 ⟨7, 49151, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34636. -/
noncomputable def v34636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 1 ⟨7, 49151, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34637. -/
noncomputable def v34637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 2 ⟨7, 49151, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34638. -/
noncomputable def v34638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 3 ⟨7, 49151, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34639. -/
noncomputable def v34639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 4 ⟨7, 49151, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34640. -/
noncomputable def v34640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 5 ⟨7, 49151, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34641. -/
noncomputable def v34641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 6 ⟨7, 49151, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34642. -/
noncomputable def v34642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 7 ⟨7, 49151, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34643. -/
noncomputable def v34643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 8 ⟨7, 49151, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34644. -/
noncomputable def v34644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 9 ⟨7, 49151, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34645. -/
noncomputable def v34645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 10 ⟨7, 49151, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34646. -/
noncomputable def v34646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 11 ⟨7, 49151, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34647. -/
noncomputable def v34647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 12 ⟨7, 49151, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34648. -/
noncomputable def v34648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 13 ⟨7, 49151, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34649. -/
noncomputable def v34649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 14 ⟨7, 49151, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34650. -/
noncomputable def v34650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 15 ⟨7, 49151, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34651. -/
noncomputable def v34651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 16 ⟨7, 49151, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34652. -/
noncomputable def v34652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 17 ⟨7, 49151, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34653. -/
noncomputable def v34653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 18 ⟨7, 49151, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34654. -/
noncomputable def v34654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 19 ⟨7, 49151, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34655. -/
noncomputable def v34655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 20 ⟨7, 49151, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34656. -/
noncomputable def v34656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 21 ⟨7, 49151, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34657. -/
noncomputable def v34657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 22 ⟨7, 49151, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34658. -/
noncomputable def v34658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 23 ⟨7, 49151, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34659. -/
noncomputable def v34659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 24 ⟨7, 49151, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34660. -/
noncomputable def v34660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 25 ⟨7, 49151, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34661. -/
noncomputable def v34661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 26 ⟨7, 49151, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34662. -/
noncomputable def v34662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 27 ⟨7, 49151, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34663. -/
noncomputable def v34663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 28 ⟨7, 49151, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34664. -/
noncomputable def v34664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 29 ⟨7, 49151, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34665. -/
noncomputable def v34665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 30 ⟨7, 49151, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34666. -/
noncomputable def v34666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 31 ⟨7, 49151, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34667. -/
noncomputable def v34667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 32 ⟨7, 49151, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34668. -/
noncomputable def v34668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 33 ⟨7, 49151, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34669. -/
noncomputable def v34669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 34 ⟨7, 49151, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34670. -/
noncomputable def v34670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 35 ⟨7, 49151, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34671. -/
noncomputable def v34671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 36 ⟨7, 49151, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34672. -/
noncomputable def v34672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 37 ⟨7, 49151, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34673. -/
noncomputable def v34673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 38 ⟨7, 49151, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34674. -/
noncomputable def v34674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 39 ⟨7, 49151, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34675. -/
noncomputable def v34675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 40 ⟨7, 49151, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34676. -/
noncomputable def v34676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 41 ⟨7, 49151, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34677. -/
noncomputable def v34677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 42 ⟨7, 49151, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34678. -/
noncomputable def v34678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 43 ⟨7, 49151, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34679. -/
noncomputable def v34679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 44 ⟨7, 49151, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34680. -/
noncomputable def v34680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 45 ⟨7, 49151, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34681. -/
noncomputable def v34681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 46 ⟨7, 49151, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34682. -/
noncomputable def v34682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 47 ⟨7, 49151, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34683. -/
noncomputable def v34683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 48 ⟨7, 49151, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34684. -/
noncomputable def v34684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask49151 group7_49151_valid 49 ⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 58935. -/
noncomputable def group7Mask58935 : List PatternKey := [⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58935, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 2, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58935, 9, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 58935, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_58935_valid : ∀ k ∈ group7Mask58935, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (58935 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34685. -/
noncomputable def v34685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 0 ⟨7, 58935, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34686. -/
noncomputable def v34686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 1 ⟨7, 58935, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34687. -/
noncomputable def v34687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 2 ⟨7, 58935, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34688. -/
noncomputable def v34688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 3 ⟨7, 58935, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34689. -/
noncomputable def v34689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 4 ⟨7, 58935, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34690. -/
noncomputable def v34690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 5 ⟨7, 58935, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34691. -/
noncomputable def v34691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 6 ⟨7, 58935, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34692. -/
noncomputable def v34692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 7 ⟨7, 58935, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34693. -/
noncomputable def v34693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 8 ⟨7, 58935, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34694. -/
noncomputable def v34694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 9 ⟨7, 58935, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34695. -/
noncomputable def v34695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 10 ⟨7, 58935, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34696. -/
noncomputable def v34696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 11 ⟨7, 58935, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34697. -/
noncomputable def v34697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 12 ⟨7, 58935, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34698. -/
noncomputable def v34698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 13 ⟨7, 58935, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34699. -/
noncomputable def v34699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58935 group7_58935_valid 14 ⟨7, 58935, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 58943. -/
noncomputable def group7Mask58943 : List PatternKey := [⟨7, 58943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 58943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58943, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58943, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 58943, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58943, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_58943_valid : ∀ k ∈ group7Mask58943, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (58943 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34700. -/
noncomputable def v34700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 0 ⟨7, 58943, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34701. -/
noncomputable def v34701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 1 ⟨7, 58943, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34702. -/
noncomputable def v34702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 2 ⟨7, 58943, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34703. -/
noncomputable def v34703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 3 ⟨7, 58943, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34704. -/
noncomputable def v34704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 4 ⟨7, 58943, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34705. -/
noncomputable def v34705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 5 ⟨7, 58943, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34706. -/
noncomputable def v34706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 6 ⟨7, 58943, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34707. -/
noncomputable def v34707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 7 ⟨7, 58943, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34708. -/
noncomputable def v34708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 8 ⟨7, 58943, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34709. -/
noncomputable def v34709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 9 ⟨7, 58943, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34710. -/
noncomputable def v34710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 10 ⟨7, 58943, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34711. -/
noncomputable def v34711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 11 ⟨7, 58943, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34712. -/
noncomputable def v34712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 12 ⟨7, 58943, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34713. -/
noncomputable def v34713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 13 ⟨7, 58943, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34714. -/
noncomputable def v34714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 14 ⟨7, 58943, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34715. -/
noncomputable def v34715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58943 group7_58943_valid 15 ⟨7, 58943, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 58997. -/
noncomputable def group7Mask58997 : List PatternKey := [⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58997, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58997, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 58997, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58997, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58997, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_58997_valid : ∀ k ∈ group7Mask58997, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (58997 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34716. -/
noncomputable def v34716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 0 ⟨7, 58997, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34717. -/
noncomputable def v34717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 1 ⟨7, 58997, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34718. -/
noncomputable def v34718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 2 ⟨7, 58997, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34719. -/
noncomputable def v34719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 3 ⟨7, 58997, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34720. -/
noncomputable def v34720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 4 ⟨7, 58997, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34721. -/
noncomputable def v34721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 5 ⟨7, 58997, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34722. -/
noncomputable def v34722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 6 ⟨7, 58997, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34723. -/
noncomputable def v34723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 7 ⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34724. -/
noncomputable def v34724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 8 ⟨7, 58997, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34725. -/
noncomputable def v34725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 9 ⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34726. -/
noncomputable def v34726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 10 ⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34727. -/
noncomputable def v34727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 11 ⟨7, 58997, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34728. -/
noncomputable def v34728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 12 ⟨7, 58997, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34729. -/
noncomputable def v34729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 13 ⟨7, 58997, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34730. -/
noncomputable def v34730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 14 ⟨7, 58997, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34731. -/
noncomputable def v34731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 15 ⟨7, 58997, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34732. -/
noncomputable def v34732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 16 ⟨7, 58997, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34733. -/
noncomputable def v34733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 17 ⟨7, 58997, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34734. -/
noncomputable def v34734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 18 ⟨7, 58997, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34735. -/
noncomputable def v34735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 19 ⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34736. -/
noncomputable def v34736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 20 ⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34737. -/
noncomputable def v34737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 21 ⟨7, 58997, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34738. -/
noncomputable def v34738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 22 ⟨7, 58997, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34739. -/
noncomputable def v34739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 23 ⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34740. -/
noncomputable def v34740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 24 ⟨7, 58997, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34741. -/
noncomputable def v34741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 25 ⟨7, 58997, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34742. -/
noncomputable def v34742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 26 ⟨7, 58997, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34743. -/
noncomputable def v34743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 27 ⟨7, 58997, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34744. -/
noncomputable def v34744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 28 ⟨7, 58997, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34745. -/
noncomputable def v34745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 29 ⟨7, 58997, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34746. -/
noncomputable def v34746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 30 ⟨7, 58997, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34747. -/
noncomputable def v34747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 31 ⟨7, 58997, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34748. -/
noncomputable def v34748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 32 ⟨7, 58997, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34749. -/
noncomputable def v34749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58997 group7_58997_valid 33 ⟨7, 58997, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 58999. -/
noncomputable def group7Mask58999 : List PatternKey := [⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58999, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    58999, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999,
    4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 6, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_58999_valid : ∀ k ∈ group7Mask58999, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (58999 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34750. -/
noncomputable def v34750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 0 ⟨7, 58999, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34751. -/
noncomputable def v34751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 1 ⟨7, 58999, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34752. -/
noncomputable def v34752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 2 ⟨7, 58999, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34753. -/
noncomputable def v34753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 3 ⟨7, 58999, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34754. -/
noncomputable def v34754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 4 ⟨7, 58999, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34755. -/
noncomputable def v34755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 5 ⟨7, 58999, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34756. -/
noncomputable def v34756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 6 ⟨7, 58999, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34757. -/
noncomputable def v34757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 7 ⟨7, 58999, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34758. -/
noncomputable def v34758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 8 ⟨7, 58999, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34759. -/
noncomputable def v34759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 9 ⟨7, 58999, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34760. -/
noncomputable def v34760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 10 ⟨7, 58999, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34761. -/
noncomputable def v34761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 11 ⟨7, 58999, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34762. -/
noncomputable def v34762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 12 ⟨7, 58999, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34763. -/
noncomputable def v34763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 13 ⟨7, 58999, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34764. -/
noncomputable def v34764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 14 ⟨7, 58999, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34765. -/
noncomputable def v34765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 15 ⟨7, 58999, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34766. -/
noncomputable def v34766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 16 ⟨7, 58999, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34767. -/
noncomputable def v34767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 17 ⟨7, 58999, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34768. -/
noncomputable def v34768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 18 ⟨7, 58999, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34769. -/
noncomputable def v34769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 19 ⟨7, 58999, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34770. -/
noncomputable def v34770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 20 ⟨7, 58999, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34771. -/
noncomputable def v34771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 21 ⟨7, 58999, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34772. -/
noncomputable def v34772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 22 ⟨7, 58999, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34773. -/
noncomputable def v34773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 23 ⟨7, 58999, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34774. -/
noncomputable def v34774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 24 ⟨7, 58999, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34775. -/
noncomputable def v34775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 25 ⟨7, 58999, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34776. -/
noncomputable def v34776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 26 ⟨7, 58999, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34777. -/
noncomputable def v34777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask58999 group7_58999_valid 27 ⟨7, 58999, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59004. -/
noncomputable def group7Mask59004 : List PatternKey := [⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59004, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59004, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59004, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59004, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004,
    9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59004, 15,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59004_valid : ∀ k ∈ group7Mask59004, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59004 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34778. -/
noncomputable def v34778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 0 ⟨7, 59004, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34779. -/
noncomputable def v34779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 1 ⟨7, 59004, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34780. -/
noncomputable def v34780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 2 ⟨7, 59004, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34781. -/
noncomputable def v34781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 3 ⟨7, 59004, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34782. -/
noncomputable def v34782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 4 ⟨7, 59004, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34783. -/
noncomputable def v34783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 5 ⟨7, 59004, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34784. -/
noncomputable def v34784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 6 ⟨7, 59004, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34785. -/
noncomputable def v34785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 7 ⟨7, 59004, 4, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34786. -/
noncomputable def v34786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 8 ⟨7, 59004, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34787. -/
noncomputable def v34787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 9 ⟨7, 59004, 4, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34788. -/
noncomputable def v34788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 10 ⟨7, 59004, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34789. -/
noncomputable def v34789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 11 ⟨7, 59004, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34790. -/
noncomputable def v34790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 12 ⟨7, 59004, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34791. -/
noncomputable def v34791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 13 ⟨7, 59004, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34792. -/
noncomputable def v34792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 14 ⟨7, 59004, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34793. -/
noncomputable def v34793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 15 ⟨7, 59004, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34794. -/
noncomputable def v34794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 16 ⟨7, 59004, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34795. -/
noncomputable def v34795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 17 ⟨7, 59004, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34796. -/
noncomputable def v34796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 18 ⟨7, 59004, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34797. -/
noncomputable def v34797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 19 ⟨7, 59004, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34798. -/
noncomputable def v34798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59004 group7_59004_valid 20 ⟨7, 59004, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59005. -/
noncomputable def group7Mask59005 : List PatternKey := [⟨7, 59005, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59005, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59005, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59005, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59005, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 14,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59005, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59005, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 59005, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59005, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59005, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59005, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59005_valid : ∀ k ∈ group7Mask59005, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59005 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34799. -/
noncomputable def v34799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 0 ⟨7, 59005, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34800. -/
noncomputable def v34800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 1 ⟨7, 59005, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34801. -/
noncomputable def v34801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 2 ⟨7, 59005, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34802. -/
noncomputable def v34802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 3 ⟨7, 59005, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34803. -/
noncomputable def v34803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 4 ⟨7, 59005, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34804. -/
noncomputable def v34804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 5 ⟨7, 59005, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34805. -/
noncomputable def v34805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 6 ⟨7, 59005, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34806. -/
noncomputable def v34806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 7 ⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34807. -/
noncomputable def v34807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 8 ⟨7, 59005, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34808. -/
noncomputable def v34808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 9 ⟨7, 59005, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34809. -/
noncomputable def v34809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 10 ⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34810. -/
noncomputable def v34810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 11 ⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34811. -/
noncomputable def v34811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 12 ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34812. -/
noncomputable def v34812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 13 ⟨7, 59005, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34813. -/
noncomputable def v34813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 14 ⟨7, 59005, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34814. -/
noncomputable def v34814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 15 ⟨7, 59005, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34815. -/
noncomputable def v34815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 16 ⟨7, 59005, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34816. -/
noncomputable def v34816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 17 ⟨7, 59005, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34817. -/
noncomputable def v34817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 18 ⟨7, 59005, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34818. -/
noncomputable def v34818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 19 ⟨7, 59005, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34819. -/
noncomputable def v34819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 20 ⟨7, 59005, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34820. -/
noncomputable def v34820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 21 ⟨7, 59005, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34821. -/
noncomputable def v34821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 22 ⟨7, 59005, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34822. -/
noncomputable def v34822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 23 ⟨7, 59005, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34823. -/
noncomputable def v34823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 24 ⟨7, 59005, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34824. -/
noncomputable def v34824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 25 ⟨7, 59005, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34825. -/
noncomputable def v34825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 26 ⟨7, 59005, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34826. -/
noncomputable def v34826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 27 ⟨7, 59005, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34827. -/
noncomputable def v34827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 28 ⟨7, 59005, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34828. -/
noncomputable def v34828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 29 ⟨7, 59005, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34829. -/
noncomputable def v34829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 30 ⟨7, 59005, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34830. -/
noncomputable def v34830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 31 ⟨7, 59005, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34831. -/
noncomputable def v34831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 32 ⟨7, 59005, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34832. -/
noncomputable def v34832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 33 ⟨7, 59005, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34833. -/
noncomputable def v34833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59005 group7_59005_valid 34 ⟨7, 59005, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59007. -/
noncomputable def group7Mask59007 : List PatternKey := [⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59007, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59007, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59007, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59007, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 6, 6,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 6, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59007_valid : ∀ k ∈ group7Mask59007, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59007 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34834. -/
noncomputable def v34834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 0 ⟨7, 59007, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34835. -/
noncomputable def v34835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 1 ⟨7, 59007, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34836. -/
noncomputable def v34836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 2 ⟨7, 59007, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34837. -/
noncomputable def v34837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 3 ⟨7, 59007, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34838. -/
noncomputable def v34838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 4 ⟨7, 59007, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34839. -/
noncomputable def v34839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 5 ⟨7, 59007, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34840. -/
noncomputable def v34840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 6 ⟨7, 59007, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34841. -/
noncomputable def v34841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 7 ⟨7, 59007, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34842. -/
noncomputable def v34842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 8 ⟨7, 59007, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34843. -/
noncomputable def v34843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 9 ⟨7, 59007, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34844. -/
noncomputable def v34844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 10 ⟨7, 59007, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34845. -/
noncomputable def v34845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 11 ⟨7, 59007, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34846. -/
noncomputable def v34846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 12 ⟨7, 59007, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34847. -/
noncomputable def v34847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 13 ⟨7, 59007, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34848. -/
noncomputable def v34848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 14 ⟨7, 59007, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34849. -/
noncomputable def v34849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 15 ⟨7, 59007, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34850. -/
noncomputable def v34850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 16 ⟨7, 59007, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34851. -/
noncomputable def v34851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 17 ⟨7, 59007, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34852. -/
noncomputable def v34852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 18 ⟨7, 59007, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34853. -/
noncomputable def v34853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 19 ⟨7, 59007, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34854. -/
noncomputable def v34854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 20 ⟨7, 59007, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34855. -/
noncomputable def v34855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 21 ⟨7, 59007, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34856. -/
noncomputable def v34856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 22 ⟨7, 59007, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34857. -/
noncomputable def v34857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 23 ⟨7, 59007, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34858. -/
noncomputable def v34858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 24 ⟨7, 59007, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34859. -/
noncomputable def v34859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 25 ⟨7, 59007, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34860. -/
noncomputable def v34860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 26 ⟨7, 59007, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34861. -/
noncomputable def v34861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 27 ⟨7, 59007, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34862. -/
noncomputable def v34862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59007 group7_59007_valid 28 ⟨7, 59007, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59063. -/
noncomputable def group7Mask59063 : List PatternKey := [⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59063, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59063, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59063, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_59063_valid : ∀ k ∈ group7Mask59063, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59063 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34863. -/
noncomputable def v34863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 0 ⟨7, 59063, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34864. -/
noncomputable def v34864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 1 ⟨7, 59063, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34865. -/
noncomputable def v34865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 2 ⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34866. -/
noncomputable def v34866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 3 ⟨7, 59063, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34867. -/
noncomputable def v34867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 4 ⟨7, 59063, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34868. -/
noncomputable def v34868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 5 ⟨7, 59063, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34869. -/
noncomputable def v34869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 6 ⟨7, 59063, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34870. -/
noncomputable def v34870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 7 ⟨7, 59063, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34871. -/
noncomputable def v34871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 8 ⟨7, 59063, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34872. -/
noncomputable def v34872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 9 ⟨7, 59063, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34873. -/
noncomputable def v34873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 10 ⟨7, 59063, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34874. -/
noncomputable def v34874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 11 ⟨7, 59063, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34875. -/
noncomputable def v34875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 12 ⟨7, 59063, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34876. -/
noncomputable def v34876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 13 ⟨7, 59063, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34877. -/
noncomputable def v34877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 14 ⟨7, 59063, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34878. -/
noncomputable def v34878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 15 ⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34879. -/
noncomputable def v34879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 16 ⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34880. -/
noncomputable def v34880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 17 ⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34881. -/
noncomputable def v34881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 18 ⟨7, 59063, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34882. -/
noncomputable def v34882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 19 ⟨7, 59063, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34883. -/
noncomputable def v34883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 20 ⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34884. -/
noncomputable def v34884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 21 ⟨7, 59063, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34885. -/
noncomputable def v34885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 22 ⟨7, 59063, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34886. -/
noncomputable def v34886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 23 ⟨7, 59063, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34887. -/
noncomputable def v34887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 24 ⟨7, 59063, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34888. -/
noncomputable def v34888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 25 ⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34889. -/
noncomputable def v34889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 26 ⟨7, 59063, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34890. -/
noncomputable def v34890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 27 ⟨7, 59063, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34891. -/
noncomputable def v34891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 28 ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34892. -/
noncomputable def v34892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 29 ⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34893. -/
noncomputable def v34893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 30 ⟨7, 59063, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34894. -/
noncomputable def v34894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 31 ⟨7, 59063, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34895. -/
noncomputable def v34895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 32 ⟨7, 59063, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34896. -/
noncomputable def v34896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 33 ⟨7, 59063, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34897. -/
noncomputable def v34897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 34 ⟨7, 59063, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34898. -/
noncomputable def v34898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 35 ⟨7, 59063, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34899. -/
noncomputable def v34899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 36 ⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34900. -/
noncomputable def v34900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 37 ⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34901. -/
noncomputable def v34901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 38 ⟨7, 59063, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34902. -/
noncomputable def v34902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 39 ⟨7, 59063, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34903. -/
noncomputable def v34903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 40 ⟨7, 59063, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34904. -/
noncomputable def v34904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59063 group7_59063_valid 41 ⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59065. -/
noncomputable def group7Mask59065 : List PatternKey := [⟨7, 59065, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59065, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065,
    3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59065, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065,
    13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 13,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59065_valid : ∀ k ∈ group7Mask59065, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59065 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34905. -/
noncomputable def v34905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 0 ⟨7, 59065, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34906. -/
noncomputable def v34906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 1 ⟨7, 59065, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34907. -/
noncomputable def v34907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 2 ⟨7, 59065, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34908. -/
noncomputable def v34908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 3 ⟨7, 59065, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34909. -/
noncomputable def v34909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 4 ⟨7, 59065, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34910. -/
noncomputable def v34910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 5 ⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34911. -/
noncomputable def v34911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 6 ⟨7, 59065, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34912. -/
noncomputable def v34912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 7 ⟨7, 59065, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34913. -/
noncomputable def v34913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 8 ⟨7, 59065, 3, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34914. -/
noncomputable def v34914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 9 ⟨7, 59065, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34915. -/
noncomputable def v34915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 10 ⟨7, 59065, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34916. -/
noncomputable def v34916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 11 ⟨7, 59065, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34917. -/
noncomputable def v34917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 12 ⟨7, 59065, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34918. -/
noncomputable def v34918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 13 ⟨7, 59065, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34919. -/
noncomputable def v34919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 14 ⟨7, 59065, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34920. -/
noncomputable def v34920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 15 ⟨7, 59065, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34921. -/
noncomputable def v34921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 16 ⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34922. -/
noncomputable def v34922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 17 ⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34923. -/
noncomputable def v34923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 18 ⟨7, 59065, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34924. -/
noncomputable def v34924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 19 ⟨7, 59065, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34925. -/
noncomputable def v34925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 20 ⟨7, 59065, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34926. -/
noncomputable def v34926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59065 group7_59065_valid 21 ⟨7, 59065, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59066. -/
noncomputable def group7Mask59066 : List PatternKey := [⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59066, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59066, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59066, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066,
    4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 7, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59066, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59066, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_59066_valid : ∀ k ∈ group7Mask59066, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59066 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34927. -/
noncomputable def v34927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 0 ⟨7, 59066, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34928. -/
noncomputable def v34928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 1 ⟨7, 59066, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34929. -/
noncomputable def v34929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 2 ⟨7, 59066, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34930. -/
noncomputable def v34930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 3 ⟨7, 59066, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34931. -/
noncomputable def v34931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 4 ⟨7, 59066, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34932. -/
noncomputable def v34932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 5 ⟨7, 59066, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34933. -/
noncomputable def v34933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 6 ⟨7, 59066, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34934. -/
noncomputable def v34934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 7 ⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34935. -/
noncomputable def v34935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 8 ⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34936. -/
noncomputable def v34936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 9 ⟨7, 59066, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34937. -/
noncomputable def v34937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 10 ⟨7, 59066, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34938. -/
noncomputable def v34938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 11 ⟨7, 59066, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34939. -/
noncomputable def v34939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 12 ⟨7, 59066, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34940. -/
noncomputable def v34940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 13 ⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34941. -/
noncomputable def v34941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 14 ⟨7, 59066, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34942. -/
noncomputable def v34942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 15 ⟨7, 59066, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34943. -/
noncomputable def v34943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 16 ⟨7, 59066, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34944. -/
noncomputable def v34944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 17 ⟨7, 59066, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34945. -/
noncomputable def v34945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 18 ⟨7, 59066, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34946. -/
noncomputable def v34946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 19 ⟨7, 59066, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34947. -/
noncomputable def v34947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 20 ⟨7, 59066, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34948. -/
noncomputable def v34948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 21 ⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34949. -/
noncomputable def v34949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 22 ⟨7, 59066, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34950. -/
noncomputable def v34950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 23 ⟨7, 59066, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34951. -/
noncomputable def v34951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 24 ⟨7, 59066, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34952. -/
noncomputable def v34952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 25 ⟨7, 59066, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34953. -/
noncomputable def v34953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 26 ⟨7, 59066, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34954. -/
noncomputable def v34954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 27 ⟨7, 59066, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34955. -/
noncomputable def v34955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 28 ⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34956. -/
noncomputable def v34956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 29 ⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34957. -/
noncomputable def v34957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 30 ⟨7, 59066, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34958. -/
noncomputable def v34958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 31 ⟨7, 59066, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34959. -/
noncomputable def v34959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 32 ⟨7, 59066, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34960. -/
noncomputable def v34960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59066 group7_59066_valid 33 ⟨7, 59066, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59067. -/
noncomputable def group7Mask59067 : List PatternKey := [⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59067, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59067, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59067, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_59067_valid : ∀ k ∈ group7Mask59067, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59067 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 34961. -/
noncomputable def v34961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 0 ⟨7, 59067, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34962. -/
noncomputable def v34962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 1 ⟨7, 59067, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34963. -/
noncomputable def v34963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 2 ⟨7, 59067, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34964. -/
noncomputable def v34964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 3 ⟨7, 59067, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34965. -/
noncomputable def v34965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 4 ⟨7, 59067, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34966. -/
noncomputable def v34966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 5 ⟨7, 59067, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34967. -/
noncomputable def v34967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 6 ⟨7, 59067, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34968. -/
noncomputable def v34968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 7 ⟨7, 59067, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34969. -/
noncomputable def v34969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 8 ⟨7, 59067, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34970. -/
noncomputable def v34970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 9 ⟨7, 59067, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34971. -/
noncomputable def v34971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 10 ⟨7, 59067, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34972. -/
noncomputable def v34972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 11 ⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34973. -/
noncomputable def v34973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 12 ⟨7, 59067, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34974. -/
noncomputable def v34974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 13 ⟨7, 59067, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34975. -/
noncomputable def v34975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 14 ⟨7, 59067, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34976. -/
noncomputable def v34976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 15 ⟨7, 59067, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34977. -/
noncomputable def v34977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 16 ⟨7, 59067, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34978. -/
noncomputable def v34978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 17 ⟨7, 59067, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34979. -/
noncomputable def v34979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 18 ⟨7, 59067, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34980. -/
noncomputable def v34980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 19 ⟨7, 59067, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34981. -/
noncomputable def v34981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 20 ⟨7, 59067, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34982. -/
noncomputable def v34982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 21 ⟨7, 59067, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34983. -/
noncomputable def v34983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 22 ⟨7, 59067, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34984. -/
noncomputable def v34984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 23 ⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34985. -/
noncomputable def v34985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 24 ⟨7, 59067, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34986. -/
noncomputable def v34986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 25 ⟨7, 59067, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34987. -/
noncomputable def v34987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 26 ⟨7, 59067, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34988. -/
noncomputable def v34988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 27 ⟨7, 59067, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34989. -/
noncomputable def v34989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 28 ⟨7, 59067, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34990. -/
noncomputable def v34990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 29 ⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34991. -/
noncomputable def v34991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 30 ⟨7, 59067, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34992. -/
noncomputable def v34992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 31 ⟨7, 59067, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34993. -/
noncomputable def v34993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 32 ⟨7, 59067, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34994. -/
noncomputable def v34994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 33 ⟨7, 59067, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34995. -/
noncomputable def v34995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 34 ⟨7, 59067, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34996. -/
noncomputable def v34996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 35 ⟨7, 59067, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34997. -/
noncomputable def v34997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 36 ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34998. -/
noncomputable def v34998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 37 ⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 34999. -/
noncomputable def v34999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 38 ⟨7, 59067, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35000. -/
noncomputable def v35000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 39 ⟨7, 59067, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35001. -/
noncomputable def v35001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 40 ⟨7, 59067, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35002. -/
noncomputable def v35002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59067 group7_59067_valid 41 ⟨7, 59067, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59069. -/
noncomputable def group7Mask59069 : List PatternKey := [⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59069, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59069, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59069, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59069, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59069, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_59069_valid : ∀ k ∈ group7Mask59069, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59069 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35003. -/
noncomputable def v35003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 0 ⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35004. -/
noncomputable def v35004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 1 ⟨7, 59069, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35005. -/
noncomputable def v35005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 2 ⟨7, 59069, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35006. -/
noncomputable def v35006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 3 ⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35007. -/
noncomputable def v35007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 4 ⟨7, 59069, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35008. -/
noncomputable def v35008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 5 ⟨7, 59069, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35009. -/
noncomputable def v35009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 6 ⟨7, 59069, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35010. -/
noncomputable def v35010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 7 ⟨7, 59069, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35011. -/
noncomputable def v35011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 8 ⟨7, 59069, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35012. -/
noncomputable def v35012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 9 ⟨7, 59069, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35013. -/
noncomputable def v35013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 10 ⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35014. -/
noncomputable def v35014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 11 ⟨7, 59069, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35015. -/
noncomputable def v35015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 12 ⟨7, 59069, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35016. -/
noncomputable def v35016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 13 ⟨7, 59069, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35017. -/
noncomputable def v35017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 14 ⟨7, 59069, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35018. -/
noncomputable def v35018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 15 ⟨7, 59069, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35019. -/
noncomputable def v35019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 16 ⟨7, 59069, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35020. -/
noncomputable def v35020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 17 ⟨7, 59069, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35021. -/
noncomputable def v35021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 18 ⟨7, 59069, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35022. -/
noncomputable def v35022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 19 ⟨7, 59069, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35023. -/
noncomputable def v35023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 20 ⟨7, 59069, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35024. -/
noncomputable def v35024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 21 ⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35025. -/
noncomputable def v35025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 22 ⟨7, 59069, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35026. -/
noncomputable def v35026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 23 ⟨7, 59069, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35027. -/
noncomputable def v35027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 24 ⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35028. -/
noncomputable def v35028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 25 ⟨7, 59069, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35029. -/
noncomputable def v35029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 26 ⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35030. -/
noncomputable def v35030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 27 ⟨7, 59069, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35031. -/
noncomputable def v35031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 28 ⟨7, 59069, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35032. -/
noncomputable def v35032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 29 ⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35033. -/
noncomputable def v35033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 30 ⟨7, 59069, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35034. -/
noncomputable def v35034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 31 ⟨7, 59069, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35035. -/
noncomputable def v35035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 32 ⟨7, 59069, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35036. -/
noncomputable def v35036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 33 ⟨7, 59069, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35037. -/
noncomputable def v35037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 34 ⟨7, 59069, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35038. -/
noncomputable def v35038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 35 ⟨7, 59069, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35039. -/
noncomputable def v35039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 36 ⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35040. -/
noncomputable def v35040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 37 ⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35041. -/
noncomputable def v35041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 38 ⟨7, 59069, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35042. -/
noncomputable def v35042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 39 ⟨7, 59069, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35043. -/
noncomputable def v35043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 40 ⟨7, 59069, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35044. -/
noncomputable def v35044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59069 group7_59069_valid 41 ⟨7, 59069, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59070. -/
noncomputable def group7Mask59070 : List PatternKey := [⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59070, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59070, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070,
    3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59070, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59070, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070,
    7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 9,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 13, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩]
theorem group7_59070_valid : ∀ k ∈ group7Mask59070, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59070 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35045. -/
noncomputable def v35045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 0 ⟨7, 59070, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35046. -/
noncomputable def v35046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 1 ⟨7, 59070, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35047. -/
noncomputable def v35047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 2 ⟨7, 59070, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35048. -/
noncomputable def v35048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 3 ⟨7, 59070, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35049. -/
noncomputable def v35049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 4 ⟨7, 59070, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35050. -/
noncomputable def v35050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 5 ⟨7, 59070, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35051. -/
noncomputable def v35051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 6 ⟨7, 59070, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35052. -/
noncomputable def v35052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 7 ⟨7, 59070, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35053. -/
noncomputable def v35053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 8 ⟨7, 59070, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35054. -/
noncomputable def v35054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 9 ⟨7, 59070, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35055. -/
noncomputable def v35055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 10 ⟨7, 59070, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35056. -/
noncomputable def v35056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 11 ⟨7, 59070, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35057. -/
noncomputable def v35057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 12 ⟨7, 59070, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35058. -/
noncomputable def v35058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 13 ⟨7, 59070, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35059. -/
noncomputable def v35059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 14 ⟨7, 59070, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35060. -/
noncomputable def v35060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 15 ⟨7, 59070, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35061. -/
noncomputable def v35061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 16 ⟨7, 59070, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35062. -/
noncomputable def v35062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 17 ⟨7, 59070, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35063. -/
noncomputable def v35063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 18 ⟨7, 59070, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35064. -/
noncomputable def v35064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 19 ⟨7, 59070, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35065. -/
noncomputable def v35065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 20 ⟨7, 59070, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35066. -/
noncomputable def v35066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 21 ⟨7, 59070, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35067. -/
noncomputable def v35067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 22 ⟨7, 59070, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35068. -/
noncomputable def v35068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 23 ⟨7, 59070, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35069. -/
noncomputable def v35069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 24 ⟨7, 59070, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35070. -/
noncomputable def v35070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 25 ⟨7, 59070, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35071. -/
noncomputable def v35071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 26 ⟨7, 59070, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35072. -/
noncomputable def v35072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 27 ⟨7, 59070, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35073. -/
noncomputable def v35073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 28 ⟨7, 59070, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35074. -/
noncomputable def v35074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 29 ⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35075. -/
noncomputable def v35075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 30 ⟨7, 59070, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35076. -/
noncomputable def v35076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 31 ⟨7, 59070, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35077. -/
noncomputable def v35077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 32 ⟨7, 59070, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35078. -/
noncomputable def v35078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 33 ⟨7, 59070, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35079. -/
noncomputable def v35079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 34 ⟨7, 59070, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35080. -/
noncomputable def v35080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 35 ⟨7, 59070, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35081. -/
noncomputable def v35081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 36 ⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35082. -/
noncomputable def v35082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 37 ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35083. -/
noncomputable def v35083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 38 ⟨7, 59070, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35084. -/
noncomputable def v35084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 39 ⟨7, 59070, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35085. -/
noncomputable def v35085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 40 ⟨7, 59070, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35086. -/
noncomputable def v35086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59070 group7_59070_valid 41 ⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 59071. -/
noncomputable def group7Mask59071 : List PatternKey := [⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59071, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59071, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071,
    2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59071, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59071, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    59071, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 13, 14, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 15, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_59071_valid : ∀ k ∈ group7Mask59071, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (59071 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 35087. -/
noncomputable def v35087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 0 ⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35088. -/
noncomputable def v35088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 1 ⟨7, 59071, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35089. -/
noncomputable def v35089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 2 ⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35090. -/
noncomputable def v35090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 3 ⟨7, 59071, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35091. -/
noncomputable def v35091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 4 ⟨7, 59071, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35092. -/
noncomputable def v35092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 5 ⟨7, 59071, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35093. -/
noncomputable def v35093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 6 ⟨7, 59071, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35094. -/
noncomputable def v35094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 7 ⟨7, 59071, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35095. -/
noncomputable def v35095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 8 ⟨7, 59071, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35096. -/
noncomputable def v35096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 9 ⟨7, 59071, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35097. -/
noncomputable def v35097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 10 ⟨7, 59071, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35098. -/
noncomputable def v35098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 11 ⟨7, 59071, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35099. -/
noncomputable def v35099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 12 ⟨7, 59071, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35100. -/
noncomputable def v35100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 13 ⟨7, 59071, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35101. -/
noncomputable def v35101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 14 ⟨7, 59071, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35102. -/
noncomputable def v35102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 15 ⟨7, 59071, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35103. -/
noncomputable def v35103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 16 ⟨7, 59071, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35104. -/
noncomputable def v35104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 17 ⟨7, 59071, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35105. -/
noncomputable def v35105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 18 ⟨7, 59071, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35106. -/
noncomputable def v35106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 19 ⟨7, 59071, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35107. -/
noncomputable def v35107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 20 ⟨7, 59071, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35108. -/
noncomputable def v35108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 21 ⟨7, 59071, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35109. -/
noncomputable def v35109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 22 ⟨7, 59071, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35110. -/
noncomputable def v35110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 23 ⟨7, 59071, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35111. -/
noncomputable def v35111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 24 ⟨7, 59071, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35112. -/
noncomputable def v35112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 25 ⟨7, 59071, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35113. -/
noncomputable def v35113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 26 ⟨7, 59071, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35114. -/
noncomputable def v35114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 27 ⟨7, 59071, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35115. -/
noncomputable def v35115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 28 ⟨7, 59071, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35116. -/
noncomputable def v35116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 29 ⟨7, 59071, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35117. -/
noncomputable def v35117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 30 ⟨7, 59071, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35118. -/
noncomputable def v35118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 31 ⟨7, 59071, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35119. -/
noncomputable def v35119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 32 ⟨7, 59071, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35120. -/
noncomputable def v35120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 33 ⟨7, 59071, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35121. -/
noncomputable def v35121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 34 ⟨7, 59071, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35122. -/
noncomputable def v35122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 35 ⟨7, 59071, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35123. -/
noncomputable def v35123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 36 ⟨7, 59071, 4, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35124. -/
noncomputable def v35124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 37 ⟨7, 59071, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35125. -/
noncomputable def v35125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 38 ⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35126. -/
noncomputable def v35126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 39 ⟨7, 59071, 7, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35127. -/
noncomputable def v35127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 40 ⟨7, 59071, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35128. -/
noncomputable def v35128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 41 ⟨7, 59071, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35129. -/
noncomputable def v35129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 42 ⟨7, 59071, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35130. -/
noncomputable def v35130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 43 ⟨7, 59071, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35131. -/
noncomputable def v35131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 44 ⟨7, 59071, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35132. -/
noncomputable def v35132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 45 ⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35133. -/
noncomputable def v35133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 46 ⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35134. -/
noncomputable def v35134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 47 ⟨7, 59071, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35135. -/
noncomputable def v35135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 48 ⟨7, 59071, 13, 14, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35136. -/
noncomputable def v35136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 49 ⟨7, 59071, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 35137. -/
noncomputable def v35137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask59071 group7_59071_valid 50 ⟨7, 59071, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
