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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756

/-! Certify the serialized canonical keys of the patterns used in the replay. -/


@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 48754. -/
noncomputable def group7Mask48754 : List PatternKey := [⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48754, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48754, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48754, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48754_valid : ∀ k ∈ group7Mask48754, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48754 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32524. -/
noncomputable def v32524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 0 ⟨7, 48754, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32525. -/
noncomputable def v32525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 1 ⟨7, 48754, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32526. -/
noncomputable def v32526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 2 ⟨7, 48754, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32527. -/
noncomputable def v32527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 3 ⟨7, 48754, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32528. -/
noncomputable def v32528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 4 ⟨7, 48754, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32529. -/
noncomputable def v32529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 5 ⟨7, 48754, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32530. -/
noncomputable def v32530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 6 ⟨7, 48754, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32531. -/
noncomputable def v32531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 7 ⟨7, 48754, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32532. -/
noncomputable def v32532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 8 ⟨7, 48754, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32533. -/
noncomputable def v32533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 9 ⟨7, 48754, 4, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32534. -/
noncomputable def v32534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 10 ⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32535. -/
noncomputable def v32535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 11 ⟨7, 48754, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32536. -/
noncomputable def v32536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 12 ⟨7, 48754, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32537. -/
noncomputable def v32537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 13 ⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32538. -/
noncomputable def v32538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 14 ⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32539. -/
noncomputable def v32539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 15 ⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32540. -/
noncomputable def v32540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 16 ⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32541. -/
noncomputable def v32541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 17 ⟨7, 48754, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32542. -/
noncomputable def v32542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 18 ⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32543. -/
noncomputable def v32543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 19 ⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32544. -/
noncomputable def v32544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 20 ⟨7, 48754, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32545. -/
noncomputable def v32545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 21 ⟨7, 48754, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32546. -/
noncomputable def v32546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 22 ⟨7, 48754, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32547. -/
noncomputable def v32547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 23 ⟨7, 48754, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32548. -/
noncomputable def v32548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 24 ⟨7, 48754, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32549. -/
noncomputable def v32549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 25 ⟨7, 48754, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32550. -/
noncomputable def v32550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 26 ⟨7, 48754, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32551. -/
noncomputable def v32551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48754 group7_48754_valid 27 ⟨7, 48754, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48755. -/
noncomputable def group7Mask48755 : List PatternKey := [⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48755, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48755, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755,
    0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48755, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48755, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 4, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48755, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48755, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48755_valid : ∀ k ∈ group7Mask48755, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48755 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32552. -/
noncomputable def v32552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 0 ⟨7, 48755, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32553. -/
noncomputable def v32553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 1 ⟨7, 48755, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32554. -/
noncomputable def v32554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 2 ⟨7, 48755, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32555. -/
noncomputable def v32555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 3 ⟨7, 48755, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32556. -/
noncomputable def v32556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 4 ⟨7, 48755, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32557. -/
noncomputable def v32557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 5 ⟨7, 48755, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32558. -/
noncomputable def v32558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 6 ⟨7, 48755, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32559. -/
noncomputable def v32559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 7 ⟨7, 48755, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32560. -/
noncomputable def v32560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 8 ⟨7, 48755, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32561. -/
noncomputable def v32561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 9 ⟨7, 48755, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32562. -/
noncomputable def v32562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 10 ⟨7, 48755, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32563. -/
noncomputable def v32563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 11 ⟨7, 48755, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32564. -/
noncomputable def v32564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 12 ⟨7, 48755, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32565. -/
noncomputable def v32565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 13 ⟨7, 48755, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32566. -/
noncomputable def v32566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 14 ⟨7, 48755, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32567. -/
noncomputable def v32567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 15 ⟨7, 48755, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32568. -/
noncomputable def v32568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 16 ⟨7, 48755, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32569. -/
noncomputable def v32569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 17 ⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32570. -/
noncomputable def v32570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 18 ⟨7, 48755, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32571. -/
noncomputable def v32571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 19 ⟨7, 48755, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32572. -/
noncomputable def v32572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 20 ⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32573. -/
noncomputable def v32573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 21 ⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32574. -/
noncomputable def v32574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 22 ⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32575. -/
noncomputable def v32575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 23 ⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32576. -/
noncomputable def v32576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 24 ⟨7, 48755, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32577. -/
noncomputable def v32577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 25 ⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32578. -/
noncomputable def v32578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 26 ⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32579. -/
noncomputable def v32579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 27 ⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32580. -/
noncomputable def v32580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 28 ⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32581. -/
noncomputable def v32581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 29 ⟨7, 48755, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32582. -/
noncomputable def v32582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 30 ⟨7, 48755, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32583. -/
noncomputable def v32583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 31 ⟨7, 48755, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32584. -/
noncomputable def v32584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 32 ⟨7, 48755, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32585. -/
noncomputable def v32585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 33 ⟨7, 48755, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32586. -/
noncomputable def v32586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48755 group7_48755_valid 34 ⟨7, 48755, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32587. -/
noncomputable def v32587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 0 ⟨7, 48756, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32588. -/
noncomputable def v32588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 1 ⟨7, 48756, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32589. -/
noncomputable def v32589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 2 ⟨7, 48756, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32590. -/
noncomputable def v32590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 3 ⟨7, 48756, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32591. -/
noncomputable def v32591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 4 ⟨7, 48756, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32592. -/
noncomputable def v32592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 5 ⟨7, 48756, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32593. -/
noncomputable def v32593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 6 ⟨7, 48756, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32594. -/
noncomputable def v32594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 7 ⟨7, 48756, 2, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32595. -/
noncomputable def v32595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 8 ⟨7, 48756, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32596. -/
noncomputable def v32596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 9 ⟨7, 48756, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32597. -/
noncomputable def v32597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 10 ⟨7, 48756, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32598. -/
noncomputable def v32598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 11 ⟨7, 48756, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32599. -/
noncomputable def v32599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 12 ⟨7, 48756, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32600. -/
noncomputable def v32600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 13 ⟨7, 48756, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32601. -/
noncomputable def v32601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 14 ⟨7, 48756, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32602. -/
noncomputable def v32602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 15 ⟨7, 48756, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32603. -/
noncomputable def v32603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 16 ⟨7, 48756, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32604. -/
noncomputable def v32604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 17 ⟨7, 48756, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32605. -/
noncomputable def v32605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 18 ⟨7, 48756, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32606. -/
noncomputable def v32606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 19 ⟨7, 48756, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32607. -/
noncomputable def v32607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 20 ⟨7, 48756, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32608. -/
noncomputable def v32608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 21 ⟨7, 48756, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32609. -/
noncomputable def v32609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 22 ⟨7, 48756, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32610. -/
noncomputable def v32610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 23 ⟨7, 48756, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32611. -/
noncomputable def v32611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 24 ⟨7, 48756, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32612. -/
noncomputable def v32612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 25 ⟨7, 48756, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32613. -/
noncomputable def v32613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 26 ⟨7, 48756, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32614. -/
noncomputable def v32614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 27 ⟨7, 48756, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32615. -/
noncomputable def v32615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 28 ⟨7, 48756, 6, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32616. -/
noncomputable def v32616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 29 ⟨7, 48756, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32617. -/
noncomputable def v32617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 30 ⟨7, 48756, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32618. -/
noncomputable def v32618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 31 ⟨7, 48756, 6, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32619. -/
noncomputable def v32619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 32 ⟨7, 48756, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32620. -/
noncomputable def v32620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 33 ⟨7, 48756, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32621. -/
noncomputable def v32621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 34 ⟨7, 48756, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32622. -/
noncomputable def v32622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 35 ⟨7, 48756, 9, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32623. -/
noncomputable def v32623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 36 ⟨7, 48756, 9, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32624. -/
noncomputable def v32624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 37 ⟨7, 48756, 9, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32625. -/
noncomputable def v32625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 38 ⟨7, 48756, 9, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32626. -/
noncomputable def v32626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 39 ⟨7, 48756, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32627. -/
noncomputable def v32627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 40 ⟨7, 48756, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32628. -/
noncomputable def v32628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 41 ⟨7, 48756, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32629. -/
noncomputable def v32629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 42 ⟨7, 48756, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32630. -/
noncomputable def v32630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 43 ⟨7, 48756, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32631. -/
noncomputable def v32631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 44 ⟨7, 48756, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32632. -/
noncomputable def v32632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 45 ⟨7, 48756, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32633. -/
noncomputable def v32633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 46 ⟨7, 48756, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32634. -/
noncomputable def v32634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 47 ⟨7, 48756, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32635. -/
noncomputable def v32635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 48 ⟨7, 48756, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32636. -/
noncomputable def v32636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 49 ⟨7, 48756, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32637. -/
noncomputable def v32637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 50 ⟨7, 48756, 12, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32638. -/
noncomputable def v32638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 51 ⟨7, 48756, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32639. -/
noncomputable def v32639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 52 ⟨7, 48756, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32640. -/
noncomputable def v32640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 53 ⟨7, 48756, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32641. -/
noncomputable def v32641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756
    EN.Certificate.ReplayTargetKeys.Mask0048756.keys48756_valid 54 ⟨7, 48756, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48757. -/
noncomputable def group7Mask48757 : List PatternKey := [⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48757, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48757, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48757, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48757, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48757, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757,
    9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 9, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48757, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48757_valid : ∀ k ∈ group7Mask48757, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48757 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32642. -/
noncomputable def v32642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 0 ⟨7, 48757, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32643. -/
noncomputable def v32643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 1 ⟨7, 48757, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32644. -/
noncomputable def v32644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 2 ⟨7, 48757, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32645. -/
noncomputable def v32645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 3 ⟨7, 48757, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32646. -/
noncomputable def v32646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 4 ⟨7, 48757, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32647. -/
noncomputable def v32647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 5 ⟨7, 48757, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32648. -/
noncomputable def v32648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 6 ⟨7, 48757, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32649. -/
noncomputable def v32649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 7 ⟨7, 48757, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32650. -/
noncomputable def v32650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 8 ⟨7, 48757, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32651. -/
noncomputable def v32651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 9 ⟨7, 48757, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32652. -/
noncomputable def v32652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 10 ⟨7, 48757, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32653. -/
noncomputable def v32653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 11 ⟨7, 48757, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32654. -/
noncomputable def v32654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 12 ⟨7, 48757, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32655. -/
noncomputable def v32655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 13 ⟨7, 48757, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32656. -/
noncomputable def v32656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 14 ⟨7, 48757, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32657. -/
noncomputable def v32657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 15 ⟨7, 48757, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32658. -/
noncomputable def v32658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 16 ⟨7, 48757, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32659. -/
noncomputable def v32659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 17 ⟨7, 48757, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32660. -/
noncomputable def v32660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 18 ⟨7, 48757, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32661. -/
noncomputable def v32661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 19 ⟨7, 48757, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32662. -/
noncomputable def v32662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 20 ⟨7, 48757, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32663. -/
noncomputable def v32663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 21 ⟨7, 48757, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32664. -/
noncomputable def v32664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 22 ⟨7, 48757, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32665. -/
noncomputable def v32665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 23 ⟨7, 48757, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32666. -/
noncomputable def v32666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 24 ⟨7, 48757, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32667. -/
noncomputable def v32667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 25 ⟨7, 48757, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32668. -/
noncomputable def v32668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 26 ⟨7, 48757, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32669. -/
noncomputable def v32669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 27 ⟨7, 48757, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32670. -/
noncomputable def v32670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 28 ⟨7, 48757, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32671. -/
noncomputable def v32671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 29 ⟨7, 48757, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32672. -/
noncomputable def v32672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 30 ⟨7, 48757, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32673. -/
noncomputable def v32673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 31 ⟨7, 48757, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32674. -/
noncomputable def v32674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 32 ⟨7, 48757, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32675. -/
noncomputable def v32675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 33 ⟨7, 48757, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32676. -/
noncomputable def v32676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 34 ⟨7, 48757, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32677. -/
noncomputable def v32677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 35 ⟨7, 48757, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32678. -/
noncomputable def v32678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 36 ⟨7, 48757, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32679. -/
noncomputable def v32679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 37 ⟨7, 48757, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32680. -/
noncomputable def v32680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 38 ⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32681. -/
noncomputable def v32681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 39 ⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32682. -/
noncomputable def v32682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 40 ⟨7, 48757, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32683. -/
noncomputable def v32683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 41 ⟨7, 48757, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32684. -/
noncomputable def v32684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 42 ⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32685. -/
noncomputable def v32685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 43 ⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32686. -/
noncomputable def v32686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 44 ⟨7, 48757, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32687. -/
noncomputable def v32687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 45 ⟨7, 48757, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32688. -/
noncomputable def v32688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 46 ⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32689. -/
noncomputable def v32689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 47 ⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32690. -/
noncomputable def v32690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 48 ⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32691. -/
noncomputable def v32691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 49 ⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32692. -/
noncomputable def v32692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 50 ⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32693. -/
noncomputable def v32693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 51 ⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32694. -/
noncomputable def v32694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 52 ⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32695. -/
noncomputable def v32695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 53 ⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32696. -/
noncomputable def v32696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 54 ⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32697. -/
noncomputable def v32697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 55 ⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32698. -/
noncomputable def v32698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 56 ⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32699. -/
noncomputable def v32699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 57 ⟨7, 48757, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32700. -/
noncomputable def v32700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 58 ⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32701. -/
noncomputable def v32701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 59 ⟨7, 48757, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32702. -/
noncomputable def v32702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 60 ⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32703. -/
noncomputable def v32703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 61 ⟨7, 48757, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32704. -/
noncomputable def v32704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 62 ⟨7, 48757, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32705. -/
noncomputable def v32705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 63 ⟨7, 48757, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32706. -/
noncomputable def v32706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 64 ⟨7, 48757, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32707. -/
noncomputable def v32707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48757 group7_48757_valid 65 ⟨7, 48757, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32708. -/
noncomputable def v32708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 0 ⟨7, 48758, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32709. -/
noncomputable def v32709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 1 ⟨7, 48758, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32710. -/
noncomputable def v32710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 2 ⟨7, 48758, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32711. -/
noncomputable def v32711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 3 ⟨7, 48758, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32712. -/
noncomputable def v32712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 4 ⟨7, 48758, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32713. -/
noncomputable def v32713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 5 ⟨7, 48758, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32714. -/
noncomputable def v32714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 6 ⟨7, 48758, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32715. -/
noncomputable def v32715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 7 ⟨7, 48758, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32716. -/
noncomputable def v32716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 8 ⟨7, 48758, 1, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32717. -/
noncomputable def v32717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 9 ⟨7, 48758, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32718. -/
noncomputable def v32718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 10 ⟨7, 48758, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32719. -/
noncomputable def v32719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 11 ⟨7, 48758, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32720. -/
noncomputable def v32720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 12 ⟨7, 48758, 2, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32721. -/
noncomputable def v32721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 13 ⟨7, 48758, 2, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32722. -/
noncomputable def v32722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 14 ⟨7, 48758, 2, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32723. -/
noncomputable def v32723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 15 ⟨7, 48758, 2, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32724. -/
noncomputable def v32724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 16 ⟨7, 48758, 2, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32725. -/
noncomputable def v32725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 17 ⟨7, 48758, 2, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32726. -/
noncomputable def v32726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 18 ⟨7, 48758, 2, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32727. -/
noncomputable def v32727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 19 ⟨7, 48758, 2, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32728. -/
noncomputable def v32728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 20 ⟨7, 48758, 2, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32729. -/
noncomputable def v32729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 21 ⟨7, 48758, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32730. -/
noncomputable def v32730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 22 ⟨7, 48758, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32731. -/
noncomputable def v32731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 23 ⟨7, 48758, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32732. -/
noncomputable def v32732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 24 ⟨7, 48758, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32733. -/
noncomputable def v32733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 25 ⟨7, 48758, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32734. -/
noncomputable def v32734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 26 ⟨7, 48758, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32735. -/
noncomputable def v32735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 27 ⟨7, 48758, 4, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32736. -/
noncomputable def v32736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 28 ⟨7, 48758, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32737. -/
noncomputable def v32737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 29 ⟨7, 48758, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32738. -/
noncomputable def v32738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 30 ⟨7, 48758, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32739. -/
noncomputable def v32739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 31 ⟨7, 48758, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32740. -/
noncomputable def v32740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 32 ⟨7, 48758, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32741. -/
noncomputable def v32741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 33 ⟨7, 48758, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32742. -/
noncomputable def v32742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 34 ⟨7, 48758, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32743. -/
noncomputable def v32743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 35 ⟨7, 48758, 5, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32744. -/
noncomputable def v32744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 36 ⟨7, 48758, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32745. -/
noncomputable def v32745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 37 ⟨7, 48758, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32746. -/
noncomputable def v32746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 38 ⟨7, 48758, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32747. -/
noncomputable def v32747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 39 ⟨7, 48758, 6, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32748. -/
noncomputable def v32748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 40 ⟨7, 48758, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32749. -/
noncomputable def v32749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 41 ⟨7, 48758, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32750. -/
noncomputable def v32750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 42 ⟨7, 48758, 6, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32751. -/
noncomputable def v32751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 43 ⟨7, 48758, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32752. -/
noncomputable def v32752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 44 ⟨7, 48758, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32753. -/
noncomputable def v32753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 45 ⟨7, 48758, 9, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32754. -/
noncomputable def v32754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 46 ⟨7, 48758, 9, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32755. -/
noncomputable def v32755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 47 ⟨7, 48758, 9, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32756. -/
noncomputable def v32756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 48 ⟨7, 48758, 9, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32757. -/
noncomputable def v32757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 49 ⟨7, 48758, 9, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32758. -/
noncomputable def v32758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 50 ⟨7, 48758, 9, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32759. -/
noncomputable def v32759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 51 ⟨7, 48758, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32760. -/
noncomputable def v32760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 52 ⟨7, 48758, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32761. -/
noncomputable def v32761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 53 ⟨7, 48758, 10, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32762. -/
noncomputable def v32762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 54 ⟨7, 48758, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32763. -/
noncomputable def v32763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 55 ⟨7, 48758, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32764. -/
noncomputable def v32764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 56 ⟨7, 48758, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32765. -/
noncomputable def v32765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 57 ⟨7, 48758, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32766. -/
noncomputable def v32766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 58 ⟨7, 48758, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32767. -/
noncomputable def v32767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 59 ⟨7, 48758, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32768. -/
noncomputable def v32768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 60 ⟨7, 48758, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32769. -/
noncomputable def v32769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 61 ⟨7, 48758, 12, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32770. -/
noncomputable def v32770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 62 ⟨7, 48758, 12, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32771. -/
noncomputable def v32771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 63 ⟨7, 48758, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32772. -/
noncomputable def v32772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 64 ⟨7, 48758, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32773. -/
noncomputable def v32773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758
    EN.Certificate.ReplayTargetKeys.Mask0048758.keys48758_valid 65 ⟨7, 48758, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48759. -/
noncomputable def group7Mask48759 : List PatternKey := [⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48759, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48759, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48759, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48759, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48759, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48759, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48759, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48759, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 10, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 11, 12, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 12, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_48759_valid : ∀ k ∈ group7Mask48759, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48759 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32774. -/
noncomputable def v32774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 0 ⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32775. -/
noncomputable def v32775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 1 ⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32776. -/
noncomputable def v32776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 2 ⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32777. -/
noncomputable def v32777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 3 ⟨7, 48759, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32778. -/
noncomputable def v32778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 4 ⟨7, 48759, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32779. -/
noncomputable def v32779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 5 ⟨7, 48759, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32780. -/
noncomputable def v32780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 6 ⟨7, 48759, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32781. -/
noncomputable def v32781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 7 ⟨7, 48759, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32782. -/
noncomputable def v32782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 8 ⟨7, 48759, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32783. -/
noncomputable def v32783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 9 ⟨7, 48759, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32784. -/
noncomputable def v32784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 10 ⟨7, 48759, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32785. -/
noncomputable def v32785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 11 ⟨7, 48759, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32786. -/
noncomputable def v32786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 12 ⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32787. -/
noncomputable def v32787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 13 ⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32788. -/
noncomputable def v32788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 14 ⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32789. -/
noncomputable def v32789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 15 ⟨7, 48759, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32790. -/
noncomputable def v32790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 16 ⟨7, 48759, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32791. -/
noncomputable def v32791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 17 ⟨7, 48759, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32792. -/
noncomputable def v32792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 18 ⟨7, 48759, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32793. -/
noncomputable def v32793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 19 ⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32794. -/
noncomputable def v32794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 20 ⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32795. -/
noncomputable def v32795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 21 ⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32796. -/
noncomputable def v32796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 22 ⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32797. -/
noncomputable def v32797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 23 ⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32798. -/
noncomputable def v32798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 24 ⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32799. -/
noncomputable def v32799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 25 ⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32800. -/
noncomputable def v32800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 26 ⟨7, 48759, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32801. -/
noncomputable def v32801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 27 ⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32802. -/
noncomputable def v32802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 28 ⟨7, 48759, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32803. -/
noncomputable def v32803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 29 ⟨7, 48759, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32804. -/
noncomputable def v32804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 30 ⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32805. -/
noncomputable def v32805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 31 ⟨7, 48759, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32806. -/
noncomputable def v32806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 32 ⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32807. -/
noncomputable def v32807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 33 ⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32808. -/
noncomputable def v32808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 34 ⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32809. -/
noncomputable def v32809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 35 ⟨7, 48759, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32810. -/
noncomputable def v32810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 36 ⟨7, 48759, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32811. -/
noncomputable def v32811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 37 ⟨7, 48759, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32812. -/
noncomputable def v32812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 38 ⟨7, 48759, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32813. -/
noncomputable def v32813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 39 ⟨7, 48759, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32814. -/
noncomputable def v32814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 40 ⟨7, 48759, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32815. -/
noncomputable def v32815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 41 ⟨7, 48759, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32816. -/
noncomputable def v32816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 42 ⟨7, 48759, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32817. -/
noncomputable def v32817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 43 ⟨7, 48759, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32818. -/
noncomputable def v32818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 44 ⟨7, 48759, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32819. -/
noncomputable def v32819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 45 ⟨7, 48759, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32820. -/
noncomputable def v32820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 46 ⟨7, 48759, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32821. -/
noncomputable def v32821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 47 ⟨7, 48759, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32822. -/
noncomputable def v32822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 48 ⟨7, 48759, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32823. -/
noncomputable def v32823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 49 ⟨7, 48759, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32824. -/
noncomputable def v32824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 50 ⟨7, 48759, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32825. -/
noncomputable def v32825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 51 ⟨7, 48759, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32826. -/
noncomputable def v32826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 52 ⟨7, 48759, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32827. -/
noncomputable def v32827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 53 ⟨7, 48759, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32828. -/
noncomputable def v32828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 54 ⟨7, 48759, 6, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32829. -/
noncomputable def v32829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 55 ⟨7, 48759, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32830. -/
noncomputable def v32830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 56 ⟨7, 48759, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32831. -/
noncomputable def v32831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 57 ⟨7, 48759, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32832. -/
noncomputable def v32832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 58 ⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32833. -/
noncomputable def v32833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 59 ⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32834. -/
noncomputable def v32834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 60 ⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32835. -/
noncomputable def v32835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 61 ⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32836. -/
noncomputable def v32836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 62 ⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32837. -/
noncomputable def v32837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 63 ⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32838. -/
noncomputable def v32838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 64 ⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32839. -/
noncomputable def v32839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 65 ⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32840. -/
noncomputable def v32840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 66 ⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32841. -/
noncomputable def v32841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 67 ⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32842. -/
noncomputable def v32842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 68 ⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32843. -/
noncomputable def v32843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 69 ⟨7, 48759, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32844. -/
noncomputable def v32844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 70 ⟨7, 48759, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32845. -/
noncomputable def v32845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 71 ⟨7, 48759, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32846. -/
noncomputable def v32846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 72 ⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32847. -/
noncomputable def v32847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 73 ⟨7, 48759, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32848. -/
noncomputable def v32848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 74 ⟨7, 48759, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32849. -/
noncomputable def v32849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 75 ⟨7, 48759, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32850. -/
noncomputable def v32850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 76 ⟨7, 48759, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32851. -/
noncomputable def v32851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48759 group7_48759_valid 77 ⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48764. -/
noncomputable def group7Mask48764 : List PatternKey := [⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48764, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764,
    2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48764, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 4, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48764, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48764, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48764, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764,
    5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764,
    9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10,
    10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48764, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_48764_valid : ∀ k ∈ group7Mask48764, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48764 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32852. -/
noncomputable def v32852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 0 ⟨7, 48764, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32853. -/
noncomputable def v32853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 1 ⟨7, 48764, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32854. -/
noncomputable def v32854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 2 ⟨7, 48764, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32855. -/
noncomputable def v32855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 3 ⟨7, 48764, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32856. -/
noncomputable def v32856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 4 ⟨7, 48764, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32857. -/
noncomputable def v32857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 5 ⟨7, 48764, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32858. -/
noncomputable def v32858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 6 ⟨7, 48764, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32859. -/
noncomputable def v32859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 7 ⟨7, 48764, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32860. -/
noncomputable def v32860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 8 ⟨7, 48764, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32861. -/
noncomputable def v32861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 9 ⟨7, 48764, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32862. -/
noncomputable def v32862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 10 ⟨7, 48764, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32863. -/
noncomputable def v32863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 11 ⟨7, 48764, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32864. -/
noncomputable def v32864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 12 ⟨7, 48764, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32865. -/
noncomputable def v32865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 13 ⟨7, 48764, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32866. -/
noncomputable def v32866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 14 ⟨7, 48764, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32867. -/
noncomputable def v32867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 15 ⟨7, 48764, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32868. -/
noncomputable def v32868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 16 ⟨7, 48764, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32869. -/
noncomputable def v32869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 17 ⟨7, 48764, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32870. -/
noncomputable def v32870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 18 ⟨7, 48764, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32871. -/
noncomputable def v32871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 19 ⟨7, 48764, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32872. -/
noncomputable def v32872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 20 ⟨7, 48764, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32873. -/
noncomputable def v32873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 21 ⟨7, 48764, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32874. -/
noncomputable def v32874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 22 ⟨7, 48764, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32875. -/
noncomputable def v32875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 23 ⟨7, 48764, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32876. -/
noncomputable def v32876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 24 ⟨7, 48764, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32877. -/
noncomputable def v32877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 25 ⟨7, 48764, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32878. -/
noncomputable def v32878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 26 ⟨7, 48764, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32879. -/
noncomputable def v32879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 27 ⟨7, 48764, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32880. -/
noncomputable def v32880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 28 ⟨7, 48764, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32881. -/
noncomputable def v32881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 29 ⟨7, 48764, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32882. -/
noncomputable def v32882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 30 ⟨7, 48764, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32883. -/
noncomputable def v32883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 31 ⟨7, 48764, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32884. -/
noncomputable def v32884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 32 ⟨7, 48764, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32885. -/
noncomputable def v32885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 33 ⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32886. -/
noncomputable def v32886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 34 ⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32887. -/
noncomputable def v32887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 35 ⟨7, 48764, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32888. -/
noncomputable def v32888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 36 ⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32889. -/
noncomputable def v32889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 37 ⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32890. -/
noncomputable def v32890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 38 ⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32891. -/
noncomputable def v32891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 39 ⟨7, 48764, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32892. -/
noncomputable def v32892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 40 ⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32893. -/
noncomputable def v32893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 41 ⟨7, 48764, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32894. -/
noncomputable def v32894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 42 ⟨7, 48764, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32895. -/
noncomputable def v32895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 43 ⟨7, 48764, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32896. -/
noncomputable def v32896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 44 ⟨7, 48764, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32897. -/
noncomputable def v32897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 45 ⟨7, 48764, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32898. -/
noncomputable def v32898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 46 ⟨7, 48764, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32899. -/
noncomputable def v32899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48764 group7_48764_valid 47 ⟨7, 48764, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48765. -/
noncomputable def group7Mask48765 : List PatternKey := [⟨7, 48765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48765, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48765, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765,
    0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48765, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48765, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48765, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48765, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 5, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 5, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 10, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48765_valid : ∀ k ∈ group7Mask48765, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48765 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32900. -/
noncomputable def v32900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 0 ⟨7, 48765, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32901. -/
noncomputable def v32901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 1 ⟨7, 48765, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32902. -/
noncomputable def v32902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 2 ⟨7, 48765, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32903. -/
noncomputable def v32903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 3 ⟨7, 48765, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32904. -/
noncomputable def v32904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 4 ⟨7, 48765, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32905. -/
noncomputable def v32905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 5 ⟨7, 48765, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32906. -/
noncomputable def v32906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 6 ⟨7, 48765, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32907. -/
noncomputable def v32907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 7 ⟨7, 48765, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32908. -/
noncomputable def v32908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 8 ⟨7, 48765, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32909. -/
noncomputable def v32909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 9 ⟨7, 48765, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32910. -/
noncomputable def v32910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 10 ⟨7, 48765, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32911. -/
noncomputable def v32911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 11 ⟨7, 48765, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32912. -/
noncomputable def v32912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 12 ⟨7, 48765, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32913. -/
noncomputable def v32913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 13 ⟨7, 48765, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32914. -/
noncomputable def v32914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 14 ⟨7, 48765, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32915. -/
noncomputable def v32915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 15 ⟨7, 48765, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32916. -/
noncomputable def v32916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 16 ⟨7, 48765, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32917. -/
noncomputable def v32917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 17 ⟨7, 48765, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32918. -/
noncomputable def v32918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 18 ⟨7, 48765, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32919. -/
noncomputable def v32919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 19 ⟨7, 48765, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32920. -/
noncomputable def v32920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 20 ⟨7, 48765, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32921. -/
noncomputable def v32921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 21 ⟨7, 48765, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32922. -/
noncomputable def v32922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 22 ⟨7, 48765, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32923. -/
noncomputable def v32923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 23 ⟨7, 48765, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32924. -/
noncomputable def v32924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 24 ⟨7, 48765, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32925. -/
noncomputable def v32925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 25 ⟨7, 48765, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32926. -/
noncomputable def v32926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 26 ⟨7, 48765, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32927. -/
noncomputable def v32927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 27 ⟨7, 48765, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32928. -/
noncomputable def v32928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 28 ⟨7, 48765, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32929. -/
noncomputable def v32929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 29 ⟨7, 48765, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32930. -/
noncomputable def v32930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 30 ⟨7, 48765, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32931. -/
noncomputable def v32931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 31 ⟨7, 48765, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32932. -/
noncomputable def v32932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 32 ⟨7, 48765, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32933. -/
noncomputable def v32933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 33 ⟨7, 48765, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32934. -/
noncomputable def v32934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 34 ⟨7, 48765, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32935. -/
noncomputable def v32935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 35 ⟨7, 48765, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32936. -/
noncomputable def v32936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 36 ⟨7, 48765, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32937. -/
noncomputable def v32937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 37 ⟨7, 48765, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32938. -/
noncomputable def v32938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 38 ⟨7, 48765, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32939. -/
noncomputable def v32939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 39 ⟨7, 48765, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32940. -/
noncomputable def v32940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 40 ⟨7, 48765, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32941. -/
noncomputable def v32941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 41 ⟨7, 48765, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32942. -/
noncomputable def v32942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 42 ⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32943. -/
noncomputable def v32943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 43 ⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32944. -/
noncomputable def v32944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 44 ⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32945. -/
noncomputable def v32945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 45 ⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32946. -/
noncomputable def v32946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 46 ⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32947. -/
noncomputable def v32947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 47 ⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32948. -/
noncomputable def v32948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 48 ⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32949. -/
noncomputable def v32949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 49 ⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32950. -/
noncomputable def v32950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 50 ⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32951. -/
noncomputable def v32951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 51 ⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32952. -/
noncomputable def v32952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 52 ⟨7, 48765, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32953. -/
noncomputable def v32953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 53 ⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32954. -/
noncomputable def v32954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 54 ⟨7, 48765, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32955. -/
noncomputable def v32955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 55 ⟨7, 48765, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32956. -/
noncomputable def v32956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 56 ⟨7, 48765, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32957. -/
noncomputable def v32957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48765 group7_48765_valid 57 ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48766. -/
noncomputable def group7Mask48766 : List PatternKey := [⟨7, 48766, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48766, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766,
    1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48766, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48766, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766,
    2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48766, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 48766, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48766, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766,
    5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 5, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 5, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766,
    9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 11, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 11, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48766_valid : ∀ k ∈ group7Mask48766, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48766 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 32958. -/
noncomputable def v32958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 0 ⟨7, 48766, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32959. -/
noncomputable def v32959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 1 ⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32960. -/
noncomputable def v32960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 2 ⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32961. -/
noncomputable def v32961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 3 ⟨7, 48766, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32962. -/
noncomputable def v32962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 4 ⟨7, 48766, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32963. -/
noncomputable def v32963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 5 ⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32964. -/
noncomputable def v32964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 6 ⟨7, 48766, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32965. -/
noncomputable def v32965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 7 ⟨7, 48766, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32966. -/
noncomputable def v32966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 8 ⟨7, 48766, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32967. -/
noncomputable def v32967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 9 ⟨7, 48766, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32968. -/
noncomputable def v32968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 10 ⟨7, 48766, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32969. -/
noncomputable def v32969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 11 ⟨7, 48766, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32970. -/
noncomputable def v32970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 12 ⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32971. -/
noncomputable def v32971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 13 ⟨7, 48766, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32972. -/
noncomputable def v32972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 14 ⟨7, 48766, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32973. -/
noncomputable def v32973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 15 ⟨7, 48766, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32974. -/
noncomputable def v32974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 16 ⟨7, 48766, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32975. -/
noncomputable def v32975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 17 ⟨7, 48766, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32976. -/
noncomputable def v32976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 18 ⟨7, 48766, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32977. -/
noncomputable def v32977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 19 ⟨7, 48766, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32978. -/
noncomputable def v32978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 20 ⟨7, 48766, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32979. -/
noncomputable def v32979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 21 ⟨7, 48766, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32980. -/
noncomputable def v32980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 22 ⟨7, 48766, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32981. -/
noncomputable def v32981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 23 ⟨7, 48766, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32982. -/
noncomputable def v32982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 24 ⟨7, 48766, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32983. -/
noncomputable def v32983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 25 ⟨7, 48766, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32984. -/
noncomputable def v32984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 26 ⟨7, 48766, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32985. -/
noncomputable def v32985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 27 ⟨7, 48766, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32986. -/
noncomputable def v32986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 28 ⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32987. -/
noncomputable def v32987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 29 ⟨7, 48766, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32988. -/
noncomputable def v32988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 30 ⟨7, 48766, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32989. -/
noncomputable def v32989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 31 ⟨7, 48766, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32990. -/
noncomputable def v32990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 32 ⟨7, 48766, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32991. -/
noncomputable def v32991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 33 ⟨7, 48766, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32992. -/
noncomputable def v32992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 34 ⟨7, 48766, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32993. -/
noncomputable def v32993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 35 ⟨7, 48766, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32994. -/
noncomputable def v32994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 36 ⟨7, 48766, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32995. -/
noncomputable def v32995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 37 ⟨7, 48766, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32996. -/
noncomputable def v32996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 38 ⟨7, 48766, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32997. -/
noncomputable def v32997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 39 ⟨7, 48766, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32998. -/
noncomputable def v32998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 40 ⟨7, 48766, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 32999. -/
noncomputable def v32999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 41 ⟨7, 48766, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33000. -/
noncomputable def v33000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 42 ⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33001. -/
noncomputable def v33001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 43 ⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33002. -/
noncomputable def v33002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 44 ⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33003. -/
noncomputable def v33003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 45 ⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33004. -/
noncomputable def v33004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 46 ⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33005. -/
noncomputable def v33005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 47 ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33006. -/
noncomputable def v33006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 48 ⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33007. -/
noncomputable def v33007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 49 ⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33008. -/
noncomputable def v33008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 50 ⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33009. -/
noncomputable def v33009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 51 ⟨7, 48766, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33010. -/
noncomputable def v33010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 52 ⟨7, 48766, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33011. -/
noncomputable def v33011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 53 ⟨7, 48766, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33012. -/
noncomputable def v33012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 54 ⟨7, 48766, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33013. -/
noncomputable def v33013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 55 ⟨7, 48766, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33014. -/
noncomputable def v33014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 56 ⟨7, 48766, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33015. -/
noncomputable def v33015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48766 group7_48766_valid 57 ⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48767. -/
noncomputable def group7Mask48767 : List PatternKey := [⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48767, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767,
    2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48767, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48767, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48767_valid : ∀ k ∈ group7Mask48767, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48767 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33016. -/
noncomputable def v33016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 0 ⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33017. -/
noncomputable def v33017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 1 ⟨7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33018. -/
noncomputable def v33018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 2 ⟨7, 48767, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33019. -/
noncomputable def v33019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 3 ⟨7, 48767, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33020. -/
noncomputable def v33020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 4 ⟨7, 48767, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33021. -/
noncomputable def v33021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 5 ⟨7, 48767, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33022. -/
noncomputable def v33022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 6 ⟨7, 48767, 0, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33023. -/
noncomputable def v33023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 7 ⟨7, 48767, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33024. -/
noncomputable def v33024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 8 ⟨7, 48767, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33025. -/
noncomputable def v33025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 9 ⟨7, 48767, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33026. -/
noncomputable def v33026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 10 ⟨7, 48767, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33027. -/
noncomputable def v33027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 11 ⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33028. -/
noncomputable def v33028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 12 ⟨7, 48767, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33029. -/
noncomputable def v33029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 13 ⟨7, 48767, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33030. -/
noncomputable def v33030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 14 ⟨7, 48767, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33031. -/
noncomputable def v33031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 15 ⟨7, 48767, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33032. -/
noncomputable def v33032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 16 ⟨7, 48767, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33033. -/
noncomputable def v33033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 17 ⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33034. -/
noncomputable def v33034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 18 ⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33035. -/
noncomputable def v33035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 19 ⟨7, 48767, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33036. -/
noncomputable def v33036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 20 ⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33037. -/
noncomputable def v33037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 21 ⟨7, 48767, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33038. -/
noncomputable def v33038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 22 ⟨7, 48767, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33039. -/
noncomputable def v33039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 23 ⟨7, 48767, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33040. -/
noncomputable def v33040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 24 ⟨7, 48767, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33041. -/
noncomputable def v33041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 25 ⟨7, 48767, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33042. -/
noncomputable def v33042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 26 ⟨7, 48767, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33043. -/
noncomputable def v33043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 27 ⟨7, 48767, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33044. -/
noncomputable def v33044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 28 ⟨7, 48767, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33045. -/
noncomputable def v33045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 29 ⟨7, 48767, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33046. -/
noncomputable def v33046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 30 ⟨7, 48767, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33047. -/
noncomputable def v33047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 31 ⟨7, 48767, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33048. -/
noncomputable def v33048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 32 ⟨7, 48767, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33049. -/
noncomputable def v33049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 33 ⟨7, 48767, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33050. -/
noncomputable def v33050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 34 ⟨7, 48767, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33051. -/
noncomputable def v33051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 35 ⟨7, 48767, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33052. -/
noncomputable def v33052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 36 ⟨7, 48767, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33053. -/
noncomputable def v33053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 37 ⟨7, 48767, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33054. -/
noncomputable def v33054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 38 ⟨7, 48767, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33055. -/
noncomputable def v33055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 39 ⟨7, 48767, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33056. -/
noncomputable def v33056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 40 ⟨7, 48767, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33057. -/
noncomputable def v33057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 41 ⟨7, 48767, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33058. -/
noncomputable def v33058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 42 ⟨7, 48767, 5, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33059. -/
noncomputable def v33059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 43 ⟨7, 48767, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33060. -/
noncomputable def v33060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 44 ⟨7, 48767, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33061. -/
noncomputable def v33061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 45 ⟨7, 48767, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33062. -/
noncomputable def v33062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 46 ⟨7, 48767, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33063. -/
noncomputable def v33063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 47 ⟨7, 48767, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33064. -/
noncomputable def v33064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 48 ⟨7, 48767, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33065. -/
noncomputable def v33065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 49 ⟨7, 48767, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33066. -/
noncomputable def v33066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 50 ⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33067. -/
noncomputable def v33067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 51 ⟨7, 48767, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33068. -/
noncomputable def v33068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 52 ⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33069. -/
noncomputable def v33069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 53 ⟨7, 48767, 9, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33070. -/
noncomputable def v33070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 54 ⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33071. -/
noncomputable def v33071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 55 ⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33072. -/
noncomputable def v33072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 56 ⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33073. -/
noncomputable def v33073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 57 ⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33074. -/
noncomputable def v33074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 58 ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33075. -/
noncomputable def v33075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 59 ⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33076. -/
noncomputable def v33076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 60 ⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33077. -/
noncomputable def v33077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 61 ⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33078. -/
noncomputable def v33078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 62 ⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33079. -/
noncomputable def v33079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 63 ⟨7, 48767, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33080. -/
noncomputable def v33080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 64 ⟨7, 48767, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33081. -/
noncomputable def v33081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 65 ⟨7, 48767, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33082. -/
noncomputable def v33082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 66 ⟨7, 48767, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33083. -/
noncomputable def v33083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 67 ⟨7, 48767, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33084. -/
noncomputable def v33084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48767 group7_48767_valid 68 ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48820. -/
noncomputable def group7Mask48820 : List PatternKey := [⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 12,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48820, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48820, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48820_valid : ∀ k ∈ group7Mask48820, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48820 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33085. -/
noncomputable def v33085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 0 ⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33086. -/
noncomputable def v33086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 1 ⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33087. -/
noncomputable def v33087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 2 ⟨7, 48820, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33088. -/
noncomputable def v33088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 3 ⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33089. -/
noncomputable def v33089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 4 ⟨7, 48820, 2, 9, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33090. -/
noncomputable def v33090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 5 ⟨7, 48820, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33091. -/
noncomputable def v33091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 6 ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33092. -/
noncomputable def v33092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 7 ⟨7, 48820, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33093. -/
noncomputable def v33093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 8 ⟨7, 48820, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33094. -/
noncomputable def v33094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 9 ⟨7, 48820, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33095. -/
noncomputable def v33095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 10 ⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33096. -/
noncomputable def v33096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 11 ⟨7, 48820, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33097. -/
noncomputable def v33097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 12 ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33098. -/
noncomputable def v33098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 13 ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33099. -/
noncomputable def v33099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 14 ⟨7, 48820, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33100. -/
noncomputable def v33100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 15 ⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33101. -/
noncomputable def v33101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 16 ⟨7, 48820, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33102. -/
noncomputable def v33102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 17 ⟨7, 48820, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33103. -/
noncomputable def v33103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 18 ⟨7, 48820, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33104. -/
noncomputable def v33104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 19 ⟨7, 48820, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33105. -/
noncomputable def v33105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 20 ⟨7, 48820, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33106. -/
noncomputable def v33106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 21 ⟨7, 48820, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33107. -/
noncomputable def v33107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 22 ⟨7, 48820, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33108. -/
noncomputable def v33108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 23 ⟨7, 48820, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33109. -/
noncomputable def v33109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 24 ⟨7, 48820, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33110. -/
noncomputable def v33110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 25 ⟨7, 48820, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33111. -/
noncomputable def v33111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 26 ⟨7, 48820, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33112. -/
noncomputable def v33112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 27 ⟨7, 48820, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33113. -/
noncomputable def v33113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 28 ⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33114. -/
noncomputable def v33114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 29 ⟨7, 48820, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33115. -/
noncomputable def v33115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 30 ⟨7, 48820, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33116. -/
noncomputable def v33116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 31 ⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33117. -/
noncomputable def v33117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 32 ⟨7, 48820, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33118. -/
noncomputable def v33118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48820 group7_48820_valid 33 ⟨7, 48820, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 48821. -/
noncomputable def group7Mask48821 : List PatternKey := [⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821,
    0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 48821, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821,
    4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 9, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 48821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_48821_valid : ∀ k ∈ group7Mask48821, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (48821 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 33119. -/
noncomputable def v33119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 0 ⟨7, 48821, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33120. -/
noncomputable def v33120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 1 ⟨7, 48821, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33121. -/
noncomputable def v33121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 2 ⟨7, 48821, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33122. -/
noncomputable def v33122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 3 ⟨7, 48821, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33123. -/
noncomputable def v33123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 4 ⟨7, 48821, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33124. -/
noncomputable def v33124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 5 ⟨7, 48821, 0, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33125. -/
noncomputable def v33125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 6 ⟨7, 48821, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33126. -/
noncomputable def v33126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 7 ⟨7, 48821, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33127. -/
noncomputable def v33127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 8 ⟨7, 48821, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33128. -/
noncomputable def v33128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 9 ⟨7, 48821, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33129. -/
noncomputable def v33129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 10 ⟨7, 48821, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33130. -/
noncomputable def v33130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 11 ⟨7, 48821, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33131. -/
noncomputable def v33131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 12 ⟨7, 48821, 2, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33132. -/
noncomputable def v33132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 13 ⟨7, 48821, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33133. -/
noncomputable def v33133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 14 ⟨7, 48821, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33134. -/
noncomputable def v33134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 15 ⟨7, 48821, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33135. -/
noncomputable def v33135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 16 ⟨7, 48821, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33136. -/
noncomputable def v33136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 17 ⟨7, 48821, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33137. -/
noncomputable def v33137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 18 ⟨7, 48821, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33138. -/
noncomputable def v33138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 19 ⟨7, 48821, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33139. -/
noncomputable def v33139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 20 ⟨7, 48821, 4, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33140. -/
noncomputable def v33140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 21 ⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33141. -/
noncomputable def v33141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 22 ⟨7, 48821, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33142. -/
noncomputable def v33142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 23 ⟨7, 48821, 4, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33143. -/
noncomputable def v33143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 24 ⟨7, 48821, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33144. -/
noncomputable def v33144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 25 ⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33145. -/
noncomputable def v33145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 26 ⟨7, 48821, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33146. -/
noncomputable def v33146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 27 ⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33147. -/
noncomputable def v33147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 28 ⟨7, 48821, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33148. -/
noncomputable def v33148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 29 ⟨7, 48821, 5, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33149. -/
noncomputable def v33149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 30 ⟨7, 48821, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33150. -/
noncomputable def v33150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 31 ⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33151. -/
noncomputable def v33151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 32 ⟨7, 48821, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33152. -/
noncomputable def v33152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 33 ⟨7, 48821, 11, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33153. -/
noncomputable def v33153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 34 ⟨7, 48821, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33154. -/
noncomputable def v33154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 35 ⟨7, 48821, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33155. -/
noncomputable def v33155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 36 ⟨7, 48821, 12, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33156. -/
noncomputable def v33156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 37 ⟨7, 48821, 12, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33157. -/
noncomputable def v33157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 38 ⟨7, 48821, 12, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33158. -/
noncomputable def v33158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 39 ⟨7, 48821, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33159. -/
noncomputable def v33159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 40 ⟨7, 48821, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 33160. -/
noncomputable def v33160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask48821 group7_48821_valid 41 ⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
