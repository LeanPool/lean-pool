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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 42109. -/
noncomputable def group7Mask42109 : List PatternKey := [⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109,
    4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 4, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42109, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42109_valid : ∀ k ∈ group7Mask42109, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42109 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24562. -/
noncomputable def v24562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 0 ⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24563. -/
noncomputable def v24563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 1 ⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24564. -/
noncomputable def v24564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 2 ⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24565. -/
noncomputable def v24565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 3 ⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24566. -/
noncomputable def v24566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 4 ⟨7, 42109, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24567. -/
noncomputable def v24567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 5 ⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24568. -/
noncomputable def v24568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 6 ⟨7, 42109, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24569. -/
noncomputable def v24569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 7 ⟨7, 42109, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24570. -/
noncomputable def v24570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 8 ⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24571. -/
noncomputable def v24571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 9 ⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24572. -/
noncomputable def v24572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 10 ⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24573. -/
noncomputable def v24573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 11 ⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24574. -/
noncomputable def v24574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 12 ⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24575. -/
noncomputable def v24575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 13 ⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24576. -/
noncomputable def v24576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 14 ⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24577. -/
noncomputable def v24577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 15 ⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24578. -/
noncomputable def v24578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 16 ⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24579. -/
noncomputable def v24579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 17 ⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24580. -/
noncomputable def v24580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 18 ⟨7, 42109, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24581. -/
noncomputable def v24581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 19 ⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24582. -/
noncomputable def v24582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 20 ⟨7, 42109, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24583. -/
noncomputable def v24583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 21 ⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24584. -/
noncomputable def v24584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 22 ⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24585. -/
noncomputable def v24585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 23 ⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24586. -/
noncomputable def v24586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 24 ⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24587. -/
noncomputable def v24587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 25 ⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24588. -/
noncomputable def v24588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 26 ⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24589. -/
noncomputable def v24589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 27 ⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24590. -/
noncomputable def v24590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 28 ⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24591. -/
noncomputable def v24591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 29 ⟨7, 42109, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24592. -/
noncomputable def v24592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 30 ⟨7, 42109, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24593. -/
noncomputable def v24593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 31 ⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24594. -/
noncomputable def v24594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 32 ⟨7, 42109, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24595. -/
noncomputable def v24595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 33 ⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24596. -/
noncomputable def v24596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 34 ⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24597. -/
noncomputable def v24597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 35 ⟨7, 42109, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24598. -/
noncomputable def v24598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42109 group7_42109_valid 36 ⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42111. -/
noncomputable def group7Mask42111 : List PatternKey := [⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 6, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42111, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42111_valid : ∀ k ∈ group7Mask42111, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42111 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24599. -/
noncomputable def v24599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 0 ⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24600. -/
noncomputable def v24600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 1 ⟨7, 42111, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24601. -/
noncomputable def v24601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 2 ⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24602. -/
noncomputable def v24602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 3 ⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24603. -/
noncomputable def v24603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 4 ⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24604. -/
noncomputable def v24604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 5 ⟨7, 42111, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24605. -/
noncomputable def v24605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 6 ⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24606. -/
noncomputable def v24606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 7 ⟨7, 42111, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24607. -/
noncomputable def v24607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 8 ⟨7, 42111, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24608. -/
noncomputable def v24608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 9 ⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24609. -/
noncomputable def v24609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 10 ⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24610. -/
noncomputable def v24610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 11 ⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24611. -/
noncomputable def v24611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 12 ⟨7, 42111, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24612. -/
noncomputable def v24612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 13 ⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24613. -/
noncomputable def v24613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 14 ⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24614. -/
noncomputable def v24614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 15 ⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24615. -/
noncomputable def v24615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 16 ⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24616. -/
noncomputable def v24616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 17 ⟨7, 42111, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24617. -/
noncomputable def v24617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 18 ⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24618. -/
noncomputable def v24618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 19 ⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24619. -/
noncomputable def v24619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 20 ⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24620. -/
noncomputable def v24620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 21 ⟨7, 42111, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24621. -/
noncomputable def v24621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 22 ⟨7, 42111, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24622. -/
noncomputable def v24622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 23 ⟨7, 42111, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24623. -/
noncomputable def v24623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 24 ⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24624. -/
noncomputable def v24624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 25 ⟨7, 42111, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24625. -/
noncomputable def v24625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 26 ⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24626. -/
noncomputable def v24626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42111 group7_42111_valid 27 ⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42218. -/
noncomputable def group7Mask42218 : List PatternKey := [⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42218, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218,
    1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42218, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42218_valid : ∀ k ∈ group7Mask42218, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42218 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24627. -/
noncomputable def v24627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 0 ⟨7, 42218, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24628. -/
noncomputable def v24628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 1 ⟨7, 42218, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24629. -/
noncomputable def v24629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 2 ⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24630. -/
noncomputable def v24630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 3 ⟨7, 42218, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24631. -/
noncomputable def v24631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 4 ⟨7, 42218, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24632. -/
noncomputable def v24632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 5 ⟨7, 42218, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24633. -/
noncomputable def v24633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 6 ⟨7, 42218, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24634. -/
noncomputable def v24634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 7 ⟨7, 42218, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24635. -/
noncomputable def v24635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 8 ⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24636. -/
noncomputable def v24636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 9 ⟨7, 42218, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24637. -/
noncomputable def v24637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 10 ⟨7, 42218, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24638. -/
noncomputable def v24638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 11 ⟨7, 42218, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24639. -/
noncomputable def v24639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 12 ⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24640. -/
noncomputable def v24640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 13 ⟨7, 42218, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24641. -/
noncomputable def v24641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 14 ⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24642. -/
noncomputable def v24642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 15 ⟨7, 42218, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24643. -/
noncomputable def v24643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 16 ⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24644. -/
noncomputable def v24644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 17 ⟨7, 42218, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24645. -/
noncomputable def v24645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 18 ⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24646. -/
noncomputable def v24646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 19 ⟨7, 42218, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24647. -/
noncomputable def v24647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42218 group7_42218_valid 20 ⟨7, 42218, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42219. -/
noncomputable def group7Mask42219 : List PatternKey := [⟨7, 42219, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42219, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219,
    0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42219, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42219, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_42219_valid : ∀ k ∈ group7Mask42219, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42219 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24648. -/
noncomputable def v24648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 0 ⟨7, 42219, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24649. -/
noncomputable def v24649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 1 ⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24650. -/
noncomputable def v24650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 2 ⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24651. -/
noncomputable def v24651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 3 ⟨7, 42219, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24652. -/
noncomputable def v24652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 4 ⟨7, 42219, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24653. -/
noncomputable def v24653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 5 ⟨7, 42219, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24654. -/
noncomputable def v24654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 6 ⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24655. -/
noncomputable def v24655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 7 ⟨7, 42219, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24656. -/
noncomputable def v24656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 8 ⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24657. -/
noncomputable def v24657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 9 ⟨7, 42219, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24658. -/
noncomputable def v24658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 10 ⟨7, 42219, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24659. -/
noncomputable def v24659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 11 ⟨7, 42219, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24660. -/
noncomputable def v24660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 12 ⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24661. -/
noncomputable def v24661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 13 ⟨7, 42219, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24662. -/
noncomputable def v24662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 14 ⟨7, 42219, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24663. -/
noncomputable def v24663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 15 ⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24664. -/
noncomputable def v24664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 16 ⟨7, 42219, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24665. -/
noncomputable def v24665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 17 ⟨7, 42219, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24666. -/
noncomputable def v24666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 18 ⟨7, 42219, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24667. -/
noncomputable def v24667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 19 ⟨7, 42219, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24668. -/
noncomputable def v24668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 20 ⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24669. -/
noncomputable def v24669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 21 ⟨7, 42219, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24670. -/
noncomputable def v24670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 22 ⟨7, 42219, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24671. -/
noncomputable def v24671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 23 ⟨7, 42219, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24672. -/
noncomputable def v24672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 24 ⟨7, 42219, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24673. -/
noncomputable def v24673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 25 ⟨7, 42219, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24674. -/
noncomputable def v24674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42219 group7_42219_valid 26 ⟨7, 42219, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42220. -/
noncomputable def group7Mask42220 : List PatternKey := [⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42220, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42220, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220,
    2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42220, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42220, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220,
    5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 6, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 6, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42220, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42220_valid : ∀ k ∈ group7Mask42220, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42220 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24675. -/
noncomputable def v24675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 0 ⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24676. -/
noncomputable def v24676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 1 ⟨7, 42220, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24677. -/
noncomputable def v24677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 2 ⟨7, 42220, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24678. -/
noncomputable def v24678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 3 ⟨7, 42220, 2, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24679. -/
noncomputable def v24679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 4 ⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24680. -/
noncomputable def v24680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 5 ⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24681. -/
noncomputable def v24681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 6 ⟨7, 42220, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24682. -/
noncomputable def v24682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 7 ⟨7, 42220, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24683. -/
noncomputable def v24683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 8 ⟨7, 42220, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24684. -/
noncomputable def v24684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 9 ⟨7, 42220, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24685. -/
noncomputable def v24685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 10 ⟨7, 42220, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24686. -/
noncomputable def v24686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 11 ⟨7, 42220, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24687. -/
noncomputable def v24687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 12 ⟨7, 42220, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24688. -/
noncomputable def v24688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 13 ⟨7, 42220, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24689. -/
noncomputable def v24689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 14 ⟨7, 42220, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24690. -/
noncomputable def v24690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 15 ⟨7, 42220, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24691. -/
noncomputable def v24691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 16 ⟨7, 42220, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24692. -/
noncomputable def v24692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 17 ⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24693. -/
noncomputable def v24693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 18 ⟨7, 42220, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24694. -/
noncomputable def v24694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 19 ⟨7, 42220, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24695. -/
noncomputable def v24695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 20 ⟨7, 42220, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24696. -/
noncomputable def v24696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 21 ⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24697. -/
noncomputable def v24697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 22 ⟨7, 42220, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24698. -/
noncomputable def v24698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 23 ⟨7, 42220, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24699. -/
noncomputable def v24699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 24 ⟨7, 42220, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24700. -/
noncomputable def v24700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 25 ⟨7, 42220, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24701. -/
noncomputable def v24701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 26 ⟨7, 42220, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24702. -/
noncomputable def v24702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 27 ⟨7, 42220, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24703. -/
noncomputable def v24703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 28 ⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24704. -/
noncomputable def v24704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 29 ⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24705. -/
noncomputable def v24705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 30 ⟨7, 42220, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24706. -/
noncomputable def v24706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 31 ⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24707. -/
noncomputable def v24707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 32 ⟨7, 42220, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24708. -/
noncomputable def v24708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 33 ⟨7, 42220, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24709. -/
noncomputable def v24709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 34 ⟨7, 42220, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24710. -/
noncomputable def v24710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42220 group7_42220_valid 35 ⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42221. -/
noncomputable def group7Mask42221 : List PatternKey := [⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42221, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42221, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221,
    3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42221, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42221, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42221_valid : ∀ k ∈ group7Mask42221, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42221 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24711. -/
noncomputable def v24711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 0 ⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24712. -/
noncomputable def v24712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 1 ⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24713. -/
noncomputable def v24713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 2 ⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24714. -/
noncomputable def v24714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 3 ⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24715. -/
noncomputable def v24715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 4 ⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24716. -/
noncomputable def v24716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 5 ⟨7, 42221, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24717. -/
noncomputable def v24717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 6 ⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24718. -/
noncomputable def v24718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 7 ⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24719. -/
noncomputable def v24719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 8 ⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24720. -/
noncomputable def v24720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 9 ⟨7, 42221, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24721. -/
noncomputable def v24721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 10 ⟨7, 42221, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24722. -/
noncomputable def v24722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 11 ⟨7, 42221, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24723. -/
noncomputable def v24723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 12 ⟨7, 42221, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24724. -/
noncomputable def v24724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 13 ⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24725. -/
noncomputable def v24725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 14 ⟨7, 42221, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24726. -/
noncomputable def v24726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 15 ⟨7, 42221, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24727. -/
noncomputable def v24727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 16 ⟨7, 42221, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24728. -/
noncomputable def v24728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 17 ⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24729. -/
noncomputable def v24729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 18 ⟨7, 42221, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24730. -/
noncomputable def v24730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 19 ⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24731. -/
noncomputable def v24731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 20 ⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24732. -/
noncomputable def v24732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 21 ⟨7, 42221, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24733. -/
noncomputable def v24733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 22 ⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24734. -/
noncomputable def v24734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 23 ⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24735. -/
noncomputable def v24735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 24 ⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24736. -/
noncomputable def v24736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 25 ⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24737. -/
noncomputable def v24737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 26 ⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24738. -/
noncomputable def v24738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 27 ⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24739. -/
noncomputable def v24739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 28 ⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24740. -/
noncomputable def v24740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 29 ⟨7, 42221, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24741. -/
noncomputable def v24741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 30 ⟨7, 42221, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24742. -/
noncomputable def v24742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 31 ⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24743. -/
noncomputable def v24743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 32 ⟨7, 42221, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24744. -/
noncomputable def v24744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 33 ⟨7, 42221, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24745. -/
noncomputable def v24745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 34 ⟨7, 42221, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24746. -/
noncomputable def v24746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 35 ⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24747. -/
noncomputable def v24747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 36 ⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24748. -/
noncomputable def v24748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 37 ⟨7, 42221, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24749. -/
noncomputable def v24749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 38 ⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24750. -/
noncomputable def v24750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 39 ⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24751. -/
noncomputable def v24751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 40 ⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24752. -/
noncomputable def v24752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 41 ⟨7, 42221, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24753. -/
noncomputable def v24753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 42 ⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24754. -/
noncomputable def v24754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 43 ⟨7, 42221, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24755. -/
noncomputable def v24755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42221 group7_42221_valid 44 ⟨7, 42221, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42222. -/
noncomputable def group7Mask42222 : List PatternKey := [⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42222, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222,
    3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42222, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222,
    6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42222_valid : ∀ k ∈ group7Mask42222, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42222 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24756. -/
noncomputable def v24756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 0 ⟨7, 42222, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24757. -/
noncomputable def v24757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 1 ⟨7, 42222, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24758. -/
noncomputable def v24758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 2 ⟨7, 42222, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24759. -/
noncomputable def v24759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 3 ⟨7, 42222, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24760. -/
noncomputable def v24760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 4 ⟨7, 42222, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24761. -/
noncomputable def v24761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 5 ⟨7, 42222, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24762. -/
noncomputable def v24762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 6 ⟨7, 42222, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24763. -/
noncomputable def v24763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 7 ⟨7, 42222, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24764. -/
noncomputable def v24764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 8 ⟨7, 42222, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24765. -/
noncomputable def v24765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 9 ⟨7, 42222, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24766. -/
noncomputable def v24766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 10 ⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24767. -/
noncomputable def v24767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 11 ⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24768. -/
noncomputable def v24768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 12 ⟨7, 42222, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24769. -/
noncomputable def v24769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 13 ⟨7, 42222, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24770. -/
noncomputable def v24770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 14 ⟨7, 42222, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24771. -/
noncomputable def v24771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 15 ⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24772. -/
noncomputable def v24772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 16 ⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24773. -/
noncomputable def v24773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 17 ⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24774. -/
noncomputable def v24774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 18 ⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24775. -/
noncomputable def v24775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 19 ⟨7, 42222, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24776. -/
noncomputable def v24776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 20 ⟨7, 42222, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24777. -/
noncomputable def v24777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 21 ⟨7, 42222, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24778. -/
noncomputable def v24778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 22 ⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24779. -/
noncomputable def v24779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 23 ⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24780. -/
noncomputable def v24780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 24 ⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24781. -/
noncomputable def v24781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 25 ⟨7, 42222, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24782. -/
noncomputable def v24782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 26 ⟨7, 42222, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24783. -/
noncomputable def v24783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 27 ⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24784. -/
noncomputable def v24784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 28 ⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24785. -/
noncomputable def v24785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 29 ⟨7, 42222, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24786. -/
noncomputable def v24786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 30 ⟨7, 42222, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24787. -/
noncomputable def v24787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 31 ⟨7, 42222, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24788. -/
noncomputable def v24788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 32 ⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24789. -/
noncomputable def v24789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 33 ⟨7, 42222, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24790. -/
noncomputable def v24790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 34 ⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24791. -/
noncomputable def v24791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 35 ⟨7, 42222, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24792. -/
noncomputable def v24792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 36 ⟨7, 42222, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24793. -/
noncomputable def v24793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 37 ⟨7, 42222, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24794. -/
noncomputable def v24794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 38 ⟨7, 42222, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24795. -/
noncomputable def v24795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 39 ⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24796. -/
noncomputable def v24796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 40 ⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24797. -/
noncomputable def v24797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 41 ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24798. -/
noncomputable def v24798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 42 ⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24799. -/
noncomputable def v24799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 43 ⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24800. -/
noncomputable def v24800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42222 group7_42222_valid 44 ⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42223. -/
noncomputable def group7Mask42223 : List PatternKey := [⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42223, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 7, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 7, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_42223_valid : ∀ k ∈ group7Mask42223, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42223 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24801. -/
noncomputable def v24801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 0 ⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24802. -/
noncomputable def v24802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 1 ⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24803. -/
noncomputable def v24803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 2 ⟨7, 42223, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24804. -/
noncomputable def v24804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 3 ⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24805. -/
noncomputable def v24805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 4 ⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24806. -/
noncomputable def v24806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 5 ⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24807. -/
noncomputable def v24807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 6 ⟨7, 42223, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24808. -/
noncomputable def v24808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 7 ⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24809. -/
noncomputable def v24809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 8 ⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24810. -/
noncomputable def v24810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 9 ⟨7, 42223, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24811. -/
noncomputable def v24811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 10 ⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24812. -/
noncomputable def v24812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 11 ⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24813. -/
noncomputable def v24813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 12 ⟨7, 42223, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24814. -/
noncomputable def v24814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 13 ⟨7, 42223, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24815. -/
noncomputable def v24815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 14 ⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24816. -/
noncomputable def v24816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 15 ⟨7, 42223, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24817. -/
noncomputable def v24817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 16 ⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24818. -/
noncomputable def v24818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 17 ⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24819. -/
noncomputable def v24819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 18 ⟨7, 42223, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24820. -/
noncomputable def v24820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 19 ⟨7, 42223, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24821. -/
noncomputable def v24821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 20 ⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24822. -/
noncomputable def v24822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 21 ⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24823. -/
noncomputable def v24823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 22 ⟨7, 42223, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24824. -/
noncomputable def v24824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 23 ⟨7, 42223, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24825. -/
noncomputable def v24825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 24 ⟨7, 42223, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24826. -/
noncomputable def v24826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 25 ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24827. -/
noncomputable def v24827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 26 ⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24828. -/
noncomputable def v24828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 27 ⟨7, 42223, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24829. -/
noncomputable def v24829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 28 ⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24830. -/
noncomputable def v24830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 29 ⟨7, 42223, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24831. -/
noncomputable def v24831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 30 ⟨7, 42223, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24832. -/
noncomputable def v24832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 31 ⟨7, 42223, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24833. -/
noncomputable def v24833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 32 ⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24834. -/
noncomputable def v24834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 33 ⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24835. -/
noncomputable def v24835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 34 ⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24836. -/
noncomputable def v24836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 35 ⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24837. -/
noncomputable def v24837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 36 ⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24838. -/
noncomputable def v24838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 37 ⟨7, 42223, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24839. -/
noncomputable def v24839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 38 ⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24840. -/
noncomputable def v24840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 39 ⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24841. -/
noncomputable def v24841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 40 ⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24842. -/
noncomputable def v24842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 41 ⟨7, 42223, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24843. -/
noncomputable def v24843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 42 ⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24844. -/
noncomputable def v24844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 43 ⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24845. -/
noncomputable def v24845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 44 ⟨7, 42223, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24846. -/
noncomputable def v24846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 45 ⟨7, 42223, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24847. -/
noncomputable def v24847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 46 ⟨7, 42223, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24848. -/
noncomputable def v24848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 47 ⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24849. -/
noncomputable def v24849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 48 ⟨7, 42223, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24850. -/
noncomputable def v24850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 49 ⟨7, 42223, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24851. -/
noncomputable def v24851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 50 ⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24852. -/
noncomputable def v24852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 51 ⟨7, 42223, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24853. -/
noncomputable def v24853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 52 ⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24854. -/
noncomputable def v24854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 53 ⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24855. -/
noncomputable def v24855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42223 group7_42223_valid 54 ⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42232. -/
noncomputable def group7Mask42232 : List PatternKey := [⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232,
    3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 13, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42232_valid : ∀ k ∈ group7Mask42232, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42232 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24856. -/
noncomputable def v24856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 0 ⟨7, 42232, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24857. -/
noncomputable def v24857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 1 ⟨7, 42232, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24858. -/
noncomputable def v24858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 2 ⟨7, 42232, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24859. -/
noncomputable def v24859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 3 ⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24860. -/
noncomputable def v24860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 4 ⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24861. -/
noncomputable def v24861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 5 ⟨7, 42232, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24862. -/
noncomputable def v24862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 6 ⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24863. -/
noncomputable def v24863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 7 ⟨7, 42232, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24864. -/
noncomputable def v24864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 8 ⟨7, 42232, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24865. -/
noncomputable def v24865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 9 ⟨7, 42232, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24866. -/
noncomputable def v24866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 10 ⟨7, 42232, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24867. -/
noncomputable def v24867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 11 ⟨7, 42232, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24868. -/
noncomputable def v24868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42232 group7_42232_valid 12 ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42233. -/
noncomputable def group7Mask42233 : List PatternKey := [⟨7, 42233, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42233, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 5, 10, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42233, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42233_valid : ∀ k ∈ group7Mask42233, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42233 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24869. -/
noncomputable def v24869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 0 ⟨7, 42233, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24870. -/
noncomputable def v24870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 1 ⟨7, 42233, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24871. -/
noncomputable def v24871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 2 ⟨7, 42233, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24872. -/
noncomputable def v24872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 3 ⟨7, 42233, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24873. -/
noncomputable def v24873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 4 ⟨7, 42233, 3, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24874. -/
noncomputable def v24874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 5 ⟨7, 42233, 3, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24875. -/
noncomputable def v24875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 6 ⟨7, 42233, 3, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24876. -/
noncomputable def v24876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 7 ⟨7, 42233, 3, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24877. -/
noncomputable def v24877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 8 ⟨7, 42233, 3, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24878. -/
noncomputable def v24878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 9 ⟨7, 42233, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24879. -/
noncomputable def v24879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 10 ⟨7, 42233, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24880. -/
noncomputable def v24880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 11 ⟨7, 42233, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24881. -/
noncomputable def v24881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 12 ⟨7, 42233, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24882. -/
noncomputable def v24882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 13 ⟨7, 42233, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24883. -/
noncomputable def v24883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 14 ⟨7, 42233, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24884. -/
noncomputable def v24884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 15 ⟨7, 42233, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24885. -/
noncomputable def v24885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42233 group7_42233_valid 16 ⟨7, 42233, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24886. -/
noncomputable def v24886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 0 ⟨7, 42234, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24887. -/
noncomputable def v24887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 1 ⟨7, 42234, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24888. -/
noncomputable def v24888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 2 ⟨7, 42234, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24889. -/
noncomputable def v24889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 3 ⟨7, 42234, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24890. -/
noncomputable def v24890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 4 ⟨7, 42234, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24891. -/
noncomputable def v24891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 5 ⟨7, 42234, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24892. -/
noncomputable def v24892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 6 ⟨7, 42234, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24893. -/
noncomputable def v24893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 7 ⟨7, 42234, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24894. -/
noncomputable def v24894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 8 ⟨7, 42234, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24895. -/
noncomputable def v24895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 9 ⟨7, 42234, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24896. -/
noncomputable def v24896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 10 ⟨7, 42234, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24897. -/
noncomputable def v24897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 11 ⟨7, 42234, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24898. -/
noncomputable def v24898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 12 ⟨7, 42234, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24899. -/
noncomputable def v24899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 13 ⟨7, 42234, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24900. -/
noncomputable def v24900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 14 ⟨7, 42234, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24901. -/
noncomputable def v24901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 15 ⟨7, 42234, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24902. -/
noncomputable def v24902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 16 ⟨7, 42234, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24903. -/
noncomputable def v24903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 17 ⟨7, 42234, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24904. -/
noncomputable def v24904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 18 ⟨7, 42234, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24905. -/
noncomputable def v24905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 19 ⟨7, 42234, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24906. -/
noncomputable def v24906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 20 ⟨7, 42234, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24907. -/
noncomputable def v24907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 21 ⟨7, 42234, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24908. -/
noncomputable def v24908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 22 ⟨7, 42234, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24909. -/
noncomputable def v24909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 23 ⟨7, 42234, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24910. -/
noncomputable def v24910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 24 ⟨7, 42234, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24911. -/
noncomputable def v24911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 25 ⟨7, 42234, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24912. -/
noncomputable def v24912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 26 ⟨7, 42234, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24913. -/
noncomputable def v24913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 27 ⟨7, 42234, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24914. -/
noncomputable def v24914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 28 ⟨7, 42234, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24915. -/
noncomputable def v24915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 29 ⟨7, 42234, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24916. -/
noncomputable def v24916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 30 ⟨7, 42234, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24917. -/
noncomputable def v24917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 31 ⟨7, 42234, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24918. -/
noncomputable def v24918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 32 ⟨7, 42234, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24919. -/
noncomputable def v24919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 33 ⟨7, 42234, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24920. -/
noncomputable def v24920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 34 ⟨7, 42234, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24921. -/
noncomputable def v24921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 35 ⟨7, 42234, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24922. -/
noncomputable def v24922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 36 ⟨7, 42234, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24923. -/
noncomputable def v24923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 37 ⟨7, 42234, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24924. -/
noncomputable def v24924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 38 ⟨7, 42234, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24925. -/
noncomputable def v24925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 39 ⟨7, 42234, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24926. -/
noncomputable def v24926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 40 ⟨7, 42234, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24927. -/
noncomputable def v24927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 41 ⟨7, 42234, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24928. -/
noncomputable def v24928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 42 ⟨7, 42234, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24929. -/
noncomputable def v24929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 43 ⟨7, 42234, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24930. -/
noncomputable def v24930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234
    EN.Certificate.ReplayTargetKeys.Mask0042234.keys42234_valid 44 ⟨7, 42234, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42235. -/
noncomputable def group7Mask42235 : List PatternKey := [⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235,
    0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 0, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42235, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42235, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235,
    4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235,
    6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 7, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42235, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩]
theorem group7_42235_valid : ∀ k ∈ group7Mask42235, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42235 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24931. -/
noncomputable def v24931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 0 ⟨7, 42235, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24932. -/
noncomputable def v24932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 1 ⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24933. -/
noncomputable def v24933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 2 ⟨7, 42235, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24934. -/
noncomputable def v24934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 3 ⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24935. -/
noncomputable def v24935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 4 ⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24936. -/
noncomputable def v24936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 5 ⟨7, 42235, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24937. -/
noncomputable def v24937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 6 ⟨7, 42235, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24938. -/
noncomputable def v24938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 7 ⟨7, 42235, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24939. -/
noncomputable def v24939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 8 ⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24940. -/
noncomputable def v24940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 9 ⟨7, 42235, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24941. -/
noncomputable def v24941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 10 ⟨7, 42235, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24942. -/
noncomputable def v24942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 11 ⟨7, 42235, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24943. -/
noncomputable def v24943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 12 ⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24944. -/
noncomputable def v24944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 13 ⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24945. -/
noncomputable def v24945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 14 ⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24946. -/
noncomputable def v24946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 15 ⟨7, 42235, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24947. -/
noncomputable def v24947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 16 ⟨7, 42235, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24948. -/
noncomputable def v24948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 17 ⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24949. -/
noncomputable def v24949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 18 ⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24950. -/
noncomputable def v24950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 19 ⟨7, 42235, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24951. -/
noncomputable def v24951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 20 ⟨7, 42235, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24952. -/
noncomputable def v24952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 21 ⟨7, 42235, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24953. -/
noncomputable def v24953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 22 ⟨7, 42235, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24954. -/
noncomputable def v24954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 23 ⟨7, 42235, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24955. -/
noncomputable def v24955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 24 ⟨7, 42235, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24956. -/
noncomputable def v24956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 25 ⟨7, 42235, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24957. -/
noncomputable def v24957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 26 ⟨7, 42235, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24958. -/
noncomputable def v24958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 27 ⟨7, 42235, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24959. -/
noncomputable def v24959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 28 ⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24960. -/
noncomputable def v24960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 29 ⟨7, 42235, 4, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24961. -/
noncomputable def v24961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 30 ⟨7, 42235, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24962. -/
noncomputable def v24962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 31 ⟨7, 42235, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24963. -/
noncomputable def v24963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 32 ⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24964. -/
noncomputable def v24964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 33 ⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24965. -/
noncomputable def v24965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 34 ⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24966. -/
noncomputable def v24966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 35 ⟨7, 42235, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24967. -/
noncomputable def v24967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 36 ⟨7, 42235, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24968. -/
noncomputable def v24968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 37 ⟨7, 42235, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24969. -/
noncomputable def v24969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 38 ⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24970. -/
noncomputable def v24970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 39 ⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24971. -/
noncomputable def v24971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 40 ⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24972. -/
noncomputable def v24972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 41 ⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24973. -/
noncomputable def v24973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 42 ⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24974. -/
noncomputable def v24974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 43 ⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24975. -/
noncomputable def v24975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 44 ⟨7, 42235, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24976. -/
noncomputable def v24976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 45 ⟨7, 42235, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24977. -/
noncomputable def v24977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 46 ⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24978. -/
noncomputable def v24978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 47 ⟨7, 42235, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24979. -/
noncomputable def v24979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 48 ⟨7, 42235, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24980. -/
noncomputable def v24980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 49 ⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24981. -/
noncomputable def v24981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 50 ⟨7, 42235, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24982. -/
noncomputable def v24982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 51 ⟨7, 42235, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24983. -/
noncomputable def v24983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 52 ⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24984. -/
noncomputable def v24984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 53 ⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24985. -/
noncomputable def v24985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42235 group7_42235_valid 54 ⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42238. -/
noncomputable def group7Mask42238 : List PatternKey := [⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238,
    1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42238, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238,
    5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 5, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42238_valid : ∀ k ∈ group7Mask42238, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42238 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 24986. -/
noncomputable def v24986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 0 ⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24987. -/
noncomputable def v24987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 1 ⟨7, 42238, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24988. -/
noncomputable def v24988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 2 ⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24989. -/
noncomputable def v24989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 3 ⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24990. -/
noncomputable def v24990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 4 ⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24991. -/
noncomputable def v24991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 5 ⟨7, 42238, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24992. -/
noncomputable def v24992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 6 ⟨7, 42238, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24993. -/
noncomputable def v24993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 7 ⟨7, 42238, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24994. -/
noncomputable def v24994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 8 ⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24995. -/
noncomputable def v24995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 9 ⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24996. -/
noncomputable def v24996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 10 ⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24997. -/
noncomputable def v24997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 11 ⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24998. -/
noncomputable def v24998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 12 ⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 24999. -/
noncomputable def v24999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 13 ⟨7, 42238, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25000. -/
noncomputable def v25000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 14 ⟨7, 42238, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25001. -/
noncomputable def v25001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 15 ⟨7, 42238, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25002. -/
noncomputable def v25002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 16 ⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25003. -/
noncomputable def v25003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 17 ⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25004. -/
noncomputable def v25004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 18 ⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25005. -/
noncomputable def v25005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 19 ⟨7, 42238, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25006. -/
noncomputable def v25006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 20 ⟨7, 42238, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25007. -/
noncomputable def v25007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 21 ⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25008. -/
noncomputable def v25008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 22 ⟨7, 42238, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25009. -/
noncomputable def v25009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 23 ⟨7, 42238, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25010. -/
noncomputable def v25010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 24 ⟨7, 42238, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25011. -/
noncomputable def v25011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 25 ⟨7, 42238, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25012. -/
noncomputable def v25012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 26 ⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25013. -/
noncomputable def v25013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 27 ⟨7, 42238, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25014. -/
noncomputable def v25014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 28 ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25015. -/
noncomputable def v25015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 29 ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25016. -/
noncomputable def v25016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42238 group7_42238_valid 30 ⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42239. -/
noncomputable def group7Mask42239 : List PatternKey := [⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 3, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239,
    3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 6, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 5, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42239, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239,
    6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 6, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 10, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 13, 15, #[0, 0,
    0, 0, 0, 0, 0]⟩]
theorem group7_42239_valid : ∀ k ∈ group7Mask42239, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42239 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25017. -/
noncomputable def v25017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 0 ⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25018. -/
noncomputable def v25018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 1 ⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25019. -/
noncomputable def v25019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 2 ⟨7, 42239, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25020. -/
noncomputable def v25020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 3 ⟨7, 42239, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25021. -/
noncomputable def v25021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 4 ⟨7, 42239, 0, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25022. -/
noncomputable def v25022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 5 ⟨7, 42239, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25023. -/
noncomputable def v25023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 6 ⟨7, 42239, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25024. -/
noncomputable def v25024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 7 ⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25025. -/
noncomputable def v25025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 8 ⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25026. -/
noncomputable def v25026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 9 ⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25027. -/
noncomputable def v25027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 10 ⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25028. -/
noncomputable def v25028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 11 ⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25029. -/
noncomputable def v25029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 12 ⟨7, 42239, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25030. -/
noncomputable def v25030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 13 ⟨7, 42239, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25031. -/
noncomputable def v25031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 14 ⟨7, 42239, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25032. -/
noncomputable def v25032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 15 ⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25033. -/
noncomputable def v25033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 16 ⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25034. -/
noncomputable def v25034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 17 ⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25035. -/
noncomputable def v25035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 18 ⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25036. -/
noncomputable def v25036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 19 ⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25037. -/
noncomputable def v25037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 20 ⟨7, 42239, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25038. -/
noncomputable def v25038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 21 ⟨7, 42239, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25039. -/
noncomputable def v25039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 22 ⟨7, 42239, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25040. -/
noncomputable def v25040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 23 ⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25041. -/
noncomputable def v25041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 24 ⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25042. -/
noncomputable def v25042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 25 ⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25043. -/
noncomputable def v25043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 26 ⟨7, 42239, 5, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25044. -/
noncomputable def v25044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 27 ⟨7, 42239, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25045. -/
noncomputable def v25045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 28 ⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25046. -/
noncomputable def v25046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 29 ⟨7, 42239, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25047. -/
noncomputable def v25047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 30 ⟨7, 42239, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25048. -/
noncomputable def v25048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 31 ⟨7, 42239, 6, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25049. -/
noncomputable def v25049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 32 ⟨7, 42239, 6, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25050. -/
noncomputable def v25050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 33 ⟨7, 42239, 6, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25051. -/
noncomputable def v25051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 34 ⟨7, 42239, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25052. -/
noncomputable def v25052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 35 ⟨7, 42239, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25053. -/
noncomputable def v25053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 36 ⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25054. -/
noncomputable def v25054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42239 group7_42239_valid 37 ⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42414. -/
noncomputable def group7Mask42414 : List PatternKey := [⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42414, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 2,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414,
    5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 7,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42414, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42414, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42414_valid : ∀ k ∈ group7Mask42414, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42414 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25055. -/
noncomputable def v25055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 0 ⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25056. -/
noncomputable def v25056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 1 ⟨7, 42414, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25057. -/
noncomputable def v25057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 2 ⟨7, 42414, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25058. -/
noncomputable def v25058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 3 ⟨7, 42414, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25059. -/
noncomputable def v25059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 4 ⟨7, 42414, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25060. -/
noncomputable def v25060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 5 ⟨7, 42414, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25061. -/
noncomputable def v25061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 6 ⟨7, 42414, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25062. -/
noncomputable def v25062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 7 ⟨7, 42414, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25063. -/
noncomputable def v25063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 8 ⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25064. -/
noncomputable def v25064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 9 ⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25065. -/
noncomputable def v25065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 10 ⟨7, 42414, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25066. -/
noncomputable def v25066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 11 ⟨7, 42414, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25067. -/
noncomputable def v25067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 12 ⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25068. -/
noncomputable def v25068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 13 ⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25069. -/
noncomputable def v25069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 14 ⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25070. -/
noncomputable def v25070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 15 ⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25071. -/
noncomputable def v25071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 16 ⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25072. -/
noncomputable def v25072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 17 ⟨7, 42414, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25073. -/
noncomputable def v25073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 18 ⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25074. -/
noncomputable def v25074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 19 ⟨7, 42414, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25075. -/
noncomputable def v25075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 20 ⟨7, 42414, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25076. -/
noncomputable def v25076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 21 ⟨7, 42414, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25077. -/
noncomputable def v25077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 22 ⟨7, 42414, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25078. -/
noncomputable def v25078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 23 ⟨7, 42414, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25079. -/
noncomputable def v25079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 24 ⟨7, 42414, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25080. -/
noncomputable def v25080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 25 ⟨7, 42414, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25081. -/
noncomputable def v25081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 26 ⟨7, 42414, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25082. -/
noncomputable def v25082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 27 ⟨7, 42414, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25083. -/
noncomputable def v25083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 28 ⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25084. -/
noncomputable def v25084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 29 ⟨7, 42414, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25085. -/
noncomputable def v25085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42414 group7_42414_valid 30 ⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42415. -/
noncomputable def group7Mask42415 : List PatternKey := [⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415,
    0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42415, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42415, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415,
    10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 10,
    15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 13, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42415_valid : ∀ k ∈ group7Mask42415, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42415 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25086. -/
noncomputable def v25086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 0 ⟨7, 42415, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25087. -/
noncomputable def v25087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 1 ⟨7, 42415, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25088. -/
noncomputable def v25088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 2 ⟨7, 42415, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25089. -/
noncomputable def v25089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 3 ⟨7, 42415, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25090. -/
noncomputable def v25090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 4 ⟨7, 42415, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25091. -/
noncomputable def v25091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 5 ⟨7, 42415, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25092. -/
noncomputable def v25092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 6 ⟨7, 42415, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25093. -/
noncomputable def v25093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 7 ⟨7, 42415, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25094. -/
noncomputable def v25094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 8 ⟨7, 42415, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25095. -/
noncomputable def v25095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 9 ⟨7, 42415, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25096. -/
noncomputable def v25096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 10 ⟨7, 42415, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25097. -/
noncomputable def v25097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 11 ⟨7, 42415, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25098. -/
noncomputable def v25098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 12 ⟨7, 42415, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25099. -/
noncomputable def v25099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 13 ⟨7, 42415, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25100. -/
noncomputable def v25100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 14 ⟨7, 42415, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25101. -/
noncomputable def v25101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 15 ⟨7, 42415, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25102. -/
noncomputable def v25102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 16 ⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25103. -/
noncomputable def v25103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 17 ⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25104. -/
noncomputable def v25104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 18 ⟨7, 42415, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25105. -/
noncomputable def v25105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 19 ⟨7, 42415, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25106. -/
noncomputable def v25106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 20 ⟨7, 42415, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25107. -/
noncomputable def v25107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 21 ⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25108. -/
noncomputable def v25108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 22 ⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25109. -/
noncomputable def v25109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 23 ⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25110. -/
noncomputable def v25110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 24 ⟨7, 42415, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25111. -/
noncomputable def v25111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 25 ⟨7, 42415, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25112. -/
noncomputable def v25112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 26 ⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25113. -/
noncomputable def v25113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 27 ⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25114. -/
noncomputable def v25114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 28 ⟨7, 42415, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25115. -/
noncomputable def v25115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 29 ⟨7, 42415, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25116. -/
noncomputable def v25116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 30 ⟨7, 42415, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25117. -/
noncomputable def v25117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 31 ⟨7, 42415, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25118. -/
noncomputable def v25118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 32 ⟨7, 42415, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25119. -/
noncomputable def v25119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 33 ⟨7, 42415, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25120. -/
noncomputable def v25120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 34 ⟨7, 42415, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25121. -/
noncomputable def v25121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 35 ⟨7, 42415, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25122. -/
noncomputable def v25122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 36 ⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25123. -/
noncomputable def v25123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 37 ⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25124. -/
noncomputable def v25124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42415 group7_42415_valid 38 ⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42418. -/
noncomputable def group7Mask42418 : List PatternKey := [⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42418, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42418, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418,
    1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 5, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42418, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42418, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42418_valid : ∀ k ∈ group7Mask42418, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42418 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25125. -/
noncomputable def v25125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 0 ⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25126. -/
noncomputable def v25126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 1 ⟨7, 42418, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25127. -/
noncomputable def v25127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 2 ⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25128. -/
noncomputable def v25128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 3 ⟨7, 42418, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25129. -/
noncomputable def v25129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 4 ⟨7, 42418, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25130. -/
noncomputable def v25130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 5 ⟨7, 42418, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25131. -/
noncomputable def v25131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 6 ⟨7, 42418, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25132. -/
noncomputable def v25132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 7 ⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25133. -/
noncomputable def v25133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 8 ⟨7, 42418, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25134. -/
noncomputable def v25134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 9 ⟨7, 42418, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25135. -/
noncomputable def v25135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 10 ⟨7, 42418, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25136. -/
noncomputable def v25136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 11 ⟨7, 42418, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25137. -/
noncomputable def v25137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42418 group7_42418_valid 12 ⟨7, 42418, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42419. -/
noncomputable def group7Mask42419 : List PatternKey := [⟨7, 42419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42419, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419,
    1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 13, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42419, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42419, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 5, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42419, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42419_valid : ∀ k ∈ group7Mask42419, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42419 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25138. -/
noncomputable def v25138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 0 ⟨7, 42419, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25139. -/
noncomputable def v25139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 1 ⟨7, 42419, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25140. -/
noncomputable def v25140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 2 ⟨7, 42419, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25141. -/
noncomputable def v25141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 3 ⟨7, 42419, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25142. -/
noncomputable def v25142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 4 ⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25143. -/
noncomputable def v25143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 5 ⟨7, 42419, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25144. -/
noncomputable def v25144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 6 ⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25145. -/
noncomputable def v25145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 7 ⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25146. -/
noncomputable def v25146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 8 ⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25147. -/
noncomputable def v25147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 9 ⟨7, 42419, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25148. -/
noncomputable def v25148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 10 ⟨7, 42419, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25149. -/
noncomputable def v25149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 11 ⟨7, 42419, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25150. -/
noncomputable def v25150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 12 ⟨7, 42419, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25151. -/
noncomputable def v25151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 13 ⟨7, 42419, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25152. -/
noncomputable def v25152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 14 ⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25153. -/
noncomputable def v25153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 15 ⟨7, 42419, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25154. -/
noncomputable def v25154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42419 group7_42419_valid 16 ⟨7, 42419, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42422. -/
noncomputable def group7Mask42422 : List PatternKey := [⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42422, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422,
    5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 5, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42422, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42422, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42422, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42422, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42422_valid : ∀ k ∈ group7Mask42422, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42422 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25155. -/
noncomputable def v25155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 0 ⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25156. -/
noncomputable def v25156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 1 ⟨7, 42422, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25157. -/
noncomputable def v25157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 2 ⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25158. -/
noncomputable def v25158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 3 ⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25159. -/
noncomputable def v25159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 4 ⟨7, 42422, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25160. -/
noncomputable def v25160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 5 ⟨7, 42422, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25161. -/
noncomputable def v25161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 6 ⟨7, 42422, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25162. -/
noncomputable def v25162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 7 ⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25163. -/
noncomputable def v25163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 8 ⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25164. -/
noncomputable def v25164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 9 ⟨7, 42422, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25165. -/
noncomputable def v25165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 10 ⟨7, 42422, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25166. -/
noncomputable def v25166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 11 ⟨7, 42422, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25167. -/
noncomputable def v25167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 12 ⟨7, 42422, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25168. -/
noncomputable def v25168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 13 ⟨7, 42422, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25169. -/
noncomputable def v25169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 14 ⟨7, 42422, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25170. -/
noncomputable def v25170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 15 ⟨7, 42422, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25171. -/
noncomputable def v25171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 16 ⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25172. -/
noncomputable def v25172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 17 ⟨7, 42422, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25173. -/
noncomputable def v25173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 18 ⟨7, 42422, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25174. -/
noncomputable def v25174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 19 ⟨7, 42422, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25175. -/
noncomputable def v25175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 20 ⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25176. -/
noncomputable def v25176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 21 ⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25177. -/
noncomputable def v25177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 22 ⟨7, 42422, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25178. -/
noncomputable def v25178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 23 ⟨7, 42422, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25179. -/
noncomputable def v25179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 24 ⟨7, 42422, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25180. -/
noncomputable def v25180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 25 ⟨7, 42422, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25181. -/
noncomputable def v25181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 26 ⟨7, 42422, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25182. -/
noncomputable def v25182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 27 ⟨7, 42422, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25183. -/
noncomputable def v25183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 28 ⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25184. -/
noncomputable def v25184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 29 ⟨7, 42422, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25185. -/
noncomputable def v25185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 30 ⟨7, 42422, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25186. -/
noncomputable def v25186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 31 ⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25187. -/
noncomputable def v25187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 32 ⟨7, 42422, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25188. -/
noncomputable def v25188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 33 ⟨7, 42422, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25189. -/
noncomputable def v25189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 34 ⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25190. -/
noncomputable def v25190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 35 ⟨7, 42422, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25191. -/
noncomputable def v25191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42422 group7_42422_valid 36 ⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 42423. -/
noncomputable def group7Mask42423 : List PatternKey := [⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42423, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423,
    0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 1, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 7, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423,
    7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 7, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 7, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 42423, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 42423, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_42423_valid : ∀ k ∈ group7Mask42423, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (42423 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 25192. -/
noncomputable def v25192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 0 ⟨7, 42423, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25193. -/
noncomputable def v25193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 1 ⟨7, 42423, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25194. -/
noncomputable def v25194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 2 ⟨7, 42423, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25195. -/
noncomputable def v25195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 3 ⟨7, 42423, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25196. -/
noncomputable def v25196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 4 ⟨7, 42423, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25197. -/
noncomputable def v25197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 5 ⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25198. -/
noncomputable def v25198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 6 ⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25199. -/
noncomputable def v25199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 7 ⟨7, 42423, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25200. -/
noncomputable def v25200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 8 ⟨7, 42423, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25201. -/
noncomputable def v25201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 9 ⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25202. -/
noncomputable def v25202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 10 ⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25203. -/
noncomputable def v25203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 11 ⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25204. -/
noncomputable def v25204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 12 ⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25205. -/
noncomputable def v25205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 13 ⟨7, 42423, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25206. -/
noncomputable def v25206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 14 ⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25207. -/
noncomputable def v25207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 15 ⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25208. -/
noncomputable def v25208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 16 ⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25209. -/
noncomputable def v25209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 17 ⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25210. -/
noncomputable def v25210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 18 ⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25211. -/
noncomputable def v25211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 19 ⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25212. -/
noncomputable def v25212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 20 ⟨7, 42423, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25213. -/
noncomputable def v25213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 21 ⟨7, 42423, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25214. -/
noncomputable def v25214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 22 ⟨7, 42423, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25215. -/
noncomputable def v25215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 23 ⟨7, 42423, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25216. -/
noncomputable def v25216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 24 ⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25217. -/
noncomputable def v25217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 25 ⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25218. -/
noncomputable def v25218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 26 ⟨7, 42423, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25219. -/
noncomputable def v25219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 27 ⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25220. -/
noncomputable def v25220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 28 ⟨7, 42423, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25221. -/
noncomputable def v25221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 29 ⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25222. -/
noncomputable def v25222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 30 ⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25223. -/
noncomputable def v25223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 31 ⟨7, 42423, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25224. -/
noncomputable def v25224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 32 ⟨7, 42423, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25225. -/
noncomputable def v25225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 33 ⟨7, 42423, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25226. -/
noncomputable def v25226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 34 ⟨7, 42423, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25227. -/
noncomputable def v25227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 35 ⟨7, 42423, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25228. -/
noncomputable def v25228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 36 ⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25229. -/
noncomputable def v25229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 37 ⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25230. -/
noncomputable def v25230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 38 ⟨7, 42423, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25231. -/
noncomputable def v25231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 39 ⟨7, 42423, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25232. -/
noncomputable def v25232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 40 ⟨7, 42423, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25233. -/
noncomputable def v25233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 41 ⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25234. -/
noncomputable def v25234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 42 ⟨7, 42423, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25235. -/
noncomputable def v25235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 43 ⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25236. -/
noncomputable def v25236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 44 ⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 25237. -/
noncomputable def v25237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask42423 group7_42423_valid 45 ⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
end EN.Certificate.SharedKeys
