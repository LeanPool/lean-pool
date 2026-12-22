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
/-- The canonical keys on 7 active vertices and adjacency mask 380415. -/
noncomputable def group7Mask380415 : List PatternKey := [⟨7, 380415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380415, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380415_valid : ∀ k ∈ group7Mask380415, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380415 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45561. -/
noncomputable def v45561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 0 ⟨7, 380415, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45562. -/
noncomputable def v45562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 1 ⟨7, 380415, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45563. -/
noncomputable def v45563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 2 ⟨7, 380415, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45564. -/
noncomputable def v45564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 3 ⟨7, 380415, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45565. -/
noncomputable def v45565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 4 ⟨7, 380415, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45566. -/
noncomputable def v45566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 5 ⟨7, 380415, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45567. -/
noncomputable def v45567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 6 ⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45568. -/
noncomputable def v45568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 7 ⟨7, 380415, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45569. -/
noncomputable def v45569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 8 ⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45570. -/
noncomputable def v45570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 9 ⟨7, 380415, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45571. -/
noncomputable def v45571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 10 ⟨7, 380415, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45572. -/
noncomputable def v45572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 11 ⟨7, 380415, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45573. -/
noncomputable def v45573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 12 ⟨7, 380415, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45574. -/
noncomputable def v45574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 13 ⟨7, 380415, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45575. -/
noncomputable def v45575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 14 ⟨7, 380415, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45576. -/
noncomputable def v45576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 15 ⟨7, 380415, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45577. -/
noncomputable def v45577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 16 ⟨7, 380415, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45578. -/
noncomputable def v45578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 17 ⟨7, 380415, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45579. -/
noncomputable def v45579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 18 ⟨7, 380415, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45580. -/
noncomputable def v45580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 19 ⟨7, 380415, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45581. -/
noncomputable def v45581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 20 ⟨7, 380415, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45582. -/
noncomputable def v45582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 21 ⟨7, 380415, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45583. -/
noncomputable def v45583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 22 ⟨7, 380415, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45584. -/
noncomputable def v45584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 23 ⟨7, 380415, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45585. -/
noncomputable def v45585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 24 ⟨7, 380415, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45586. -/
noncomputable def v45586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 25 ⟨7, 380415, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45587. -/
noncomputable def v45587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 26 ⟨7, 380415, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45588. -/
noncomputable def v45588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 27 ⟨7, 380415, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45589. -/
noncomputable def v45589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 28 ⟨7, 380415, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45590. -/
noncomputable def v45590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 29 ⟨7, 380415, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45591. -/
noncomputable def v45591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 30 ⟨7, 380415, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45592. -/
noncomputable def v45592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 31 ⟨7, 380415, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45593. -/
noncomputable def v45593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 32 ⟨7, 380415, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45594. -/
noncomputable def v45594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 33 ⟨7, 380415, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45595. -/
noncomputable def v45595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 34 ⟨7, 380415, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45596. -/
noncomputable def v45596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 35 ⟨7, 380415, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45597. -/
noncomputable def v45597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 36 ⟨7, 380415, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45598. -/
noncomputable def v45598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 37 ⟨7, 380415, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45599. -/
noncomputable def v45599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 38 ⟨7, 380415, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45600. -/
noncomputable def v45600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 39 ⟨7, 380415, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45601. -/
noncomputable def v45601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 40 ⟨7, 380415, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45602. -/
noncomputable def v45602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 41 ⟨7, 380415, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45603. -/
noncomputable def v45603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 42 ⟨7, 380415, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45604. -/
noncomputable def v45604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 43 ⟨7, 380415, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45605. -/
noncomputable def v45605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 44 ⟨7, 380415, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45606. -/
noncomputable def v45606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 45 ⟨7, 380415, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45607. -/
noncomputable def v45607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 46 ⟨7, 380415, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45608. -/
noncomputable def v45608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 47 ⟨7, 380415, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45609. -/
noncomputable def v45609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 48 ⟨7, 380415, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45610. -/
noncomputable def v45610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 49 ⟨7, 380415, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45611. -/
noncomputable def v45611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 50 ⟨7, 380415, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45612. -/
noncomputable def v45612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 51 ⟨7, 380415, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45613. -/
noncomputable def v45613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 52 ⟨7, 380415, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45614. -/
noncomputable def v45614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 53 ⟨7, 380415, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45615. -/
noncomputable def v45615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 54 ⟨7, 380415, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45616. -/
noncomputable def v45616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 55 ⟨7, 380415, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45617. -/
noncomputable def v45617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 56 ⟨7, 380415, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45618. -/
noncomputable def v45618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 57 ⟨7, 380415, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45619. -/
noncomputable def v45619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 58 ⟨7, 380415, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45620. -/
noncomputable def v45620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 59 ⟨7, 380415, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45621. -/
noncomputable def v45621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 60 ⟨7, 380415, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45622. -/
noncomputable def v45622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 61 ⟨7, 380415, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45623. -/
noncomputable def v45623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 62 ⟨7, 380415, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45624. -/
noncomputable def v45624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380415 group7_380415_valid 63 ⟨7, 380415, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380731. -/
noncomputable def group7Mask380731 : List PatternKey := [⟨7, 380731, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380731, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380731, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380731_valid : ∀ k ∈ group7Mask380731, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380731 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45625. -/
noncomputable def v45625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 0 ⟨7, 380731, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45626. -/
noncomputable def v45626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 1 ⟨7, 380731, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45627. -/
noncomputable def v45627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 2 ⟨7, 380731, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45628. -/
noncomputable def v45628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 3 ⟨7, 380731, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45629. -/
noncomputable def v45629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 4 ⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45630. -/
noncomputable def v45630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 5 ⟨7, 380731, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45631. -/
noncomputable def v45631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 6 ⟨7, 380731, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45632. -/
noncomputable def v45632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 7 ⟨7, 380731, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45633. -/
noncomputable def v45633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 8 ⟨7, 380731, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45634. -/
noncomputable def v45634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 9 ⟨7, 380731, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45635. -/
noncomputable def v45635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 10 ⟨7, 380731, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45636. -/
noncomputable def v45636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 11 ⟨7, 380731, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45637. -/
noncomputable def v45637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 12 ⟨7, 380731, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45638. -/
noncomputable def v45638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 13 ⟨7, 380731, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45639. -/
noncomputable def v45639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 14 ⟨7, 380731, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45640. -/
noncomputable def v45640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 15 ⟨7, 380731, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45641. -/
noncomputable def v45641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 16 ⟨7, 380731, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45642. -/
noncomputable def v45642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 17 ⟨7, 380731, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45643. -/
noncomputable def v45643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 18 ⟨7, 380731, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45644. -/
noncomputable def v45644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 19 ⟨7, 380731, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45645. -/
noncomputable def v45645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 20 ⟨7, 380731, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45646. -/
noncomputable def v45646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 21 ⟨7, 380731, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45647. -/
noncomputable def v45647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 22 ⟨7, 380731, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45648. -/
noncomputable def v45648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 23 ⟨7, 380731, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45649. -/
noncomputable def v45649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 24 ⟨7, 380731, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45650. -/
noncomputable def v45650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 25 ⟨7, 380731, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45651. -/
noncomputable def v45651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 26 ⟨7, 380731, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45652. -/
noncomputable def v45652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 27 ⟨7, 380731, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45653. -/
noncomputable def v45653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 28 ⟨7, 380731, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45654. -/
noncomputable def v45654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 29 ⟨7, 380731, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45655. -/
noncomputable def v45655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 30 ⟨7, 380731, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45656. -/
noncomputable def v45656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 31 ⟨7, 380731, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45657. -/
noncomputable def v45657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 32 ⟨7, 380731, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45658. -/
noncomputable def v45658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 33 ⟨7, 380731, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45659. -/
noncomputable def v45659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 34 ⟨7, 380731, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45660. -/
noncomputable def v45660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 35 ⟨7, 380731, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45661. -/
noncomputable def v45661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 36 ⟨7, 380731, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45662. -/
noncomputable def v45662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 37 ⟨7, 380731, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45663. -/
noncomputable def v45663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 38 ⟨7, 380731, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45664. -/
noncomputable def v45664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 39 ⟨7, 380731, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45665. -/
noncomputable def v45665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 40 ⟨7, 380731, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45666. -/
noncomputable def v45666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 41 ⟨7, 380731, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45667. -/
noncomputable def v45667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 42 ⟨7, 380731, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45668. -/
noncomputable def v45668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 43 ⟨7, 380731, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45669. -/
noncomputable def v45669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 44 ⟨7, 380731, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45670. -/
noncomputable def v45670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 45 ⟨7, 380731, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45671. -/
noncomputable def v45671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 46 ⟨7, 380731, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45672. -/
noncomputable def v45672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 47 ⟨7, 380731, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45673. -/
noncomputable def v45673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 48 ⟨7, 380731, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45674. -/
noncomputable def v45674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 49 ⟨7, 380731, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45675. -/
noncomputable def v45675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 50 ⟨7, 380731, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45676. -/
noncomputable def v45676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 51 ⟨7, 380731, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45677. -/
noncomputable def v45677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 52 ⟨7, 380731, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45678. -/
noncomputable def v45678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 53 ⟨7, 380731, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45679. -/
noncomputable def v45679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 54 ⟨7, 380731, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45680. -/
noncomputable def v45680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 55 ⟨7, 380731, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45681. -/
noncomputable def v45681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 56 ⟨7, 380731, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45682. -/
noncomputable def v45682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 57 ⟨7, 380731, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45683. -/
noncomputable def v45683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 58 ⟨7, 380731, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45684. -/
noncomputable def v45684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 59 ⟨7, 380731, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45685. -/
noncomputable def v45685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380731 group7_380731_valid 60 ⟨7, 380731, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380735. -/
noncomputable def group7Mask380735 : List PatternKey := [⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380735, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380735_valid : ∀ k ∈ group7Mask380735, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380735 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45686. -/
noncomputable def v45686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 0 ⟨7, 380735, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45687. -/
noncomputable def v45687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 1 ⟨7, 380735, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45688. -/
noncomputable def v45688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 2 ⟨7, 380735, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45689. -/
noncomputable def v45689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 3 ⟨7, 380735, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45690. -/
noncomputable def v45690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 4 ⟨7, 380735, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45691. -/
noncomputable def v45691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 5 ⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45692. -/
noncomputable def v45692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 6 ⟨7, 380735, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45693. -/
noncomputable def v45693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 7 ⟨7, 380735, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45694. -/
noncomputable def v45694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 8 ⟨7, 380735, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45695. -/
noncomputable def v45695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 9 ⟨7, 380735, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45696. -/
noncomputable def v45696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 10 ⟨7, 380735, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45697. -/
noncomputable def v45697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 11 ⟨7, 380735, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45698. -/
noncomputable def v45698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 12 ⟨7, 380735, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45699. -/
noncomputable def v45699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 13 ⟨7, 380735, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45700. -/
noncomputable def v45700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 14 ⟨7, 380735, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45701. -/
noncomputable def v45701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 15 ⟨7, 380735, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45702. -/
noncomputable def v45702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 16 ⟨7, 380735, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45703. -/
noncomputable def v45703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 17 ⟨7, 380735, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45704. -/
noncomputable def v45704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 18 ⟨7, 380735, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45705. -/
noncomputable def v45705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 19 ⟨7, 380735, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45706. -/
noncomputable def v45706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 20 ⟨7, 380735, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45707. -/
noncomputable def v45707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 21 ⟨7, 380735, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45708. -/
noncomputable def v45708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 22 ⟨7, 380735, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45709. -/
noncomputable def v45709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 23 ⟨7, 380735, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45710. -/
noncomputable def v45710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 24 ⟨7, 380735, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45711. -/
noncomputable def v45711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 25 ⟨7, 380735, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45712. -/
noncomputable def v45712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 26 ⟨7, 380735, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45713. -/
noncomputable def v45713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 27 ⟨7, 380735, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45714. -/
noncomputable def v45714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 28 ⟨7, 380735, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45715. -/
noncomputable def v45715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 29 ⟨7, 380735, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45716. -/
noncomputable def v45716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 30 ⟨7, 380735, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45717. -/
noncomputable def v45717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 31 ⟨7, 380735, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45718. -/
noncomputable def v45718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 32 ⟨7, 380735, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45719. -/
noncomputable def v45719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 33 ⟨7, 380735, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45720. -/
noncomputable def v45720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 34 ⟨7, 380735, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45721. -/
noncomputable def v45721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 35 ⟨7, 380735, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45722. -/
noncomputable def v45722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 36 ⟨7, 380735, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45723. -/
noncomputable def v45723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 37 ⟨7, 380735, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45724. -/
noncomputable def v45724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 38 ⟨7, 380735, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45725. -/
noncomputable def v45725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 39 ⟨7, 380735, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45726. -/
noncomputable def v45726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 40 ⟨7, 380735, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45727. -/
noncomputable def v45727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380735 group7_380735_valid 41 ⟨7, 380735, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380795. -/
noncomputable def group7Mask380795 : List PatternKey := [⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380795, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380795, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380795_valid : ∀ k ∈ group7Mask380795, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380795 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45728. -/
noncomputable def v45728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 0 ⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45729. -/
noncomputable def v45729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 1 ⟨7, 380795, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45730. -/
noncomputable def v45730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 2 ⟨7, 380795, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45731. -/
noncomputable def v45731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 3 ⟨7, 380795, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45732. -/
noncomputable def v45732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 4 ⟨7, 380795, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45733. -/
noncomputable def v45733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 5 ⟨7, 380795, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45734. -/
noncomputable def v45734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 6 ⟨7, 380795, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45735. -/
noncomputable def v45735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 7 ⟨7, 380795, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45736. -/
noncomputable def v45736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 8 ⟨7, 380795, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45737. -/
noncomputable def v45737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 9 ⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45738. -/
noncomputable def v45738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 10 ⟨7, 380795, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45739. -/
noncomputable def v45739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 11 ⟨7, 380795, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45740. -/
noncomputable def v45740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 12 ⟨7, 380795, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45741. -/
noncomputable def v45741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 13 ⟨7, 380795, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45742. -/
noncomputable def v45742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 14 ⟨7, 380795, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45743. -/
noncomputable def v45743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 15 ⟨7, 380795, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45744. -/
noncomputable def v45744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 16 ⟨7, 380795, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45745. -/
noncomputable def v45745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 17 ⟨7, 380795, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45746. -/
noncomputable def v45746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 18 ⟨7, 380795, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45747. -/
noncomputable def v45747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 19 ⟨7, 380795, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45748. -/
noncomputable def v45748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 20 ⟨7, 380795, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45749. -/
noncomputable def v45749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 21 ⟨7, 380795, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45750. -/
noncomputable def v45750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 22 ⟨7, 380795, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45751. -/
noncomputable def v45751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 23 ⟨7, 380795, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45752. -/
noncomputable def v45752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 24 ⟨7, 380795, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45753. -/
noncomputable def v45753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 25 ⟨7, 380795, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45754. -/
noncomputable def v45754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 26 ⟨7, 380795, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45755. -/
noncomputable def v45755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 27 ⟨7, 380795, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45756. -/
noncomputable def v45756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 28 ⟨7, 380795, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45757. -/
noncomputable def v45757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 29 ⟨7, 380795, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45758. -/
noncomputable def v45758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 30 ⟨7, 380795, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45759. -/
noncomputable def v45759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 31 ⟨7, 380795, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45760. -/
noncomputable def v45760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 32 ⟨7, 380795, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45761. -/
noncomputable def v45761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 33 ⟨7, 380795, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45762. -/
noncomputable def v45762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 34 ⟨7, 380795, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45763. -/
noncomputable def v45763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 35 ⟨7, 380795, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45764. -/
noncomputable def v45764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 36 ⟨7, 380795, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45765. -/
noncomputable def v45765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 37 ⟨7, 380795, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45766. -/
noncomputable def v45766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 38 ⟨7, 380795, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45767. -/
noncomputable def v45767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 39 ⟨7, 380795, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45768. -/
noncomputable def v45768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 40 ⟨7, 380795, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45769. -/
noncomputable def v45769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 41 ⟨7, 380795, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45770. -/
noncomputable def v45770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 42 ⟨7, 380795, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45771. -/
noncomputable def v45771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 43 ⟨7, 380795, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45772. -/
noncomputable def v45772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 44 ⟨7, 380795, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45773. -/
noncomputable def v45773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380795 group7_380795_valid 45 ⟨7, 380795, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380796. -/
noncomputable def group7Mask380796 : List PatternKey := [⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380796, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380796, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380796_valid : ∀ k ∈ group7Mask380796, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380796 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45774. -/
noncomputable def v45774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 0 ⟨7, 380796, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45775. -/
noncomputable def v45775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 1 ⟨7, 380796, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45776. -/
noncomputable def v45776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 2 ⟨7, 380796, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45777. -/
noncomputable def v45777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 3 ⟨7, 380796, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45778. -/
noncomputable def v45778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 4 ⟨7, 380796, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45779. -/
noncomputable def v45779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 5 ⟨7, 380796, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45780. -/
noncomputable def v45780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 6 ⟨7, 380796, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45781. -/
noncomputable def v45781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 7 ⟨7, 380796, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45782. -/
noncomputable def v45782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 8 ⟨7, 380796, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45783. -/
noncomputable def v45783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 9 ⟨7, 380796, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45784. -/
noncomputable def v45784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 10 ⟨7, 380796, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45785. -/
noncomputable def v45785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 11 ⟨7, 380796, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45786. -/
noncomputable def v45786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 12 ⟨7, 380796, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45787. -/
noncomputable def v45787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 13 ⟨7, 380796, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45788. -/
noncomputable def v45788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 14 ⟨7, 380796, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45789. -/
noncomputable def v45789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 15 ⟨7, 380796, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45790. -/
noncomputable def v45790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 16 ⟨7, 380796, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45791. -/
noncomputable def v45791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 17 ⟨7, 380796, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45792. -/
noncomputable def v45792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 18 ⟨7, 380796, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45793. -/
noncomputable def v45793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 19 ⟨7, 380796, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45794. -/
noncomputable def v45794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 20 ⟨7, 380796, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45795. -/
noncomputable def v45795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 21 ⟨7, 380796, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45796. -/
noncomputable def v45796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 22 ⟨7, 380796, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45797. -/
noncomputable def v45797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 23 ⟨7, 380796, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45798. -/
noncomputable def v45798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 24 ⟨7, 380796, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45799. -/
noncomputable def v45799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 25 ⟨7, 380796, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45800. -/
noncomputable def v45800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 26 ⟨7, 380796, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45801. -/
noncomputable def v45801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 27 ⟨7, 380796, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45802. -/
noncomputable def v45802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 28 ⟨7, 380796, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45803. -/
noncomputable def v45803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 29 ⟨7, 380796, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45804. -/
noncomputable def v45804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 30 ⟨7, 380796, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45805. -/
noncomputable def v45805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 31 ⟨7, 380796, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45806. -/
noncomputable def v45806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 32 ⟨7, 380796, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45807. -/
noncomputable def v45807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 33 ⟨7, 380796, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45808. -/
noncomputable def v45808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 34 ⟨7, 380796, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45809. -/
noncomputable def v45809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 35 ⟨7, 380796, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45810. -/
noncomputable def v45810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 36 ⟨7, 380796, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45811. -/
noncomputable def v45811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380796 group7_380796_valid 37 ⟨7, 380796, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380797. -/
noncomputable def group7Mask380797 : List PatternKey := [⟨7, 380797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380797, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380797_valid : ∀ k ∈ group7Mask380797, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380797 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45812. -/
noncomputable def v45812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 0 ⟨7, 380797, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45813. -/
noncomputable def v45813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 1 ⟨7, 380797, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45814. -/
noncomputable def v45814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 2 ⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45815. -/
noncomputable def v45815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 3 ⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45816. -/
noncomputable def v45816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 4 ⟨7, 380797, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45817. -/
noncomputable def v45817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 5 ⟨7, 380797, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45818. -/
noncomputable def v45818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 6 ⟨7, 380797, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45819. -/
noncomputable def v45819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 7 ⟨7, 380797, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45820. -/
noncomputable def v45820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 8 ⟨7, 380797, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45821. -/
noncomputable def v45821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 9 ⟨7, 380797, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45822. -/
noncomputable def v45822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 10 ⟨7, 380797, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45823. -/
noncomputable def v45823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 11 ⟨7, 380797, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45824. -/
noncomputable def v45824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 12 ⟨7, 380797, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45825. -/
noncomputable def v45825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 13 ⟨7, 380797, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45826. -/
noncomputable def v45826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 14 ⟨7, 380797, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45827. -/
noncomputable def v45827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 15 ⟨7, 380797, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45828. -/
noncomputable def v45828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 16 ⟨7, 380797, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45829. -/
noncomputable def v45829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 17 ⟨7, 380797, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45830. -/
noncomputable def v45830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 18 ⟨7, 380797, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45831. -/
noncomputable def v45831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 19 ⟨7, 380797, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45832. -/
noncomputable def v45832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 20 ⟨7, 380797, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45833. -/
noncomputable def v45833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 21 ⟨7, 380797, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45834. -/
noncomputable def v45834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 22 ⟨7, 380797, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45835. -/
noncomputable def v45835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 23 ⟨7, 380797, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45836. -/
noncomputable def v45836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 24 ⟨7, 380797, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45837. -/
noncomputable def v45837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 25 ⟨7, 380797, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45838. -/
noncomputable def v45838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 26 ⟨7, 380797, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45839. -/
noncomputable def v45839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 27 ⟨7, 380797, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45840. -/
noncomputable def v45840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 28 ⟨7, 380797, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45841. -/
noncomputable def v45841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 29 ⟨7, 380797, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45842. -/
noncomputable def v45842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 30 ⟨7, 380797, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45843. -/
noncomputable def v45843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 31 ⟨7, 380797, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45844. -/
noncomputable def v45844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 32 ⟨7, 380797, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45845. -/
noncomputable def v45845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 33 ⟨7, 380797, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45846. -/
noncomputable def v45846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 34 ⟨7, 380797, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45847. -/
noncomputable def v45847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 35 ⟨7, 380797, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45848. -/
noncomputable def v45848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 36 ⟨7, 380797, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45849. -/
noncomputable def v45849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 37 ⟨7, 380797, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45850. -/
noncomputable def v45850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 38 ⟨7, 380797, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45851. -/
noncomputable def v45851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 39 ⟨7, 380797, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45852. -/
noncomputable def v45852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 40 ⟨7, 380797, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45853. -/
noncomputable def v45853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 41 ⟨7, 380797, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45854. -/
noncomputable def v45854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 42 ⟨7, 380797, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45855. -/
noncomputable def v45855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 43 ⟨7, 380797, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45856. -/
noncomputable def v45856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 44 ⟨7, 380797, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45857. -/
noncomputable def v45857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 45 ⟨7, 380797, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45858. -/
noncomputable def v45858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 46 ⟨7, 380797, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45859. -/
noncomputable def v45859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 47 ⟨7, 380797, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45860. -/
noncomputable def v45860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 48 ⟨7, 380797, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45861. -/
noncomputable def v45861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 49 ⟨7, 380797, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45862. -/
noncomputable def v45862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 50 ⟨7, 380797, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45863. -/
noncomputable def v45863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 51 ⟨7, 380797, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45864. -/
noncomputable def v45864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 52 ⟨7, 380797, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45865. -/
noncomputable def v45865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 53 ⟨7, 380797, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45866. -/
noncomputable def v45866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 54 ⟨7, 380797, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45867. -/
noncomputable def v45867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 55 ⟨7, 380797, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45868. -/
noncomputable def v45868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 56 ⟨7, 380797, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45869. -/
noncomputable def v45869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 57 ⟨7, 380797, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45870. -/
noncomputable def v45870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 58 ⟨7, 380797, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45871. -/
noncomputable def v45871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 59 ⟨7, 380797, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45872. -/
noncomputable def v45872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 60 ⟨7, 380797, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45873. -/
noncomputable def v45873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 61 ⟨7, 380797, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45874. -/
noncomputable def v45874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 62 ⟨7, 380797, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45875. -/
noncomputable def v45875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 63 ⟨7, 380797, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45876. -/
noncomputable def v45876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 64 ⟨7, 380797, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45877. -/
noncomputable def v45877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 65 ⟨7, 380797, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45878. -/
noncomputable def v45878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 66 ⟨7, 380797, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45879. -/
noncomputable def v45879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 67 ⟨7, 380797, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45880. -/
noncomputable def v45880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 68 ⟨7, 380797, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45881. -/
noncomputable def v45881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 69 ⟨7, 380797, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45882. -/
noncomputable def v45882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 70 ⟨7, 380797, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45883. -/
noncomputable def v45883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380797 group7_380797_valid 71 ⟨7, 380797, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380798. -/
noncomputable def group7Mask380798 : List PatternKey := [⟨7, 380798, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380798, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380798_valid : ∀ k ∈ group7Mask380798, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380798 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45884. -/
noncomputable def v45884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 0 ⟨7, 380798, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45885. -/
noncomputable def v45885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 1 ⟨7, 380798, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45886. -/
noncomputable def v45886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 2 ⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45887. -/
noncomputable def v45887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 3 ⟨7, 380798, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45888. -/
noncomputable def v45888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 4 ⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45889. -/
noncomputable def v45889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 5 ⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45890. -/
noncomputable def v45890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 6 ⟨7, 380798, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45891. -/
noncomputable def v45891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 7 ⟨7, 380798, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45892. -/
noncomputable def v45892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 8 ⟨7, 380798, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45893. -/
noncomputable def v45893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 9 ⟨7, 380798, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45894. -/
noncomputable def v45894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 10 ⟨7, 380798, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45895. -/
noncomputable def v45895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 11 ⟨7, 380798, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45896. -/
noncomputable def v45896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 12 ⟨7, 380798, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45897. -/
noncomputable def v45897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 13 ⟨7, 380798, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45898. -/
noncomputable def v45898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 14 ⟨7, 380798, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45899. -/
noncomputable def v45899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 15 ⟨7, 380798, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45900. -/
noncomputable def v45900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 16 ⟨7, 380798, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45901. -/
noncomputable def v45901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 17 ⟨7, 380798, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45902. -/
noncomputable def v45902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 18 ⟨7, 380798, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45903. -/
noncomputable def v45903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 19 ⟨7, 380798, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45904. -/
noncomputable def v45904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 20 ⟨7, 380798, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45905. -/
noncomputable def v45905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 21 ⟨7, 380798, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45906. -/
noncomputable def v45906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 22 ⟨7, 380798, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45907. -/
noncomputable def v45907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 23 ⟨7, 380798, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45908. -/
noncomputable def v45908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 24 ⟨7, 380798, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45909. -/
noncomputable def v45909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 25 ⟨7, 380798, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45910. -/
noncomputable def v45910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 26 ⟨7, 380798, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45911. -/
noncomputable def v45911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 27 ⟨7, 380798, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45912. -/
noncomputable def v45912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 28 ⟨7, 380798, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45913. -/
noncomputable def v45913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 29 ⟨7, 380798, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45914. -/
noncomputable def v45914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 30 ⟨7, 380798, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45915. -/
noncomputable def v45915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 31 ⟨7, 380798, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45916. -/
noncomputable def v45916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 32 ⟨7, 380798, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45917. -/
noncomputable def v45917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 33 ⟨7, 380798, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45918. -/
noncomputable def v45918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 34 ⟨7, 380798, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45919. -/
noncomputable def v45919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 35 ⟨7, 380798, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45920. -/
noncomputable def v45920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 36 ⟨7, 380798, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45921. -/
noncomputable def v45921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 37 ⟨7, 380798, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45922. -/
noncomputable def v45922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 38 ⟨7, 380798, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45923. -/
noncomputable def v45923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 39 ⟨7, 380798, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45924. -/
noncomputable def v45924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 40 ⟨7, 380798, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45925. -/
noncomputable def v45925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 41 ⟨7, 380798, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45926. -/
noncomputable def v45926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 42 ⟨7, 380798, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45927. -/
noncomputable def v45927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 43 ⟨7, 380798, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45928. -/
noncomputable def v45928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 44 ⟨7, 380798, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45929. -/
noncomputable def v45929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 45 ⟨7, 380798, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45930. -/
noncomputable def v45930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 46 ⟨7, 380798, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45931. -/
noncomputable def v45931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 47 ⟨7, 380798, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45932. -/
noncomputable def v45932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 48 ⟨7, 380798, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45933. -/
noncomputable def v45933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 49 ⟨7, 380798, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45934. -/
noncomputable def v45934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 50 ⟨7, 380798, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45935. -/
noncomputable def v45935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 51 ⟨7, 380798, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45936. -/
noncomputable def v45936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 52 ⟨7, 380798, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45937. -/
noncomputable def v45937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 53 ⟨7, 380798, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45938. -/
noncomputable def v45938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 54 ⟨7, 380798, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45939. -/
noncomputable def v45939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 55 ⟨7, 380798, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45940. -/
noncomputable def v45940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 56 ⟨7, 380798, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45941. -/
noncomputable def v45941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 57 ⟨7, 380798, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45942. -/
noncomputable def v45942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 58 ⟨7, 380798, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45943. -/
noncomputable def v45943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 59 ⟨7, 380798, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45944. -/
noncomputable def v45944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 60 ⟨7, 380798, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45945. -/
noncomputable def v45945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 61 ⟨7, 380798, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45946. -/
noncomputable def v45946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 62 ⟨7, 380798, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45947. -/
noncomputable def v45947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 63 ⟨7, 380798, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45948. -/
noncomputable def v45948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 64 ⟨7, 380798, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45949. -/
noncomputable def v45949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 65 ⟨7, 380798, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45950. -/
noncomputable def v45950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 66 ⟨7, 380798, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45951. -/
noncomputable def v45951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 67 ⟨7, 380798, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45952. -/
noncomputable def v45952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 68 ⟨7, 380798, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45953. -/
noncomputable def v45953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 69 ⟨7, 380798, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45954. -/
noncomputable def v45954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 70 ⟨7, 380798, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45955. -/
noncomputable def v45955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380798 group7_380798_valid 71 ⟨7, 380798, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380799. -/
noncomputable def group7Mask380799 : List PatternKey := [⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380799, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380799, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380799_valid : ∀ k ∈ group7Mask380799, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380799 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 45956. -/
noncomputable def v45956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 0 ⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45957. -/
noncomputable def v45957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 1 ⟨7, 380799, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45958. -/
noncomputable def v45958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 2 ⟨7, 380799, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45959. -/
noncomputable def v45959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 3 ⟨7, 380799, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45960. -/
noncomputable def v45960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 4 ⟨7, 380799, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45961. -/
noncomputable def v45961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 5 ⟨7, 380799, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45962. -/
noncomputable def v45962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 6 ⟨7, 380799, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45963. -/
noncomputable def v45963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 7 ⟨7, 380799, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45964. -/
noncomputable def v45964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 8 ⟨7, 380799, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45965. -/
noncomputable def v45965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 9 ⟨7, 380799, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45966. -/
noncomputable def v45966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 10 ⟨7, 380799, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45967. -/
noncomputable def v45967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 11 ⟨7, 380799, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45968. -/
noncomputable def v45968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 12 ⟨7, 380799, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45969. -/
noncomputable def v45969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 13 ⟨7, 380799, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45970. -/
noncomputable def v45970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 14 ⟨7, 380799, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45971. -/
noncomputable def v45971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 15 ⟨7, 380799, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45972. -/
noncomputable def v45972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 16 ⟨7, 380799, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45973. -/
noncomputable def v45973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 17 ⟨7, 380799, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45974. -/
noncomputable def v45974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 18 ⟨7, 380799, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45975. -/
noncomputable def v45975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 19 ⟨7, 380799, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45976. -/
noncomputable def v45976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 20 ⟨7, 380799, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45977. -/
noncomputable def v45977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 21 ⟨7, 380799, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45978. -/
noncomputable def v45978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 22 ⟨7, 380799, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45979. -/
noncomputable def v45979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 23 ⟨7, 380799, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45980. -/
noncomputable def v45980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 24 ⟨7, 380799, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45981. -/
noncomputable def v45981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 25 ⟨7, 380799, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45982. -/
noncomputable def v45982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 26 ⟨7, 380799, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45983. -/
noncomputable def v45983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 27 ⟨7, 380799, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45984. -/
noncomputable def v45984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 28 ⟨7, 380799, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45985. -/
noncomputable def v45985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 29 ⟨7, 380799, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45986. -/
noncomputable def v45986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 30 ⟨7, 380799, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45987. -/
noncomputable def v45987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 31 ⟨7, 380799, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45988. -/
noncomputable def v45988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 32 ⟨7, 380799, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45989. -/
noncomputable def v45989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 33 ⟨7, 380799, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45990. -/
noncomputable def v45990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 34 ⟨7, 380799, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45991. -/
noncomputable def v45991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 35 ⟨7, 380799, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45992. -/
noncomputable def v45992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 36 ⟨7, 380799, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45993. -/
noncomputable def v45993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 37 ⟨7, 380799, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45994. -/
noncomputable def v45994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 38 ⟨7, 380799, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45995. -/
noncomputable def v45995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 39 ⟨7, 380799, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45996. -/
noncomputable def v45996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 40 ⟨7, 380799, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45997. -/
noncomputable def v45997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 41 ⟨7, 380799, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45998. -/
noncomputable def v45998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 42 ⟨7, 380799, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 45999. -/
noncomputable def v45999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 43 ⟨7, 380799, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46000. -/
noncomputable def v46000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 44 ⟨7, 380799, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46001. -/
noncomputable def v46001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 45 ⟨7, 380799, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46002. -/
noncomputable def v46002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 46 ⟨7, 380799, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46003. -/
noncomputable def v46003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 47 ⟨7, 380799, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46004. -/
noncomputable def v46004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 48 ⟨7, 380799, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46005. -/
noncomputable def v46005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 49 ⟨7, 380799, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46006. -/
noncomputable def v46006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 50 ⟨7, 380799, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46007. -/
noncomputable def v46007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 51 ⟨7, 380799, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46008. -/
noncomputable def v46008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 52 ⟨7, 380799, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46009. -/
noncomputable def v46009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 53 ⟨7, 380799, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46010. -/
noncomputable def v46010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 54 ⟨7, 380799, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46011. -/
noncomputable def v46011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 55 ⟨7, 380799, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46012. -/
noncomputable def v46012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 56 ⟨7, 380799, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46013. -/
noncomputable def v46013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 57 ⟨7, 380799, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46014. -/
noncomputable def v46014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 58 ⟨7, 380799, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46015. -/
noncomputable def v46015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 59 ⟨7, 380799, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46016. -/
noncomputable def v46016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 60 ⟨7, 380799, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46017. -/
noncomputable def v46017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 61 ⟨7, 380799, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46018. -/
noncomputable def v46018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 62 ⟨7, 380799, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46019. -/
noncomputable def v46019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 63 ⟨7, 380799, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46020. -/
noncomputable def v46020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 64 ⟨7, 380799, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46021. -/
noncomputable def v46021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 65 ⟨7, 380799, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46022. -/
noncomputable def v46022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 66 ⟨7, 380799, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46023. -/
noncomputable def v46023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 67 ⟨7, 380799, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46024. -/
noncomputable def v46024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 68 ⟨7, 380799, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46025. -/
noncomputable def v46025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 69 ⟨7, 380799, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46026. -/
noncomputable def v46026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 70 ⟨7, 380799, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46027. -/
noncomputable def v46027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 71 ⟨7, 380799, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46028. -/
noncomputable def v46028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 72 ⟨7, 380799, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46029. -/
noncomputable def v46029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 73 ⟨7, 380799, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46030. -/
noncomputable def v46030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 74 ⟨7, 380799, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46031. -/
noncomputable def v46031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 75 ⟨7, 380799, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46032. -/
noncomputable def v46032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 76 ⟨7, 380799, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46033. -/
noncomputable def v46033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 77 ⟨7, 380799, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46034. -/
noncomputable def v46034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 78 ⟨7, 380799, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46035. -/
noncomputable def v46035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 79 ⟨7, 380799, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46036. -/
noncomputable def v46036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 80 ⟨7, 380799, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46037. -/
noncomputable def v46037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 81 ⟨7, 380799, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46038. -/
noncomputable def v46038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 82 ⟨7, 380799, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46039. -/
noncomputable def v46039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380799 group7_380799_valid 83 ⟨7, 380799, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380863. -/
noncomputable def group7Mask380863 : List PatternKey := [⟨7, 380863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 8, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380863, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380863_valid : ∀ k ∈ group7Mask380863, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380863 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46040. -/
noncomputable def v46040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 0 ⟨7, 380863, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46041. -/
noncomputable def v46041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 1 ⟨7, 380863, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46042. -/
noncomputable def v46042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 2 ⟨7, 380863, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46043. -/
noncomputable def v46043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 3 ⟨7, 380863, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46044. -/
noncomputable def v46044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 4 ⟨7, 380863, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46045. -/
noncomputable def v46045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 5 ⟨7, 380863, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46046. -/
noncomputable def v46046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 6 ⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46047. -/
noncomputable def v46047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 7 ⟨7, 380863, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46048. -/
noncomputable def v46048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 8 ⟨7, 380863, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46049. -/
noncomputable def v46049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 9 ⟨7, 380863, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46050. -/
noncomputable def v46050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 10 ⟨7, 380863, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46051. -/
noncomputable def v46051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 11 ⟨7, 380863, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46052. -/
noncomputable def v46052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 12 ⟨7, 380863, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46053. -/
noncomputable def v46053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 13 ⟨7, 380863, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46054. -/
noncomputable def v46054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 14 ⟨7, 380863, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46055. -/
noncomputable def v46055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 15 ⟨7, 380863, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46056. -/
noncomputable def v46056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 16 ⟨7, 380863, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46057. -/
noncomputable def v46057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 17 ⟨7, 380863, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46058. -/
noncomputable def v46058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 18 ⟨7, 380863, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46059. -/
noncomputable def v46059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 19 ⟨7, 380863, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46060. -/
noncomputable def v46060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 20 ⟨7, 380863, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46061. -/
noncomputable def v46061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 21 ⟨7, 380863, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46062. -/
noncomputable def v46062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 22 ⟨7, 380863, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46063. -/
noncomputable def v46063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 23 ⟨7, 380863, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46064. -/
noncomputable def v46064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 24 ⟨7, 380863, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46065. -/
noncomputable def v46065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 25 ⟨7, 380863, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46066. -/
noncomputable def v46066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 26 ⟨7, 380863, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46067. -/
noncomputable def v46067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 27 ⟨7, 380863, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46068. -/
noncomputable def v46068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 28 ⟨7, 380863, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46069. -/
noncomputable def v46069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 29 ⟨7, 380863, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46070. -/
noncomputable def v46070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 30 ⟨7, 380863, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46071. -/
noncomputable def v46071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 31 ⟨7, 380863, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46072. -/
noncomputable def v46072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 32 ⟨7, 380863, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46073. -/
noncomputable def v46073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 33 ⟨7, 380863, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46074. -/
noncomputable def v46074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 34 ⟨7, 380863, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46075. -/
noncomputable def v46075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 35 ⟨7, 380863, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46076. -/
noncomputable def v46076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 36 ⟨7, 380863, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46077. -/
noncomputable def v46077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 37 ⟨7, 380863, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46078. -/
noncomputable def v46078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 38 ⟨7, 380863, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46079. -/
noncomputable def v46079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 39 ⟨7, 380863, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46080. -/
noncomputable def v46080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 40 ⟨7, 380863, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46081. -/
noncomputable def v46081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 41 ⟨7, 380863, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46082. -/
noncomputable def v46082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 42 ⟨7, 380863, 8, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46083. -/
noncomputable def v46083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 43 ⟨7, 380863, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46084. -/
noncomputable def v46084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 44 ⟨7, 380863, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46085. -/
noncomputable def v46085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 45 ⟨7, 380863, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46086. -/
noncomputable def v46086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 46 ⟨7, 380863, 10, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46087. -/
noncomputable def v46087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 47 ⟨7, 380863, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46088. -/
noncomputable def v46088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 48 ⟨7, 380863, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46089. -/
noncomputable def v46089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380863 group7_380863_valid 49 ⟨7, 380863, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380926. -/
noncomputable def group7Mask380926 : List PatternKey := [⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380926_valid : ∀ k ∈ group7Mask380926, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380926 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46090. -/
noncomputable def v46090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 0 ⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46091. -/
noncomputable def v46091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 1 ⟨7, 380926, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46092. -/
noncomputable def v46092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 2 ⟨7, 380926, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46093. -/
noncomputable def v46093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 3 ⟨7, 380926, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46094. -/
noncomputable def v46094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 4 ⟨7, 380926, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46095. -/
noncomputable def v46095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 5 ⟨7, 380926, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46096. -/
noncomputable def v46096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 6 ⟨7, 380926, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46097. -/
noncomputable def v46097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 7 ⟨7, 380926, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46098. -/
noncomputable def v46098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 8 ⟨7, 380926, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46099. -/
noncomputable def v46099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 9 ⟨7, 380926, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46100. -/
noncomputable def v46100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 10 ⟨7, 380926, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46101. -/
noncomputable def v46101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 11 ⟨7, 380926, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46102. -/
noncomputable def v46102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 12 ⟨7, 380926, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46103. -/
noncomputable def v46103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 13 ⟨7, 380926, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46104. -/
noncomputable def v46104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 14 ⟨7, 380926, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46105. -/
noncomputable def v46105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 15 ⟨7, 380926, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46106. -/
noncomputable def v46106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 16 ⟨7, 380926, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46107. -/
noncomputable def v46107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 17 ⟨7, 380926, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46108. -/
noncomputable def v46108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 18 ⟨7, 380926, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46109. -/
noncomputable def v46109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 19 ⟨7, 380926, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46110. -/
noncomputable def v46110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 20 ⟨7, 380926, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46111. -/
noncomputable def v46111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 21 ⟨7, 380926, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46112. -/
noncomputable def v46112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 22 ⟨7, 380926, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46113. -/
noncomputable def v46113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 23 ⟨7, 380926, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46114. -/
noncomputable def v46114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 24 ⟨7, 380926, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46115. -/
noncomputable def v46115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 25 ⟨7, 380926, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46116. -/
noncomputable def v46116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 26 ⟨7, 380926, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46117. -/
noncomputable def v46117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 27 ⟨7, 380926, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46118. -/
noncomputable def v46118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 28 ⟨7, 380926, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46119. -/
noncomputable def v46119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 29 ⟨7, 380926, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46120. -/
noncomputable def v46120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 30 ⟨7, 380926, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46121. -/
noncomputable def v46121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 31 ⟨7, 380926, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46122. -/
noncomputable def v46122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 32 ⟨7, 380926, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46123. -/
noncomputable def v46123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 33 ⟨7, 380926, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46124. -/
noncomputable def v46124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 34 ⟨7, 380926, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46125. -/
noncomputable def v46125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 35 ⟨7, 380926, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46126. -/
noncomputable def v46126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 36 ⟨7, 380926, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46127. -/
noncomputable def v46127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 37 ⟨7, 380926, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46128. -/
noncomputable def v46128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 38 ⟨7, 380926, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46129. -/
noncomputable def v46129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 39 ⟨7, 380926, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46130. -/
noncomputable def v46130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 40 ⟨7, 380926, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46131. -/
noncomputable def v46131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 41 ⟨7, 380926, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46132. -/
noncomputable def v46132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 42 ⟨7, 380926, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46133. -/
noncomputable def v46133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 43 ⟨7, 380926, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46134. -/
noncomputable def v46134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 44 ⟨7, 380926, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46135. -/
noncomputable def v46135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 45 ⟨7, 380926, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46136. -/
noncomputable def v46136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 46 ⟨7, 380926, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46137. -/
noncomputable def v46137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 47 ⟨7, 380926, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46138. -/
noncomputable def v46138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 48 ⟨7, 380926, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46139. -/
noncomputable def v46139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380926 group7_380926_valid 49 ⟨7, 380926, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 380927. -/
noncomputable def group7Mask380927 : List PatternKey := [⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 380927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    380927, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_380927_valid : ∀ k ∈ group7Mask380927, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (380927 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 46140. -/
noncomputable def v46140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 0 ⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46141. -/
noncomputable def v46141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 1 ⟨7, 380927, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46142. -/
noncomputable def v46142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 2 ⟨7, 380927, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46143. -/
noncomputable def v46143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 3 ⟨7, 380927, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46144. -/
noncomputable def v46144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 4 ⟨7, 380927, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46145. -/
noncomputable def v46145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 5 ⟨7, 380927, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46146. -/
noncomputable def v46146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 6 ⟨7, 380927, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46147. -/
noncomputable def v46147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 7 ⟨7, 380927, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46148. -/
noncomputable def v46148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 8 ⟨7, 380927, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46149. -/
noncomputable def v46149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 9 ⟨7, 380927, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46150. -/
noncomputable def v46150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 10 ⟨7, 380927, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46151. -/
noncomputable def v46151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 11 ⟨7, 380927, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46152. -/
noncomputable def v46152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 12 ⟨7, 380927, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46153. -/
noncomputable def v46153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 13 ⟨7, 380927, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46154. -/
noncomputable def v46154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 14 ⟨7, 380927, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46155. -/
noncomputable def v46155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 15 ⟨7, 380927, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46156. -/
noncomputable def v46156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 16 ⟨7, 380927, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46157. -/
noncomputable def v46157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 17 ⟨7, 380927, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46158. -/
noncomputable def v46158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 18 ⟨7, 380927, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46159. -/
noncomputable def v46159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 19 ⟨7, 380927, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46160. -/
noncomputable def v46160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 20 ⟨7, 380927, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46161. -/
noncomputable def v46161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 21 ⟨7, 380927, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46162. -/
noncomputable def v46162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 22 ⟨7, 380927, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46163. -/
noncomputable def v46163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 23 ⟨7, 380927, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46164. -/
noncomputable def v46164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 24 ⟨7, 380927, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46165. -/
noncomputable def v46165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 25 ⟨7, 380927, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46166. -/
noncomputable def v46166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 26 ⟨7, 380927, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46167. -/
noncomputable def v46167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 27 ⟨7, 380927, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46168. -/
noncomputable def v46168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 28 ⟨7, 380927, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46169. -/
noncomputable def v46169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 29 ⟨7, 380927, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46170. -/
noncomputable def v46170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 30 ⟨7, 380927, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46171. -/
noncomputable def v46171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 31 ⟨7, 380927, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46172. -/
noncomputable def v46172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 32 ⟨7, 380927, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46173. -/
noncomputable def v46173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 33 ⟨7, 380927, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46174. -/
noncomputable def v46174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 34 ⟨7, 380927, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46175. -/
noncomputable def v46175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 35 ⟨7, 380927, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46176. -/
noncomputable def v46176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 36 ⟨7, 380927, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46177. -/
noncomputable def v46177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 37 ⟨7, 380927, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46178. -/
noncomputable def v46178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 38 ⟨7, 380927, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46179. -/
noncomputable def v46179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 39 ⟨7, 380927, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46180. -/
noncomputable def v46180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 40 ⟨7, 380927, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46181. -/
noncomputable def v46181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 41 ⟨7, 380927, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46182. -/
noncomputable def v46182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 42 ⟨7, 380927, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46183. -/
noncomputable def v46183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 43 ⟨7, 380927, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46184. -/
noncomputable def v46184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 44 ⟨7, 380927, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46185. -/
noncomputable def v46185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 45 ⟨7, 380927, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46186. -/
noncomputable def v46186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 46 ⟨7, 380927, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46187. -/
noncomputable def v46187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 47 ⟨7, 380927, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46188. -/
noncomputable def v46188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 48 ⟨7, 380927, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46189. -/
noncomputable def v46189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 49 ⟨7, 380927, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46190. -/
noncomputable def v46190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 50 ⟨7, 380927, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46191. -/
noncomputable def v46191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 51 ⟨7, 380927, 11, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46192. -/
noncomputable def v46192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 52 ⟨7, 380927, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46193. -/
noncomputable def v46193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 53 ⟨7, 380927, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46194. -/
noncomputable def v46194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 54 ⟨7, 380927, 14, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46195. -/
noncomputable def v46195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 55 ⟨7, 380927, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46196. -/
noncomputable def v46196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 56 ⟨7, 380927, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46197. -/
noncomputable def v46197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 57 ⟨7, 380927, 15, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 46198. -/
noncomputable def v46198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask380927 group7_380927_valid 58 ⟨7, 380927, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
