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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536

/-! Certify the serialized canonical keys of the patterns used in the replay. -/


@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The verified pattern and serialization equality for canonical key entry 28533. -/
noncomputable def v28533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 0 ⟨7, 44474, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28534. -/
noncomputable def v28534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 1 ⟨7, 44474, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28535. -/
noncomputable def v28535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 2 ⟨7, 44474, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28536. -/
noncomputable def v28536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 3 ⟨7, 44474, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28537. -/
noncomputable def v28537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 4 ⟨7, 44474, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28538. -/
noncomputable def v28538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 5 ⟨7, 44474, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28539. -/
noncomputable def v28539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 6 ⟨7, 44474, 1, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28540. -/
noncomputable def v28540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 7 ⟨7, 44474, 1, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28541. -/
noncomputable def v28541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 8 ⟨7, 44474, 1, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28542. -/
noncomputable def v28542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 9 ⟨7, 44474, 1, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28543. -/
noncomputable def v28543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 10 ⟨7, 44474, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28544. -/
noncomputable def v28544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 11 ⟨7, 44474, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28545. -/
noncomputable def v28545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 12 ⟨7, 44474, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28546. -/
noncomputable def v28546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 13 ⟨7, 44474, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28547. -/
noncomputable def v28547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 14 ⟨7, 44474, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28548. -/
noncomputable def v28548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 15 ⟨7, 44474, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28549. -/
noncomputable def v28549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 16 ⟨7, 44474, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28550. -/
noncomputable def v28550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 17 ⟨7, 44474, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28551. -/
noncomputable def v28551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 18 ⟨7, 44474, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28552. -/
noncomputable def v28552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 19 ⟨7, 44474, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28553. -/
noncomputable def v28553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 20 ⟨7, 44474, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28554. -/
noncomputable def v28554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 21 ⟨7, 44474, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28555. -/
noncomputable def v28555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 22 ⟨7, 44474, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28556. -/
noncomputable def v28556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 23 ⟨7, 44474, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28557. -/
noncomputable def v28557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 24 ⟨7, 44474, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28558. -/
noncomputable def v28558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 25 ⟨7, 44474, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28559. -/
noncomputable def v28559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 26 ⟨7, 44474, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28560. -/
noncomputable def v28560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 27 ⟨7, 44474, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28561. -/
noncomputable def v28561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 28 ⟨7, 44474, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28562. -/
noncomputable def v28562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 29 ⟨7, 44474, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28563. -/
noncomputable def v28563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 30 ⟨7, 44474, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28564. -/
noncomputable def v28564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 31 ⟨7, 44474, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28565. -/
noncomputable def v28565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 32 ⟨7, 44474, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28566. -/
noncomputable def v28566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 33 ⟨7, 44474, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28567. -/
noncomputable def v28567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 34 ⟨7, 44474, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28568. -/
noncomputable def v28568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 35 ⟨7, 44474, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28569. -/
noncomputable def v28569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 36 ⟨7, 44474, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28570. -/
noncomputable def v28570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 37 ⟨7, 44474, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28571. -/
noncomputable def v28571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 38 ⟨7, 44474, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28572. -/
noncomputable def v28572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 39 ⟨7, 44474, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28573. -/
noncomputable def v28573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 40 ⟨7, 44474, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28574. -/
noncomputable def v28574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 41 ⟨7, 44474, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28575. -/
noncomputable def v28575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 42 ⟨7, 44474, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28576. -/
noncomputable def v28576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 43 ⟨7, 44474, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28577. -/
noncomputable def v28577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 44 ⟨7, 44474, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28578. -/
noncomputable def v28578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 45 ⟨7, 44474, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28579. -/
noncomputable def v28579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 46 ⟨7, 44474, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28580. -/
noncomputable def v28580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 47 ⟨7, 44474, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28581. -/
noncomputable def v28581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 48 ⟨7, 44474, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28582. -/
noncomputable def v28582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 49 ⟨7, 44474, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28583. -/
noncomputable def v28583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 50 ⟨7, 44474, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28584. -/
noncomputable def v28584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 51 ⟨7, 44474, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28585. -/
noncomputable def v28585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 52 ⟨7, 44474, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28586. -/
noncomputable def v28586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 53 ⟨7, 44474, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28587. -/
noncomputable def v28587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474
    EN.Certificate.ReplayTargetKeys.Mask0044474.keys44474_valid 54 ⟨7, 44474, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44475. -/
noncomputable def group7Mask44475 : List PatternKey := [⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 1, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 1, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44475, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44475, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44475_valid : ∀ k ∈ group7Mask44475, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44475 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28588. -/
noncomputable def v28588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 0 ⟨7, 44475, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28589. -/
noncomputable def v28589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 1 ⟨7, 44475, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28590. -/
noncomputable def v28590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 2 ⟨7, 44475, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28591. -/
noncomputable def v28591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 3 ⟨7, 44475, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28592. -/
noncomputable def v28592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 4 ⟨7, 44475, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28593. -/
noncomputable def v28593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 5 ⟨7, 44475, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28594. -/
noncomputable def v28594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 6 ⟨7, 44475, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28595. -/
noncomputable def v28595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 7 ⟨7, 44475, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28596. -/
noncomputable def v28596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 8 ⟨7, 44475, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28597. -/
noncomputable def v28597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 9 ⟨7, 44475, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28598. -/
noncomputable def v28598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 10 ⟨7, 44475, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28599. -/
noncomputable def v28599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 11 ⟨7, 44475, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28600. -/
noncomputable def v28600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 12 ⟨7, 44475, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28601. -/
noncomputable def v28601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 13 ⟨7, 44475, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28602. -/
noncomputable def v28602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 14 ⟨7, 44475, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28603. -/
noncomputable def v28603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 15 ⟨7, 44475, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28604. -/
noncomputable def v28604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 16 ⟨7, 44475, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28605. -/
noncomputable def v28605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 17 ⟨7, 44475, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28606. -/
noncomputable def v28606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 18 ⟨7, 44475, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28607. -/
noncomputable def v28607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 19 ⟨7, 44475, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28608. -/
noncomputable def v28608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 20 ⟨7, 44475, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28609. -/
noncomputable def v28609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 21 ⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28610. -/
noncomputable def v28610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 22 ⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28611. -/
noncomputable def v28611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 23 ⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28612. -/
noncomputable def v28612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 24 ⟨7, 44475, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28613. -/
noncomputable def v28613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 25 ⟨7, 44475, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28614. -/
noncomputable def v28614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 26 ⟨7, 44475, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28615. -/
noncomputable def v28615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 27 ⟨7, 44475, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28616. -/
noncomputable def v28616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 28 ⟨7, 44475, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28617. -/
noncomputable def v28617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 29 ⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28618. -/
noncomputable def v28618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 30 ⟨7, 44475, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28619. -/
noncomputable def v28619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 31 ⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28620. -/
noncomputable def v28620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 32 ⟨7, 44475, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28621. -/
noncomputable def v28621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 33 ⟨7, 44475, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28622. -/
noncomputable def v28622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 34 ⟨7, 44475, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28623. -/
noncomputable def v28623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 35 ⟨7, 44475, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28624. -/
noncomputable def v28624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 36 ⟨7, 44475, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28625. -/
noncomputable def v28625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 37 ⟨7, 44475, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28626. -/
noncomputable def v28626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 38 ⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28627. -/
noncomputable def v28627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 39 ⟨7, 44475, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28628. -/
noncomputable def v28628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 40 ⟨7, 44475, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28629. -/
noncomputable def v28629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 41 ⟨7, 44475, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28630. -/
noncomputable def v28630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 42 ⟨7, 44475, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28631. -/
noncomputable def v28631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 43 ⟨7, 44475, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28632. -/
noncomputable def v28632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 44 ⟨7, 44475, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28633. -/
noncomputable def v28633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 45 ⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28634. -/
noncomputable def v28634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 46 ⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28635. -/
noncomputable def v28635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 47 ⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28636. -/
noncomputable def v28636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 48 ⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28637. -/
noncomputable def v28637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 49 ⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28638. -/
noncomputable def v28638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 50 ⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28639. -/
noncomputable def v28639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 51 ⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28640. -/
noncomputable def v28640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 52 ⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28641. -/
noncomputable def v28641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 53 ⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28642. -/
noncomputable def v28642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 54 ⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28643. -/
noncomputable def v28643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 55 ⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28644. -/
noncomputable def v28644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 56 ⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28645. -/
noncomputable def v28645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 57 ⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28646. -/
noncomputable def v28646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 58 ⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28647. -/
noncomputable def v28647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 59 ⟨7, 44475, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28648. -/
noncomputable def v28648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 60 ⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28649. -/
noncomputable def v28649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 61 ⟨7, 44475, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28650. -/
noncomputable def v28650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 62 ⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28651. -/
noncomputable def v28651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 63 ⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28652. -/
noncomputable def v28652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 64 ⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28653. -/
noncomputable def v28653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44475 group7_44475_valid 65 ⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44476. -/
noncomputable def group7Mask44476 : List PatternKey := [⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 2, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476,
    3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476,
    5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44476, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44476_valid : ∀ k ∈ group7Mask44476, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44476 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28654. -/
noncomputable def v28654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 0 ⟨7, 44476, 2, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28655. -/
noncomputable def v28655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 1 ⟨7, 44476, 2, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28656. -/
noncomputable def v28656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 2 ⟨7, 44476, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28657. -/
noncomputable def v28657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 3 ⟨7, 44476, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28658. -/
noncomputable def v28658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 4 ⟨7, 44476, 2, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28659. -/
noncomputable def v28659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 5 ⟨7, 44476, 2, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28660. -/
noncomputable def v28660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 6 ⟨7, 44476, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28661. -/
noncomputable def v28661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 7 ⟨7, 44476, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28662. -/
noncomputable def v28662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 8 ⟨7, 44476, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28663. -/
noncomputable def v28663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 9 ⟨7, 44476, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28664. -/
noncomputable def v28664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 10 ⟨7, 44476, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28665. -/
noncomputable def v28665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 11 ⟨7, 44476, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28666. -/
noncomputable def v28666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 12 ⟨7, 44476, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28667. -/
noncomputable def v28667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 13 ⟨7, 44476, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28668. -/
noncomputable def v28668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 14 ⟨7, 44476, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28669. -/
noncomputable def v28669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 15 ⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28670. -/
noncomputable def v28670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 16 ⟨7, 44476, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28671. -/
noncomputable def v28671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 17 ⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28672. -/
noncomputable def v28672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 18 ⟨7, 44476, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28673. -/
noncomputable def v28673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 19 ⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28674. -/
noncomputable def v28674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 20 ⟨7, 44476, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28675. -/
noncomputable def v28675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 21 ⟨7, 44476, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28676. -/
noncomputable def v28676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 22 ⟨7, 44476, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28677. -/
noncomputable def v28677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 23 ⟨7, 44476, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28678. -/
noncomputable def v28678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 24 ⟨7, 44476, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28679. -/
noncomputable def v28679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 25 ⟨7, 44476, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28680. -/
noncomputable def v28680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 26 ⟨7, 44476, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28681. -/
noncomputable def v28681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 27 ⟨7, 44476, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28682. -/
noncomputable def v28682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 28 ⟨7, 44476, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28683. -/
noncomputable def v28683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 29 ⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28684. -/
noncomputable def v28684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 30 ⟨7, 44476, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28685. -/
noncomputable def v28685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 31 ⟨7, 44476, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28686. -/
noncomputable def v28686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 32 ⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28687. -/
noncomputable def v28687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 33 ⟨7, 44476, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28688. -/
noncomputable def v28688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 34 ⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28689. -/
noncomputable def v28689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 35 ⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28690. -/
noncomputable def v28690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 36 ⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28691. -/
noncomputable def v28691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 37 ⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28692. -/
noncomputable def v28692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 38 ⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28693. -/
noncomputable def v28693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 39 ⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28694. -/
noncomputable def v28694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 40 ⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28695. -/
noncomputable def v28695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 41 ⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28696. -/
noncomputable def v28696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 42 ⟨7, 44476, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28697. -/
noncomputable def v28697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 43 ⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28698. -/
noncomputable def v28698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 44 ⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28699. -/
noncomputable def v28699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 45 ⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28700. -/
noncomputable def v28700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 46 ⟨7, 44476, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28701. -/
noncomputable def v28701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 47 ⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28702. -/
noncomputable def v28702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 48 ⟨7, 44476, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28703. -/
noncomputable def v28703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 49 ⟨7, 44476, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28704. -/
noncomputable def v28704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 50 ⟨7, 44476, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28705. -/
noncomputable def v28705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 51 ⟨7, 44476, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28706. -/
noncomputable def v28706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 52 ⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28707. -/
noncomputable def v28707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 53 ⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28708. -/
noncomputable def v28708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44476 group7_44476_valid 54 ⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44477. -/
noncomputable def group7Mask44477 : List PatternKey := [⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477,
    0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44477_valid : ∀ k ∈ group7Mask44477, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44477 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28709. -/
noncomputable def v28709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 0 ⟨7, 44477, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28710. -/
noncomputable def v28710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 1 ⟨7, 44477, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28711. -/
noncomputable def v28711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 2 ⟨7, 44477, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28712. -/
noncomputable def v28712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 3 ⟨7, 44477, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28713. -/
noncomputable def v28713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 4 ⟨7, 44477, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28714. -/
noncomputable def v28714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 5 ⟨7, 44477, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28715. -/
noncomputable def v28715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 6 ⟨7, 44477, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28716. -/
noncomputable def v28716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 7 ⟨7, 44477, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28717. -/
noncomputable def v28717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 8 ⟨7, 44477, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28718. -/
noncomputable def v28718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 9 ⟨7, 44477, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28719. -/
noncomputable def v28719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 10 ⟨7, 44477, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28720. -/
noncomputable def v28720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 11 ⟨7, 44477, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28721. -/
noncomputable def v28721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 12 ⟨7, 44477, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28722. -/
noncomputable def v28722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 13 ⟨7, 44477, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28723. -/
noncomputable def v28723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 14 ⟨7, 44477, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28724. -/
noncomputable def v28724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 15 ⟨7, 44477, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28725. -/
noncomputable def v28725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 16 ⟨7, 44477, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28726. -/
noncomputable def v28726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 17 ⟨7, 44477, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28727. -/
noncomputable def v28727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 18 ⟨7, 44477, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28728. -/
noncomputable def v28728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 19 ⟨7, 44477, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28729. -/
noncomputable def v28729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 20 ⟨7, 44477, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28730. -/
noncomputable def v28730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 21 ⟨7, 44477, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28731. -/
noncomputable def v28731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 22 ⟨7, 44477, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28732. -/
noncomputable def v28732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 23 ⟨7, 44477, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28733. -/
noncomputable def v28733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 24 ⟨7, 44477, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28734. -/
noncomputable def v28734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 25 ⟨7, 44477, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28735. -/
noncomputable def v28735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 26 ⟨7, 44477, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28736. -/
noncomputable def v28736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 27 ⟨7, 44477, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28737. -/
noncomputable def v28737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 28 ⟨7, 44477, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28738. -/
noncomputable def v28738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 29 ⟨7, 44477, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28739. -/
noncomputable def v28739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 30 ⟨7, 44477, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28740. -/
noncomputable def v28740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 31 ⟨7, 44477, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28741. -/
noncomputable def v28741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 32 ⟨7, 44477, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28742. -/
noncomputable def v28742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 33 ⟨7, 44477, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28743. -/
noncomputable def v28743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 34 ⟨7, 44477, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28744. -/
noncomputable def v28744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 35 ⟨7, 44477, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28745. -/
noncomputable def v28745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 36 ⟨7, 44477, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28746. -/
noncomputable def v28746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 37 ⟨7, 44477, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28747. -/
noncomputable def v28747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 38 ⟨7, 44477, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28748. -/
noncomputable def v28748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 39 ⟨7, 44477, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28749. -/
noncomputable def v28749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 40 ⟨7, 44477, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28750. -/
noncomputable def v28750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 41 ⟨7, 44477, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28751. -/
noncomputable def v28751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 42 ⟨7, 44477, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28752. -/
noncomputable def v28752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 43 ⟨7, 44477, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28753. -/
noncomputable def v28753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 44 ⟨7, 44477, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28754. -/
noncomputable def v28754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 45 ⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28755. -/
noncomputable def v28755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 46 ⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28756. -/
noncomputable def v28756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 47 ⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28757. -/
noncomputable def v28757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 48 ⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28758. -/
noncomputable def v28758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 49 ⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28759. -/
noncomputable def v28759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 50 ⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28760. -/
noncomputable def v28760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 51 ⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28761. -/
noncomputable def v28761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 52 ⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28762. -/
noncomputable def v28762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 53 ⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28763. -/
noncomputable def v28763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 54 ⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28764. -/
noncomputable def v28764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 55 ⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28765. -/
noncomputable def v28765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 56 ⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28766. -/
noncomputable def v28766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 57 ⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28767. -/
noncomputable def v28767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 58 ⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28768. -/
noncomputable def v28768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 59 ⟨7, 44477, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28769. -/
noncomputable def v28769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 60 ⟨7, 44477, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28770. -/
noncomputable def v28770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 61 ⟨7, 44477, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28771. -/
noncomputable def v28771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 62 ⟨7, 44477, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28772. -/
noncomputable def v28772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 63 ⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28773. -/
noncomputable def v28773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 64 ⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28774. -/
noncomputable def v28774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44477 group7_44477_valid 65 ⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44478. -/
noncomputable def group7Mask44478 : List PatternKey := [⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 2, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44478, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44478, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478,
    4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44478, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478,
    5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 8,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44478_valid : ∀ k ∈ group7Mask44478, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44478 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28775. -/
noncomputable def v28775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 0 ⟨7, 44478, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28776. -/
noncomputable def v28776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 1 ⟨7, 44478, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28777. -/
noncomputable def v28777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 2 ⟨7, 44478, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28778. -/
noncomputable def v28778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 3 ⟨7, 44478, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28779. -/
noncomputable def v28779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 4 ⟨7, 44478, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28780. -/
noncomputable def v28780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 5 ⟨7, 44478, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28781. -/
noncomputable def v28781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 6 ⟨7, 44478, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28782. -/
noncomputable def v28782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 7 ⟨7, 44478, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28783. -/
noncomputable def v28783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 8 ⟨7, 44478, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28784. -/
noncomputable def v28784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 9 ⟨7, 44478, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28785. -/
noncomputable def v28785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 10 ⟨7, 44478, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28786. -/
noncomputable def v28786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 11 ⟨7, 44478, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28787. -/
noncomputable def v28787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 12 ⟨7, 44478, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28788. -/
noncomputable def v28788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 13 ⟨7, 44478, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28789. -/
noncomputable def v28789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 14 ⟨7, 44478, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28790. -/
noncomputable def v28790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 15 ⟨7, 44478, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28791. -/
noncomputable def v28791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 16 ⟨7, 44478, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28792. -/
noncomputable def v28792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 17 ⟨7, 44478, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28793. -/
noncomputable def v28793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 18 ⟨7, 44478, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28794. -/
noncomputable def v28794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 19 ⟨7, 44478, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28795. -/
noncomputable def v28795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 20 ⟨7, 44478, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28796. -/
noncomputable def v28796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 21 ⟨7, 44478, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28797. -/
noncomputable def v28797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 22 ⟨7, 44478, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28798. -/
noncomputable def v28798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 23 ⟨7, 44478, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28799. -/
noncomputable def v28799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 24 ⟨7, 44478, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28800. -/
noncomputable def v28800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 25 ⟨7, 44478, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28801. -/
noncomputable def v28801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 26 ⟨7, 44478, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28802. -/
noncomputable def v28802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 27 ⟨7, 44478, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28803. -/
noncomputable def v28803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 28 ⟨7, 44478, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28804. -/
noncomputable def v28804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 29 ⟨7, 44478, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28805. -/
noncomputable def v28805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 30 ⟨7, 44478, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28806. -/
noncomputable def v28806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 31 ⟨7, 44478, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28807. -/
noncomputable def v28807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 32 ⟨7, 44478, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28808. -/
noncomputable def v28808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 33 ⟨7, 44478, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28809. -/
noncomputable def v28809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 34 ⟨7, 44478, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28810. -/
noncomputable def v28810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 35 ⟨7, 44478, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28811. -/
noncomputable def v28811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 36 ⟨7, 44478, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28812. -/
noncomputable def v28812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 37 ⟨7, 44478, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28813. -/
noncomputable def v28813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 38 ⟨7, 44478, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28814. -/
noncomputable def v28814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 39 ⟨7, 44478, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28815. -/
noncomputable def v28815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 40 ⟨7, 44478, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28816. -/
noncomputable def v28816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 41 ⟨7, 44478, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28817. -/
noncomputable def v28817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 42 ⟨7, 44478, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28818. -/
noncomputable def v28818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 43 ⟨7, 44478, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28819. -/
noncomputable def v28819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 44 ⟨7, 44478, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28820. -/
noncomputable def v28820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 45 ⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28821. -/
noncomputable def v28821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 46 ⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28822. -/
noncomputable def v28822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 47 ⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28823. -/
noncomputable def v28823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 48 ⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28824. -/
noncomputable def v28824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 49 ⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28825. -/
noncomputable def v28825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 50 ⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28826. -/
noncomputable def v28826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 51 ⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28827. -/
noncomputable def v28827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 52 ⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28828. -/
noncomputable def v28828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 53 ⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28829. -/
noncomputable def v28829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 54 ⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28830. -/
noncomputable def v28830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 55 ⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28831. -/
noncomputable def v28831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 56 ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28832. -/
noncomputable def v28832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 57 ⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28833. -/
noncomputable def v28833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 58 ⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28834. -/
noncomputable def v28834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 59 ⟨7, 44478, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28835. -/
noncomputable def v28835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 60 ⟨7, 44478, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28836. -/
noncomputable def v28836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 61 ⟨7, 44478, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28837. -/
noncomputable def v28837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 62 ⟨7, 44478, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28838. -/
noncomputable def v28838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 63 ⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28839. -/
noncomputable def v28839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 64 ⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28840. -/
noncomputable def v28840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44478 group7_44478_valid 65 ⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44479. -/
noncomputable def group7Mask44479 : List PatternKey := [⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479,
    0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 8, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 11, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479,
    1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 11,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 1, 15, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44479, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479,
    4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479,
    7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 13,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 8, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44479_valid : ∀ k ∈ group7Mask44479, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44479 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28841. -/
noncomputable def v28841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 0 ⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28842. -/
noncomputable def v28842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 1 ⟨7, 44479, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28843. -/
noncomputable def v28843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 2 ⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28844. -/
noncomputable def v28844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 3 ⟨7, 44479, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28845. -/
noncomputable def v28845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 4 ⟨7, 44479, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28846. -/
noncomputable def v28846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 5 ⟨7, 44479, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28847. -/
noncomputable def v28847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 6 ⟨7, 44479, 0, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28848. -/
noncomputable def v28848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 7 ⟨7, 44479, 0, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28849. -/
noncomputable def v28849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 8 ⟨7, 44479, 0, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28850. -/
noncomputable def v28850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 9 ⟨7, 44479, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28851. -/
noncomputable def v28851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 10 ⟨7, 44479, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28852. -/
noncomputable def v28852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 11 ⟨7, 44479, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28853. -/
noncomputable def v28853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 12 ⟨7, 44479, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28854. -/
noncomputable def v28854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 13 ⟨7, 44479, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28855. -/
noncomputable def v28855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 14 ⟨7, 44479, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28856. -/
noncomputable def v28856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 15 ⟨7, 44479, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28857. -/
noncomputable def v28857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 16 ⟨7, 44479, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28858. -/
noncomputable def v28858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 17 ⟨7, 44479, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28859. -/
noncomputable def v28859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 18 ⟨7, 44479, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28860. -/
noncomputable def v28860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 19 ⟨7, 44479, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28861. -/
noncomputable def v28861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 20 ⟨7, 44479, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28862. -/
noncomputable def v28862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 21 ⟨7, 44479, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28863. -/
noncomputable def v28863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 22 ⟨7, 44479, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28864. -/
noncomputable def v28864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 23 ⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28865. -/
noncomputable def v28865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 24 ⟨7, 44479, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28866. -/
noncomputable def v28866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 25 ⟨7, 44479, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28867. -/
noncomputable def v28867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 26 ⟨7, 44479, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28868. -/
noncomputable def v28868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 27 ⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28869. -/
noncomputable def v28869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 28 ⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28870. -/
noncomputable def v28870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 29 ⟨7, 44479, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28871. -/
noncomputable def v28871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 30 ⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28872. -/
noncomputable def v28872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 31 ⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28873. -/
noncomputable def v28873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 32 ⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28874. -/
noncomputable def v28874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 33 ⟨7, 44479, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28875. -/
noncomputable def v28875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 34 ⟨7, 44479, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28876. -/
noncomputable def v28876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 35 ⟨7, 44479, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28877. -/
noncomputable def v28877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 36 ⟨7, 44479, 3, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28878. -/
noncomputable def v28878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 37 ⟨7, 44479, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28879. -/
noncomputable def v28879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 38 ⟨7, 44479, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28880. -/
noncomputable def v28880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 39 ⟨7, 44479, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28881. -/
noncomputable def v28881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 40 ⟨7, 44479, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28882. -/
noncomputable def v28882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 41 ⟨7, 44479, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28883. -/
noncomputable def v28883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 42 ⟨7, 44479, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28884. -/
noncomputable def v28884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 43 ⟨7, 44479, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28885. -/
noncomputable def v28885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 44 ⟨7, 44479, 4, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28886. -/
noncomputable def v28886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 45 ⟨7, 44479, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28887. -/
noncomputable def v28887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 46 ⟨7, 44479, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28888. -/
noncomputable def v28888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 47 ⟨7, 44479, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28889. -/
noncomputable def v28889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 48 ⟨7, 44479, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28890. -/
noncomputable def v28890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 49 ⟨7, 44479, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28891. -/
noncomputable def v28891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 50 ⟨7, 44479, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28892. -/
noncomputable def v28892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 51 ⟨7, 44479, 5, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28893. -/
noncomputable def v28893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 52 ⟨7, 44479, 5, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28894. -/
noncomputable def v28894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 53 ⟨7, 44479, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28895. -/
noncomputable def v28895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 54 ⟨7, 44479, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28896. -/
noncomputable def v28896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 55 ⟨7, 44479, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28897. -/
noncomputable def v28897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 56 ⟨7, 44479, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28898. -/
noncomputable def v28898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 57 ⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28899. -/
noncomputable def v28899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 58 ⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28900. -/
noncomputable def v28900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 59 ⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28901. -/
noncomputable def v28901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 60 ⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28902. -/
noncomputable def v28902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 61 ⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28903. -/
noncomputable def v28903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 62 ⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28904. -/
noncomputable def v28904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 63 ⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28905. -/
noncomputable def v28905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 64 ⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28906. -/
noncomputable def v28906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 65 ⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28907. -/
noncomputable def v28907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 66 ⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28908. -/
noncomputable def v28908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 67 ⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28909. -/
noncomputable def v28909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 68 ⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28910. -/
noncomputable def v28910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 69 ⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28911. -/
noncomputable def v28911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 70 ⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28912. -/
noncomputable def v28912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 71 ⟨7, 44479, 10, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28913. -/
noncomputable def v28913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 72 ⟨7, 44479, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28914. -/
noncomputable def v28914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 73 ⟨7, 44479, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28915. -/
noncomputable def v28915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 74 ⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28916. -/
noncomputable def v28916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 75 ⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28917. -/
noncomputable def v28917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 76 ⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28918. -/
noncomputable def v28918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44479 group7_44479_valid 77 ⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44526. -/
noncomputable def group7Mask44526 : List PatternKey := [⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44526, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44526_valid : ∀ k ∈ group7Mask44526, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44526 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28919. -/
noncomputable def v28919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 0 ⟨7, 44526, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28920. -/
noncomputable def v28920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 1 ⟨7, 44526, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28921. -/
noncomputable def v28921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 2 ⟨7, 44526, 1, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28922. -/
noncomputable def v28922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 3 ⟨7, 44526, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28923. -/
noncomputable def v28923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 4 ⟨7, 44526, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28924. -/
noncomputable def v28924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 5 ⟨7, 44526, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28925. -/
noncomputable def v28925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 6 ⟨7, 44526, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28926. -/
noncomputable def v28926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 7 ⟨7, 44526, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28927. -/
noncomputable def v28927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 8 ⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28928. -/
noncomputable def v28928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 9 ⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28929. -/
noncomputable def v28929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 10 ⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28930. -/
noncomputable def v28930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 11 ⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28931. -/
noncomputable def v28931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 12 ⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28932. -/
noncomputable def v28932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 13 ⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28933. -/
noncomputable def v28933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 14 ⟨7, 44526, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28934. -/
noncomputable def v28934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 15 ⟨7, 44526, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28935. -/
noncomputable def v28935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 16 ⟨7, 44526, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28936. -/
noncomputable def v28936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 17 ⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28937. -/
noncomputable def v28937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 18 ⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28938. -/
noncomputable def v28938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 19 ⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28939. -/
noncomputable def v28939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 20 ⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28940. -/
noncomputable def v28940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 21 ⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28941. -/
noncomputable def v28941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 22 ⟨7, 44526, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28942. -/
noncomputable def v28942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 23 ⟨7, 44526, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28943. -/
noncomputable def v28943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 24 ⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28944. -/
noncomputable def v28944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 25 ⟨7, 44526, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28945. -/
noncomputable def v28945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 26 ⟨7, 44526, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28946. -/
noncomputable def v28946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 27 ⟨7, 44526, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28947. -/
noncomputable def v28947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 28 ⟨7, 44526, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28948. -/
noncomputable def v28948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 29 ⟨7, 44526, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28949. -/
noncomputable def v28949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 30 ⟨7, 44526, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28950. -/
noncomputable def v28950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 31 ⟨7, 44526, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28951. -/
noncomputable def v28951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 32 ⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28952. -/
noncomputable def v28952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 33 ⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28953. -/
noncomputable def v28953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 34 ⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28954. -/
noncomputable def v28954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 35 ⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28955. -/
noncomputable def v28955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 36 ⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28956. -/
noncomputable def v28956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44526 group7_44526_valid 37 ⟨7, 44526, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44527. -/
noncomputable def group7Mask44527 : List PatternKey := [⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44527, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 0, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 2, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527,
    1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 3,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44527, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527,
    3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 5,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 11, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0, 0, 0
    ]⟩]
theorem group7_44527_valid : ∀ k ∈ group7Mask44527, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44527 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 28957. -/
noncomputable def v28957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 0 ⟨7, 44527, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28958. -/
noncomputable def v28958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 1 ⟨7, 44527, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28959. -/
noncomputable def v28959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 2 ⟨7, 44527, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28960. -/
noncomputable def v28960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 3 ⟨7, 44527, 0, 3, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28961. -/
noncomputable def v28961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 4 ⟨7, 44527, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28962. -/
noncomputable def v28962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 5 ⟨7, 44527, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28963. -/
noncomputable def v28963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 6 ⟨7, 44527, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28964. -/
noncomputable def v28964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 7 ⟨7, 44527, 0, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28965. -/
noncomputable def v28965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 8 ⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28966. -/
noncomputable def v28966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 9 ⟨7, 44527, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28967. -/
noncomputable def v28967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 10 ⟨7, 44527, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28968. -/
noncomputable def v28968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 11 ⟨7, 44527, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28969. -/
noncomputable def v28969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 12 ⟨7, 44527, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28970. -/
noncomputable def v28970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 13 ⟨7, 44527, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28971. -/
noncomputable def v28971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 14 ⟨7, 44527, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28972. -/
noncomputable def v28972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 15 ⟨7, 44527, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28973. -/
noncomputable def v28973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 16 ⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28974. -/
noncomputable def v28974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 17 ⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28975. -/
noncomputable def v28975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 18 ⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28976. -/
noncomputable def v28976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 19 ⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28977. -/
noncomputable def v28977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 20 ⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28978. -/
noncomputable def v28978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 21 ⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28979. -/
noncomputable def v28979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 22 ⟨7, 44527, 2, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28980. -/
noncomputable def v28980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 23 ⟨7, 44527, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28981. -/
noncomputable def v28981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 24 ⟨7, 44527, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28982. -/
noncomputable def v28982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 25 ⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28983. -/
noncomputable def v28983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 26 ⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28984. -/
noncomputable def v28984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 27 ⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28985. -/
noncomputable def v28985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 28 ⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28986. -/
noncomputable def v28986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 29 ⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28987. -/
noncomputable def v28987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 30 ⟨7, 44527, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28988. -/
noncomputable def v28988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 31 ⟨7, 44527, 3, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28989. -/
noncomputable def v28989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 32 ⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28990. -/
noncomputable def v28990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 33 ⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28991. -/
noncomputable def v28991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 34 ⟨7, 44527, 3, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28992. -/
noncomputable def v28992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 35 ⟨7, 44527, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28993. -/
noncomputable def v28993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 36 ⟨7, 44527, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28994. -/
noncomputable def v28994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 37 ⟨7, 44527, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28995. -/
noncomputable def v28995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 38 ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28996. -/
noncomputable def v28996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 39 ⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28997. -/
noncomputable def v28997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 40 ⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28998. -/
noncomputable def v28998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 41 ⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 28999. -/
noncomputable def v28999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 42 ⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29000. -/
noncomputable def v29000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 43 ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29001. -/
noncomputable def v29001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 44 ⟨7, 44527, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29002. -/
noncomputable def v29002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44527 group7_44527_valid 45 ⟨7, 44527, 15, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44534. -/
noncomputable def group7Mask44534 : List PatternKey := [⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534,
    1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 10,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 13, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 2, 2, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44534, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534,
    2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 4,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44534, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44534_valid : ∀ k ∈ group7Mask44534, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44534 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29003. -/
noncomputable def v29003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 0 ⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29004. -/
noncomputable def v29004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 1 ⟨7, 44534, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29005. -/
noncomputable def v29005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 2 ⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29006. -/
noncomputable def v29006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 3 ⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29007. -/
noncomputable def v29007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 4 ⟨7, 44534, 1, 6, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29008. -/
noncomputable def v29008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 5 ⟨7, 44534, 1, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29009. -/
noncomputable def v29009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 6 ⟨7, 44534, 1, 8, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29010. -/
noncomputable def v29010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 7 ⟨7, 44534, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29011. -/
noncomputable def v29011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 8 ⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29012. -/
noncomputable def v29012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 9 ⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29013. -/
noncomputable def v29013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 10 ⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29014. -/
noncomputable def v29014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 11 ⟨7, 44534, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29015. -/
noncomputable def v29015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 12 ⟨7, 44534, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29016. -/
noncomputable def v29016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 13 ⟨7, 44534, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29017. -/
noncomputable def v29017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 14 ⟨7, 44534, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29018. -/
noncomputable def v29018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 15 ⟨7, 44534, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29019. -/
noncomputable def v29019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 16 ⟨7, 44534, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29020. -/
noncomputable def v29020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 17 ⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29021. -/
noncomputable def v29021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 18 ⟨7, 44534, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29022. -/
noncomputable def v29022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 19 ⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29023. -/
noncomputable def v29023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 20 ⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29024. -/
noncomputable def v29024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 21 ⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29025. -/
noncomputable def v29025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 22 ⟨7, 44534, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29026. -/
noncomputable def v29026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 23 ⟨7, 44534, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29027. -/
noncomputable def v29027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 24 ⟨7, 44534, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29028. -/
noncomputable def v29028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 25 ⟨7, 44534, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29029. -/
noncomputable def v29029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 26 ⟨7, 44534, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29030. -/
noncomputable def v29030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 27 ⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29031. -/
noncomputable def v29031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 28 ⟨7, 44534, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29032. -/
noncomputable def v29032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 29 ⟨7, 44534, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29033. -/
noncomputable def v29033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 30 ⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29034. -/
noncomputable def v29034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 31 ⟨7, 44534, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29035. -/
noncomputable def v29035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 32 ⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29036. -/
noncomputable def v29036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 33 ⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29037. -/
noncomputable def v29037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 34 ⟨7, 44534, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29038. -/
noncomputable def v29038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44534 group7_44534_valid 35 ⟨7, 44534, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 44535. -/
noncomputable def group7Mask44535 : List PatternKey := [⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535,
    0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 1,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 4, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44535, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44535, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535,
    2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    44535, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 4, 15,
    #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 5, 10, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 5, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_44535_valid : ∀ k ∈ group7Mask44535, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (44535 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 29039. -/
noncomputable def v29039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 0 ⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29040. -/
noncomputable def v29040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 1 ⟨7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29041. -/
noncomputable def v29041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 2 ⟨7, 44535, 0, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29042. -/
noncomputable def v29042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 3 ⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29043. -/
noncomputable def v29043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 4 ⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29044. -/
noncomputable def v29044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 5 ⟨7, 44535, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29045. -/
noncomputable def v29045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 6 ⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29046. -/
noncomputable def v29046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 7 ⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29047. -/
noncomputable def v29047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 8 ⟨7, 44535, 1, 2, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29048. -/
noncomputable def v29048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 9 ⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29049. -/
noncomputable def v29049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 10 ⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29050. -/
noncomputable def v29050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 11 ⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29051. -/
noncomputable def v29051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 12 ⟨7, 44535, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29052. -/
noncomputable def v29052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 13 ⟨7, 44535, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29053. -/
noncomputable def v29053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 14 ⟨7, 44535, 1, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29054. -/
noncomputable def v29054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 15 ⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29055. -/
noncomputable def v29055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 16 ⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29056. -/
noncomputable def v29056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 17 ⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29057. -/
noncomputable def v29057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 18 ⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29058. -/
noncomputable def v29058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 19 ⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29059. -/
noncomputable def v29059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 20 ⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29060. -/
noncomputable def v29060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 21 ⟨7, 44535, 2, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29061. -/
noncomputable def v29061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 22 ⟨7, 44535, 2, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29062. -/
noncomputable def v29062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 23 ⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29063. -/
noncomputable def v29063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 24 ⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29064. -/
noncomputable def v29064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 25 ⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29065. -/
noncomputable def v29065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 26 ⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29066. -/
noncomputable def v29066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 27 ⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29067. -/
noncomputable def v29067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 28 ⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29068. -/
noncomputable def v29068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 29 ⟨7, 44535, 4, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29069. -/
noncomputable def v29069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 30 ⟨7, 44535, 4, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29070. -/
noncomputable def v29070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 31 ⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29071. -/
noncomputable def v29071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 32 ⟨7, 44535, 4, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29072. -/
noncomputable def v29072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 33 ⟨7, 44535, 4, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29073. -/
noncomputable def v29073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 34 ⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29074. -/
noncomputable def v29074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 35 ⟨7, 44535, 5, 10, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29075. -/
noncomputable def v29075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 36 ⟨7, 44535, 5, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29076. -/
noncomputable def v29076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 37 ⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29077. -/
noncomputable def v29077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 38 ⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29078. -/
noncomputable def v29078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 39 ⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29079. -/
noncomputable def v29079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 40 ⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29080. -/
noncomputable def v29080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 41 ⟨7, 44535, 13, 13, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29081. -/
noncomputable def v29081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask44535 group7_44535_valid 42 ⟨7, 44535, 13, 15, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29082. -/
noncomputable def v29082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 0 ⟨7, 44536, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29083. -/
noncomputable def v29083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 1 ⟨7, 44536, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29084. -/
noncomputable def v29084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 2 ⟨7, 44536, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29085. -/
noncomputable def v29085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 3 ⟨7, 44536, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29086. -/
noncomputable def v29086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 4 ⟨7, 44536, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29087. -/
noncomputable def v29087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 5 ⟨7, 44536, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29088. -/
noncomputable def v29088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 6 ⟨7, 44536, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29089. -/
noncomputable def v29089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 7 ⟨7, 44536, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29090. -/
noncomputable def v29090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 8 ⟨7, 44536, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29091. -/
noncomputable def v29091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 9 ⟨7, 44536, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29092. -/
noncomputable def v29092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 10 ⟨7, 44536, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29093. -/
noncomputable def v29093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 11 ⟨7, 44536, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29094. -/
noncomputable def v29094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 12 ⟨7, 44536, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29095. -/
noncomputable def v29095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 13 ⟨7, 44536, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29096. -/
noncomputable def v29096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 14 ⟨7, 44536, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29097. -/
noncomputable def v29097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 15 ⟨7, 44536, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29098. -/
noncomputable def v29098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 16 ⟨7, 44536, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29099. -/
noncomputable def v29099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 17 ⟨7, 44536, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29100. -/
noncomputable def v29100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 18 ⟨7, 44536, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29101. -/
noncomputable def v29101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 19 ⟨7, 44536, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29102. -/
noncomputable def v29102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 20 ⟨7, 44536, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29103. -/
noncomputable def v29103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 21 ⟨7, 44536, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29104. -/
noncomputable def v29104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 22 ⟨7, 44536, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29105. -/
noncomputable def v29105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 23 ⟨7, 44536, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29106. -/
noncomputable def v29106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 24 ⟨7, 44536, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29107. -/
noncomputable def v29107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 25 ⟨7, 44536, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29108. -/
noncomputable def v29108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 26 ⟨7, 44536, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29109. -/
noncomputable def v29109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 27 ⟨7, 44536, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29110. -/
noncomputable def v29110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 28 ⟨7, 44536, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29111. -/
noncomputable def v29111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 29 ⟨7, 44536, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29112. -/
noncomputable def v29112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 30 ⟨7, 44536, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29113. -/
noncomputable def v29113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 31 ⟨7, 44536, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29114. -/
noncomputable def v29114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 32 ⟨7, 44536, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29115. -/
noncomputable def v29115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 33 ⟨7, 44536, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29116. -/
noncomputable def v29116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 34 ⟨7, 44536, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29117. -/
noncomputable def v29117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 35 ⟨7, 44536, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29118. -/
noncomputable def v29118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 36 ⟨7, 44536, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29119. -/
noncomputable def v29119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 37 ⟨7, 44536, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29120. -/
noncomputable def v29120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 38 ⟨7, 44536, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29121. -/
noncomputable def v29121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 39 ⟨7, 44536, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29122. -/
noncomputable def v29122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 40 ⟨7, 44536, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29123. -/
noncomputable def v29123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 41 ⟨7, 44536, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29124. -/
noncomputable def v29124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 42 ⟨7, 44536, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29125. -/
noncomputable def v29125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 43 ⟨7, 44536, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29126. -/
noncomputable def v29126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 44 ⟨7, 44536, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29127. -/
noncomputable def v29127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 45 ⟨7, 44536, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29128. -/
noncomputable def v29128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 46 ⟨7, 44536, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29129. -/
noncomputable def v29129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 47 ⟨7, 44536, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29130. -/
noncomputable def v29130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 48 ⟨7, 44536, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29131. -/
noncomputable def v29131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 49 ⟨7, 44536, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29132. -/
noncomputable def v29132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 50 ⟨7, 44536, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29133. -/
noncomputable def v29133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 51 ⟨7, 44536, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29134. -/
noncomputable def v29134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 52 ⟨7, 44536, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29135. -/
noncomputable def v29135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 53 ⟨7, 44536, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29136. -/
noncomputable def v29136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536
    EN.Certificate.ReplayTargetKeys.Mask0044536.keys44536_valid 54 ⟨7, 44536, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29137. -/
noncomputable def v29137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 0 ⟨7, 44537, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29138. -/
noncomputable def v29138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 1 ⟨7, 44537, 0, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29139. -/
noncomputable def v29139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 2 ⟨7, 44537, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29140. -/
noncomputable def v29140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 3 ⟨7, 44537, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29141. -/
noncomputable def v29141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 4 ⟨7, 44537, 0, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29142. -/
noncomputable def v29142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 5 ⟨7, 44537, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29143. -/
noncomputable def v29143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 6 ⟨7, 44537, 0, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29144. -/
noncomputable def v29144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 7 ⟨7, 44537, 0, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29145. -/
noncomputable def v29145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 8 ⟨7, 44537, 0, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29146. -/
noncomputable def v29146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 9 ⟨7, 44537, 0, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29147. -/
noncomputable def v29147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 10 ⟨7, 44537, 0, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29148. -/
noncomputable def v29148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 11 ⟨7, 44537, 3, 3, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29149. -/
noncomputable def v29149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 12 ⟨7, 44537, 3, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29150. -/
noncomputable def v29150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 13 ⟨7, 44537, 3, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29151. -/
noncomputable def v29151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 14 ⟨7, 44537, 3, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29152. -/
noncomputable def v29152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 15 ⟨7, 44537, 3, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29153. -/
noncomputable def v29153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 16 ⟨7, 44537, 3, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29154. -/
noncomputable def v29154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 17 ⟨7, 44537, 3, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29155. -/
noncomputable def v29155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 18 ⟨7, 44537, 3, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29156. -/
noncomputable def v29156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 19 ⟨7, 44537, 3, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29157. -/
noncomputable def v29157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 20 ⟨7, 44537, 3, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29158. -/
noncomputable def v29158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 21 ⟨7, 44537, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29159. -/
noncomputable def v29159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 22 ⟨7, 44537, 4, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29160. -/
noncomputable def v29160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 23 ⟨7, 44537, 4, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29161. -/
noncomputable def v29161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 24 ⟨7, 44537, 4, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29162. -/
noncomputable def v29162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 25 ⟨7, 44537, 4, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29163. -/
noncomputable def v29163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 26 ⟨7, 44537, 4, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29164. -/
noncomputable def v29164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 27 ⟨7, 44537, 4, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29165. -/
noncomputable def v29165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 28 ⟨7, 44537, 4, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29166. -/
noncomputable def v29166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 29 ⟨7, 44537, 4, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29167. -/
noncomputable def v29167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 30 ⟨7, 44537, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29168. -/
noncomputable def v29168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 31 ⟨7, 44537, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29169. -/
noncomputable def v29169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 32 ⟨7, 44537, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29170. -/
noncomputable def v29170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 33 ⟨7, 44537, 5, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29171. -/
noncomputable def v29171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 34 ⟨7, 44537, 5, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29172. -/
noncomputable def v29172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 35 ⟨7, 44537, 5, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29173. -/
noncomputable def v29173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 36 ⟨7, 44537, 5, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29174. -/
noncomputable def v29174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 37 ⟨7, 44537, 5, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29175. -/
noncomputable def v29175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 38 ⟨7, 44537, 6, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29176. -/
noncomputable def v29176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 39 ⟨7, 44537, 6, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29177. -/
noncomputable def v29177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 40 ⟨7, 44537, 6, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29178. -/
noncomputable def v29178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 41 ⟨7, 44537, 6, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29179. -/
noncomputable def v29179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 42 ⟨7, 44537, 6, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29180. -/
noncomputable def v29180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 43 ⟨7, 44537, 6, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29181. -/
noncomputable def v29181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 44 ⟨7, 44537, 6, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29182. -/
noncomputable def v29182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 45 ⟨7, 44537, 7, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29183. -/
noncomputable def v29183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 46 ⟨7, 44537, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29184. -/
noncomputable def v29184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 47 ⟨7, 44537, 7, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29185. -/
noncomputable def v29185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 48 ⟨7, 44537, 7, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29186. -/
noncomputable def v29186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 49 ⟨7, 44537, 7, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29187. -/
noncomputable def v29187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 50 ⟨7, 44537, 7, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29188. -/
noncomputable def v29188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 51 ⟨7, 44537, 8, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29189. -/
noncomputable def v29189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 52 ⟨7, 44537, 8, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29190. -/
noncomputable def v29190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 53 ⟨7, 44537, 8, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29191. -/
noncomputable def v29191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 54 ⟨7, 44537, 8, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29192. -/
noncomputable def v29192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 55 ⟨7, 44537, 8, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29193. -/
noncomputable def v29193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 56 ⟨7, 44537, 10, 10, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29194. -/
noncomputable def v29194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 57 ⟨7, 44537, 10, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29195. -/
noncomputable def v29195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 58 ⟨7, 44537, 10, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29196. -/
noncomputable def v29196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 59 ⟨7, 44537, 10, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29197. -/
noncomputable def v29197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 60 ⟨7, 44537, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29198. -/
noncomputable def v29198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 61 ⟨7, 44537, 11, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29199. -/
noncomputable def v29199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 62 ⟨7, 44537, 11, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29200. -/
noncomputable def v29200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 63 ⟨7, 44537, 13, 13, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29201. -/
noncomputable def v29201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 64 ⟨7, 44537, 13, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 29202. -/
noncomputable def v29202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537
    EN.Certificate.ReplayTargetKeys.Mask0044537.keys44537_valid 65 ⟨7, 44537, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
