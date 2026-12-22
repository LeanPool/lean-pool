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
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 6905. -/
noncomputable def group7Mask6905 : List PatternKey := [⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905,
    3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 4, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 6, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 6,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 6, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6905, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6905_valid : ∀ k ∈ group7Mask6905, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6905 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18633. -/
noncomputable def v18633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 0 ⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18634. -/
noncomputable def v18634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 1 ⟨7, 6905, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18635. -/
noncomputable def v18635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 2 ⟨7, 6905, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18636. -/
noncomputable def v18636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 3 ⟨7, 6905, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18637. -/
noncomputable def v18637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 4 ⟨7, 6905, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18638. -/
noncomputable def v18638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 5 ⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18639. -/
noncomputable def v18639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 6 ⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18640. -/
noncomputable def v18640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 7 ⟨7, 6905, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18641. -/
noncomputable def v18641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 8 ⟨7, 6905, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18642. -/
noncomputable def v18642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 9 ⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18643. -/
noncomputable def v18643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 10 ⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18644. -/
noncomputable def v18644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 11 ⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18645. -/
noncomputable def v18645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 12 ⟨7, 6905, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18646. -/
noncomputable def v18646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 13 ⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18647. -/
noncomputable def v18647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 14 ⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18648. -/
noncomputable def v18648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 15 ⟨7, 6905, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18649. -/
noncomputable def v18649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 16 ⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18650. -/
noncomputable def v18650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 17 ⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18651. -/
noncomputable def v18651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 18 ⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18652. -/
noncomputable def v18652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 19 ⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18653. -/
noncomputable def v18653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 20 ⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18654. -/
noncomputable def v18654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 21 ⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18655. -/
noncomputable def v18655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 22 ⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18656. -/
noncomputable def v18656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 23 ⟨7, 6905, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18657. -/
noncomputable def v18657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 24 ⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18658. -/
noncomputable def v18658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 25 ⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18659. -/
noncomputable def v18659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 26 ⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18660. -/
noncomputable def v18660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 27 ⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18661. -/
noncomputable def v18661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 28 ⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18662. -/
noncomputable def v18662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 29 ⟨7, 6905, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18663. -/
noncomputable def v18663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 30 ⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18664. -/
noncomputable def v18664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 31 ⟨7, 6905, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18665. -/
noncomputable def v18665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 32 ⟨7, 6905, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18666. -/
noncomputable def v18666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 33 ⟨7, 6905, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18667. -/
noncomputable def v18667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 34 ⟨7, 6905, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18668. -/
noncomputable def v18668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 35 ⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18669. -/
noncomputable def v18669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 36 ⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18670. -/
noncomputable def v18670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 37 ⟨7, 6905, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18671. -/
noncomputable def v18671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 38 ⟨7, 6905, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18672. -/
noncomputable def v18672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 39 ⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18673. -/
noncomputable def v18673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 40 ⟨7, 6905, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18674. -/
noncomputable def v18674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 41 ⟨7, 6905, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18675. -/
noncomputable def v18675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 42 ⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18676. -/
noncomputable def v18676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 43 ⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18677. -/
noncomputable def v18677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6905 group7_6905_valid 44 ⟨7, 6905, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6907. -/
noncomputable def group7Mask6907 : List PatternKey := [⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907,
    3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 6,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 7, 7, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 7, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6907, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6907, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6907_valid : ∀ k ∈ group7Mask6907, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6907 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18678. -/
noncomputable def v18678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 0 ⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18679. -/
noncomputable def v18679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 1 ⟨7, 6907, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18680. -/
noncomputable def v18680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 2 ⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18681. -/
noncomputable def v18681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 3 ⟨7, 6907, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18682. -/
noncomputable def v18682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 4 ⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18683. -/
noncomputable def v18683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 5 ⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18684. -/
noncomputable def v18684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 6 ⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18685. -/
noncomputable def v18685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 7 ⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18686. -/
noncomputable def v18686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 8 ⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18687. -/
noncomputable def v18687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 9 ⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18688. -/
noncomputable def v18688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 10 ⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18689. -/
noncomputable def v18689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 11 ⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18690. -/
noncomputable def v18690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 12 ⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18691. -/
noncomputable def v18691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 13 ⟨7, 6907, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18692. -/
noncomputable def v18692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 14 ⟨7, 6907, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18693. -/
noncomputable def v18693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 15 ⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18694. -/
noncomputable def v18694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 16 ⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18695. -/
noncomputable def v18695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 17 ⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18696. -/
noncomputable def v18696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 18 ⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18697. -/
noncomputable def v18697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 19 ⟨7, 6907, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18698. -/
noncomputable def v18698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 20 ⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18699. -/
noncomputable def v18699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 21 ⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18700. -/
noncomputable def v18700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 22 ⟨7, 6907, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18701. -/
noncomputable def v18701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 23 ⟨7, 6907, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18702. -/
noncomputable def v18702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 24 ⟨7, 6907, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18703. -/
noncomputable def v18703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 25 ⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18704. -/
noncomputable def v18704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 26 ⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18705. -/
noncomputable def v18705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 27 ⟨7, 6907, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18706. -/
noncomputable def v18706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 28 ⟨7, 6907, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18707. -/
noncomputable def v18707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 29 ⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18708. -/
noncomputable def v18708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6907 group7_6907_valid 30 ⟨7, 6907, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6908. -/
noncomputable def group7Mask6908 : List PatternKey := [⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 2,
    6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908,
    3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 7,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 9, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6908, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6908_valid : ∀ k ∈ group7Mask6908, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6908 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18709. -/
noncomputable def v18709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 0 ⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18710. -/
noncomputable def v18710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 1 ⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18711. -/
noncomputable def v18711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 2 ⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18712. -/
noncomputable def v18712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 3 ⟨7, 6908, 2, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18713. -/
noncomputable def v18713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 4 ⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18714. -/
noncomputable def v18714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 5 ⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18715. -/
noncomputable def v18715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 6 ⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18716. -/
noncomputable def v18716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 7 ⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18717. -/
noncomputable def v18717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 8 ⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18718. -/
noncomputable def v18718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 9 ⟨7, 6908, 3, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18719. -/
noncomputable def v18719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 10 ⟨7, 6908, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18720. -/
noncomputable def v18720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 11 ⟨7, 6908, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18721. -/
noncomputable def v18721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 12 ⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18722. -/
noncomputable def v18722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 13 ⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18723. -/
noncomputable def v18723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 14 ⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18724. -/
noncomputable def v18724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 15 ⟨7, 6908, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18725. -/
noncomputable def v18725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 16 ⟨7, 6908, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18726. -/
noncomputable def v18726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 17 ⟨7, 6908, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18727. -/
noncomputable def v18727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 18 ⟨7, 6908, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18728. -/
noncomputable def v18728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 19 ⟨7, 6908, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18729. -/
noncomputable def v18729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 20 ⟨7, 6908, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18730. -/
noncomputable def v18730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 21 ⟨7, 6908, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18731. -/
noncomputable def v18731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 22 ⟨7, 6908, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18732. -/
noncomputable def v18732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 23 ⟨7, 6908, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18733. -/
noncomputable def v18733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 24 ⟨7, 6908, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18734. -/
noncomputable def v18734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 25 ⟨7, 6908, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18735. -/
noncomputable def v18735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6908 group7_6908_valid 26 ⟨7, 6908, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6909. -/
noncomputable def group7Mask6909 : List PatternKey := [⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0,
    4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 6, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909,
    2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909,
    4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6909, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 6,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 7, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6909, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 6909, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6909, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6909,
    12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6909_valid : ∀ k ∈ group7Mask6909, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6909 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18736. -/
noncomputable def v18736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 0 ⟨7, 6909, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18737. -/
noncomputable def v18737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 1 ⟨7, 6909, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18738. -/
noncomputable def v18738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 2 ⟨7, 6909, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18739. -/
noncomputable def v18739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 3 ⟨7, 6909, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18740. -/
noncomputable def v18740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 4 ⟨7, 6909, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18741. -/
noncomputable def v18741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 5 ⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18742. -/
noncomputable def v18742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 6 ⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18743. -/
noncomputable def v18743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 7 ⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18744. -/
noncomputable def v18744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 8 ⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18745. -/
noncomputable def v18745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 9 ⟨7, 6909, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18746. -/
noncomputable def v18746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 10 ⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18747. -/
noncomputable def v18747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 11 ⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18748. -/
noncomputable def v18748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 12 ⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18749. -/
noncomputable def v18749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 13 ⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18750. -/
noncomputable def v18750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 14 ⟨7, 6909, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18751. -/
noncomputable def v18751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 15 ⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18752. -/
noncomputable def v18752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 16 ⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18753. -/
noncomputable def v18753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 17 ⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18754. -/
noncomputable def v18754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 18 ⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18755. -/
noncomputable def v18755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 19 ⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18756. -/
noncomputable def v18756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 20 ⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18757. -/
noncomputable def v18757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 21 ⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18758. -/
noncomputable def v18758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 22 ⟨7, 6909, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18759. -/
noncomputable def v18759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 23 ⟨7, 6909, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18760. -/
noncomputable def v18760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 24 ⟨7, 6909, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18761. -/
noncomputable def v18761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 25 ⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18762. -/
noncomputable def v18762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 26 ⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18763. -/
noncomputable def v18763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 27 ⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18764. -/
noncomputable def v18764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 28 ⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18765. -/
noncomputable def v18765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 29 ⟨7, 6909, 4, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18766. -/
noncomputable def v18766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 30 ⟨7, 6909, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18767. -/
noncomputable def v18767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 31 ⟨7, 6909, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18768. -/
noncomputable def v18768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 32 ⟨7, 6909, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18769. -/
noncomputable def v18769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 33 ⟨7, 6909, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18770. -/
noncomputable def v18770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 34 ⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18771. -/
noncomputable def v18771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 35 ⟨7, 6909, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18772. -/
noncomputable def v18772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 36 ⟨7, 6909, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18773. -/
noncomputable def v18773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 37 ⟨7, 6909, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18774. -/
noncomputable def v18774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 38 ⟨7, 6909, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18775. -/
noncomputable def v18775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 39 ⟨7, 6909, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18776. -/
noncomputable def v18776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 40 ⟨7, 6909, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18777. -/
noncomputable def v18777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 41 ⟨7, 6909, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18778. -/
noncomputable def v18778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 42 ⟨7, 6909, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18779. -/
noncomputable def v18779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 43 ⟨7, 6909, 6, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18780. -/
noncomputable def v18780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 44 ⟨7, 6909, 6, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18781. -/
noncomputable def v18781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 45 ⟨7, 6909, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18782. -/
noncomputable def v18782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 46 ⟨7, 6909, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18783. -/
noncomputable def v18783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 47 ⟨7, 6909, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18784. -/
noncomputable def v18784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 48 ⟨7, 6909, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18785. -/
noncomputable def v18785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 49 ⟨7, 6909, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18786. -/
noncomputable def v18786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 50 ⟨7, 6909, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18787. -/
noncomputable def v18787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 51 ⟨7, 6909, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18788. -/
noncomputable def v18788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 52 ⟨7, 6909, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18789. -/
noncomputable def v18789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 53 ⟨7, 6909, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18790. -/
noncomputable def v18790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6909 group7_6909_valid 54 ⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 6911. -/
noncomputable def group7Mask6911 : List PatternKey := [⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0,
    3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 5, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 6911, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911,
    2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 2, 6, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911,
    3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 3, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 5, 5, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 7,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 6911, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_6911_valid : ∀ k ∈ group7Mask6911, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (6911 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18791. -/
noncomputable def v18791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 0 ⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18792. -/
noncomputable def v18792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 1 ⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18793. -/
noncomputable def v18793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 2 ⟨7, 6911, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18794. -/
noncomputable def v18794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 3 ⟨7, 6911, 0, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18795. -/
noncomputable def v18795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 4 ⟨7, 6911, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18796. -/
noncomputable def v18796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 5 ⟨7, 6911, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18797. -/
noncomputable def v18797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 6 ⟨7, 6911, 0, 6, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18798. -/
noncomputable def v18798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 7 ⟨7, 6911, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18799. -/
noncomputable def v18799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 8 ⟨7, 6911, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18800. -/
noncomputable def v18800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 9 ⟨7, 6911, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18801. -/
noncomputable def v18801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 10 ⟨7, 6911, 0, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18802. -/
noncomputable def v18802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 11 ⟨7, 6911, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18803. -/
noncomputable def v18803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 12 ⟨7, 6911, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18804. -/
noncomputable def v18804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 13 ⟨7, 6911, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18805. -/
noncomputable def v18805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 14 ⟨7, 6911, 2, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18806. -/
noncomputable def v18806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 15 ⟨7, 6911, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18807. -/
noncomputable def v18807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 16 ⟨7, 6911, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18808. -/
noncomputable def v18808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 17 ⟨7, 6911, 3, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18809. -/
noncomputable def v18809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 18 ⟨7, 6911, 3, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18810. -/
noncomputable def v18810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 19 ⟨7, 6911, 3, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18811. -/
noncomputable def v18811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 20 ⟨7, 6911, 3, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18812. -/
noncomputable def v18812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 21 ⟨7, 6911, 3, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18813. -/
noncomputable def v18813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 22 ⟨7, 6911, 3, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18814. -/
noncomputable def v18814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 23 ⟨7, 6911, 3, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18815. -/
noncomputable def v18815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 24 ⟨7, 6911, 3, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18816. -/
noncomputable def v18816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 25 ⟨7, 6911, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18817. -/
noncomputable def v18817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 26 ⟨7, 6911, 5, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18818. -/
noncomputable def v18818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 27 ⟨7, 6911, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18819. -/
noncomputable def v18819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 28 ⟨7, 6911, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18820. -/
noncomputable def v18820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 29 ⟨7, 6911, 6, 6, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18821. -/
noncomputable def v18821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 30 ⟨7, 6911, 6, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18822. -/
noncomputable def v18822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 31 ⟨7, 6911, 6, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18823. -/
noncomputable def v18823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 32 ⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18824. -/
noncomputable def v18824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 33 ⟨7, 6911, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18825. -/
noncomputable def v18825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 34 ⟨7, 6911, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18826. -/
noncomputable def v18826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 35 ⟨7, 6911, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18827. -/
noncomputable def v18827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 36 ⟨7, 6911, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18828. -/
noncomputable def v18828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask6911 group7_6911_valid 37 ⟨7, 6911, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7084. -/
noncomputable def group7Mask7084 : List PatternKey := [⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7084, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7084_valid : ∀ k ∈ group7Mask7084, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7084 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18829. -/
noncomputable def v18829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 0 ⟨7, 7084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18830. -/
noncomputable def v18830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 1 ⟨7, 7084, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18831. -/
noncomputable def v18831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 2 ⟨7, 7084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18832. -/
noncomputable def v18832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 3 ⟨7, 7084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18833. -/
noncomputable def v18833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 4 ⟨7, 7084, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18834. -/
noncomputable def v18834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 5 ⟨7, 7084, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18835. -/
noncomputable def v18835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 6 ⟨7, 7084, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18836. -/
noncomputable def v18836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 7 ⟨7, 7084, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18837. -/
noncomputable def v18837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 8 ⟨7, 7084, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18838. -/
noncomputable def v18838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 9 ⟨7, 7084, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18839. -/
noncomputable def v18839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 10 ⟨7, 7084, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18840. -/
noncomputable def v18840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 11 ⟨7, 7084, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18841. -/
noncomputable def v18841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7084 group7_7084_valid 12 ⟨7, 7084, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7085. -/
noncomputable def group7Mask7085 : List PatternKey := [⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 0,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 3, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 5,
    11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7085, 11, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7085_valid : ∀ k ∈ group7Mask7085, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7085 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18842. -/
noncomputable def v18842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 0 ⟨7, 7085, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18843. -/
noncomputable def v18843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 1 ⟨7, 7085, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18844. -/
noncomputable def v18844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 2 ⟨7, 7085, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18845. -/
noncomputable def v18845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 3 ⟨7, 7085, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18846. -/
noncomputable def v18846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 4 ⟨7, 7085, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18847. -/
noncomputable def v18847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 5 ⟨7, 7085, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18848. -/
noncomputable def v18848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 6 ⟨7, 7085, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18849. -/
noncomputable def v18849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 7 ⟨7, 7085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18850. -/
noncomputable def v18850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 8 ⟨7, 7085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18851. -/
noncomputable def v18851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 9 ⟨7, 7085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18852. -/
noncomputable def v18852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 10 ⟨7, 7085, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18853. -/
noncomputable def v18853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 11 ⟨7, 7085, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18854. -/
noncomputable def v18854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 12 ⟨7, 7085, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18855. -/
noncomputable def v18855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 13 ⟨7, 7085, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18856. -/
noncomputable def v18856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 14 ⟨7, 7085, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18857. -/
noncomputable def v18857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 15 ⟨7, 7085, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18858. -/
noncomputable def v18858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7085 group7_7085_valid 16 ⟨7, 7085, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7086. -/
noncomputable def group7Mask7086 : List PatternKey := [⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086,
    2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7086, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 9,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7086_valid : ∀ k ∈ group7Mask7086, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7086 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18859. -/
noncomputable def v18859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 0 ⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18860. -/
noncomputable def v18860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 1 ⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18861. -/
noncomputable def v18861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 2 ⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18862. -/
noncomputable def v18862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 3 ⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18863. -/
noncomputable def v18863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 4 ⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18864. -/
noncomputable def v18864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 5 ⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18865. -/
noncomputable def v18865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 6 ⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18866. -/
noncomputable def v18866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 7 ⟨7, 7086, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18867. -/
noncomputable def v18867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 8 ⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18868. -/
noncomputable def v18868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 9 ⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18869. -/
noncomputable def v18869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 10 ⟨7, 7086, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18870. -/
noncomputable def v18870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 11 ⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18871. -/
noncomputable def v18871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 12 ⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18872. -/
noncomputable def v18872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 13 ⟨7, 7086, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18873. -/
noncomputable def v18873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 14 ⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18874. -/
noncomputable def v18874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 15 ⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18875. -/
noncomputable def v18875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 16 ⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18876. -/
noncomputable def v18876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 17 ⟨7, 7086, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18877. -/
noncomputable def v18877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 18 ⟨7, 7086, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18878. -/
noncomputable def v18878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 19 ⟨7, 7086, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18879. -/
noncomputable def v18879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 20 ⟨7, 7086, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18880. -/
noncomputable def v18880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 21 ⟨7, 7086, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18881. -/
noncomputable def v18881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 22 ⟨7, 7086, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18882. -/
noncomputable def v18882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 23 ⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18883. -/
noncomputable def v18883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 24 ⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18884. -/
noncomputable def v18884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 25 ⟨7, 7086, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18885. -/
noncomputable def v18885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7086 group7_7086_valid 26 ⟨7, 7086, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7087. -/
noncomputable def group7Mask7087 : List PatternKey := [⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 3, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 7, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7087, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7087_valid : ∀ k ∈ group7Mask7087, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7087 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18886. -/
noncomputable def v18886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 0 ⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18887. -/
noncomputable def v18887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 1 ⟨7, 7087, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18888. -/
noncomputable def v18888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 2 ⟨7, 7087, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18889. -/
noncomputable def v18889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 3 ⟨7, 7087, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18890. -/
noncomputable def v18890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 4 ⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18891. -/
noncomputable def v18891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 5 ⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18892. -/
noncomputable def v18892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 6 ⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18893. -/
noncomputable def v18893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 7 ⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18894. -/
noncomputable def v18894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 8 ⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18895. -/
noncomputable def v18895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 9 ⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18896. -/
noncomputable def v18896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 10 ⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18897. -/
noncomputable def v18897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 11 ⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18898. -/
noncomputable def v18898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 12 ⟨7, 7087, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18899. -/
noncomputable def v18899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 13 ⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18900. -/
noncomputable def v18900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 14 ⟨7, 7087, 2, 3, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18901. -/
noncomputable def v18901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 15 ⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18902. -/
noncomputable def v18902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 16 ⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18903. -/
noncomputable def v18903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 17 ⟨7, 7087, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18904. -/
noncomputable def v18904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 18 ⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18905. -/
noncomputable def v18905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 19 ⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18906. -/
noncomputable def v18906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 20 ⟨7, 7087, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18907. -/
noncomputable def v18907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 21 ⟨7, 7087, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18908. -/
noncomputable def v18908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 22 ⟨7, 7087, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18909. -/
noncomputable def v18909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 23 ⟨7, 7087, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18910. -/
noncomputable def v18910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 24 ⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18911. -/
noncomputable def v18911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 25 ⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18912. -/
noncomputable def v18912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 26 ⟨7, 7087, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18913. -/
noncomputable def v18913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 27 ⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18914. -/
noncomputable def v18914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 28 ⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18915. -/
noncomputable def v18915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 29 ⟨7, 7087, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18916. -/
noncomputable def v18916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 30 ⟨7, 7087, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18917. -/
noncomputable def v18917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 31 ⟨7, 7087, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18918. -/
noncomputable def v18918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 32 ⟨7, 7087, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18919. -/
noncomputable def v18919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7087 group7_7087_valid 33 ⟨7, 7087, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7088. -/
noncomputable def group7Mask7088 : List PatternKey := [⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 4,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 5, 5, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7088, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7088, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 9,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7088_valid : ∀ k ∈ group7Mask7088, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7088 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18920. -/
noncomputable def v18920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 0 ⟨7, 7088, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18921. -/
noncomputable def v18921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 1 ⟨7, 7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18922. -/
noncomputable def v18922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 2 ⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18923. -/
noncomputable def v18923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 3 ⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18924. -/
noncomputable def v18924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 4 ⟨7, 7088, 4, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18925. -/
noncomputable def v18925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 5 ⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18926. -/
noncomputable def v18926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 6 ⟨7, 7088, 5, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18927. -/
noncomputable def v18927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 7 ⟨7, 7088, 5, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18928. -/
noncomputable def v18928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 8 ⟨7, 7088, 5, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18929. -/
noncomputable def v18929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 9 ⟨7, 7088, 7, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18930. -/
noncomputable def v18930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 10 ⟨7, 7088, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18931. -/
noncomputable def v18931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 11 ⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18932. -/
noncomputable def v18932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 12 ⟨7, 7088, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18933. -/
noncomputable def v18933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 13 ⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18934. -/
noncomputable def v18934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 14 ⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18935. -/
noncomputable def v18935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 15 ⟨7, 7088, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18936. -/
noncomputable def v18936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 16 ⟨7, 7088, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18937. -/
noncomputable def v18937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7088 group7_7088_valid 17 ⟨7, 7088, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7089. -/
noncomputable def group7Mask7089 : List PatternKey := [⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7089, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7089, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7089_valid : ∀ k ∈ group7Mask7089, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7089 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18938. -/
noncomputable def v18938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 0 ⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18939. -/
noncomputable def v18939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 1 ⟨7, 7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18940. -/
noncomputable def v18940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 2 ⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18941. -/
noncomputable def v18941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 3 ⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18942. -/
noncomputable def v18942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 4 ⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18943. -/
noncomputable def v18943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 5 ⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18944. -/
noncomputable def v18944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 6 ⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18945. -/
noncomputable def v18945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 7 ⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18946. -/
noncomputable def v18946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 8 ⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18947. -/
noncomputable def v18947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 9 ⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18948. -/
noncomputable def v18948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 10 ⟨7, 7089, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18949. -/
noncomputable def v18949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 11 ⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18950. -/
noncomputable def v18950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 12 ⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18951. -/
noncomputable def v18951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 13 ⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18952. -/
noncomputable def v18952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 14 ⟨7, 7089, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18953. -/
noncomputable def v18953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 15 ⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18954. -/
noncomputable def v18954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 16 ⟨7, 7089, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18955. -/
noncomputable def v18955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 17 ⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18956. -/
noncomputable def v18956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 18 ⟨7, 7089, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18957. -/
noncomputable def v18957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 19 ⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18958. -/
noncomputable def v18958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 20 ⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18959. -/
noncomputable def v18959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 21 ⟨7, 7089, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18960. -/
noncomputable def v18960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 22 ⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18961. -/
noncomputable def v18961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7089 group7_7089_valid 23 ⟨7, 7089, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7090. -/
noncomputable def group7Mask7090 : List PatternKey := [⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 1,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 1, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090,
    5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 5, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 7, 8, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7090, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7090_valid : ∀ k ∈ group7Mask7090, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7090 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18962. -/
noncomputable def v18962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 0 ⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18963. -/
noncomputable def v18963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 1 ⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18964. -/
noncomputable def v18964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 2 ⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18965. -/
noncomputable def v18965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 3 ⟨7, 7090, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18966. -/
noncomputable def v18966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 4 ⟨7, 7090, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18967. -/
noncomputable def v18967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 5 ⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18968. -/
noncomputable def v18968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 6 ⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18969. -/
noncomputable def v18969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 7 ⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18970. -/
noncomputable def v18970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 8 ⟨7, 7090, 4, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18971. -/
noncomputable def v18971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 9 ⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18972. -/
noncomputable def v18972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 10 ⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18973. -/
noncomputable def v18973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 11 ⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18974. -/
noncomputable def v18974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 12 ⟨7, 7090, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18975. -/
noncomputable def v18975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 13 ⟨7, 7090, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18976. -/
noncomputable def v18976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 14 ⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18977. -/
noncomputable def v18977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 15 ⟨7, 7090, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18978. -/
noncomputable def v18978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 16 ⟨7, 7090, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18979. -/
noncomputable def v18979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 17 ⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18980. -/
noncomputable def v18980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 18 ⟨7, 7090, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18981. -/
noncomputable def v18981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 19 ⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18982. -/
noncomputable def v18982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 20 ⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18983. -/
noncomputable def v18983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 21 ⟨7, 7090, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18984. -/
noncomputable def v18984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 22 ⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18985. -/
noncomputable def v18985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7090 group7_7090_valid 23 ⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7091. -/
noncomputable def group7Mask7091 : List PatternKey := [⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091,
    1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 4, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 4, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7,
    8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7091_valid : ∀ k ∈ group7Mask7091, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7091 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 18986. -/
noncomputable def v18986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 0 ⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18987. -/
noncomputable def v18987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 1 ⟨7, 7091, 0, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18988. -/
noncomputable def v18988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 2 ⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18989. -/
noncomputable def v18989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 3 ⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18990. -/
noncomputable def v18990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 4 ⟨7, 7091, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18991. -/
noncomputable def v18991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 5 ⟨7, 7091, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18992. -/
noncomputable def v18992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 6 ⟨7, 7091, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18993. -/
noncomputable def v18993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 7 ⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18994. -/
noncomputable def v18994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 8 ⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18995. -/
noncomputable def v18995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 9 ⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18996. -/
noncomputable def v18996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 10 ⟨7, 7091, 1, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18997. -/
noncomputable def v18997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 11 ⟨7, 7091, 1, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18998. -/
noncomputable def v18998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 12 ⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 18999. -/
noncomputable def v18999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 13 ⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19000. -/
noncomputable def v19000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 14 ⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19001. -/
noncomputable def v19001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 15 ⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19002. -/
noncomputable def v19002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 16 ⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19003. -/
noncomputable def v19003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 17 ⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19004. -/
noncomputable def v19004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 18 ⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19005. -/
noncomputable def v19005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 19 ⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19006. -/
noncomputable def v19006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 20 ⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19007. -/
noncomputable def v19007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 21 ⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19008. -/
noncomputable def v19008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 22 ⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19009. -/
noncomputable def v19009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 23 ⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19010. -/
noncomputable def v19010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 24 ⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19011. -/
noncomputable def v19011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 25 ⟨7, 7091, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19012. -/
noncomputable def v19012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 26 ⟨7, 7091, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19013. -/
noncomputable def v19013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 27 ⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19014. -/
noncomputable def v19014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 28 ⟨7, 7091, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19015. -/
noncomputable def v19015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 29 ⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19016. -/
noncomputable def v19016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7091 group7_7091_valid 30 ⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7092. -/
noncomputable def group7Mask7092 : List PatternKey := [⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2,
    7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 4, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7092, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7092_valid : ∀ k ∈ group7Mask7092, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7092 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19017. -/
noncomputable def v19017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 0 ⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19018. -/
noncomputable def v19018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 1 ⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19019. -/
noncomputable def v19019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 2 ⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19020. -/
noncomputable def v19020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 3 ⟨7, 7092, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19021. -/
noncomputable def v19021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 4 ⟨7, 7092, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19022. -/
noncomputable def v19022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 5 ⟨7, 7092, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19023. -/
noncomputable def v19023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 6 ⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19024. -/
noncomputable def v19024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 7 ⟨7, 7092, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19025. -/
noncomputable def v19025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 8 ⟨7, 7092, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19026. -/
noncomputable def v19026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 9 ⟨7, 7092, 4, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19027. -/
noncomputable def v19027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 10 ⟨7, 7092, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19028. -/
noncomputable def v19028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 11 ⟨7, 7092, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19029. -/
noncomputable def v19029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 12 ⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19030. -/
noncomputable def v19030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 13 ⟨7, 7092, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19031. -/
noncomputable def v19031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 14 ⟨7, 7092, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19032. -/
noncomputable def v19032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 15 ⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19033. -/
noncomputable def v19033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 16 ⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19034. -/
noncomputable def v19034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 17 ⟨7, 7092, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19035. -/
noncomputable def v19035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 18 ⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19036. -/
noncomputable def v19036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 19 ⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19037. -/
noncomputable def v19037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 20 ⟨7, 7092, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19038. -/
noncomputable def v19038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 21 ⟨7, 7092, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19039. -/
noncomputable def v19039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 22 ⟨7, 7092, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19040. -/
noncomputable def v19040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 23 ⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19041. -/
noncomputable def v19041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 24 ⟨7, 7092, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19042. -/
noncomputable def v19042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 25 ⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19043. -/
noncomputable def v19043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 26 ⟨7, 7092, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19044. -/
noncomputable def v19044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 27 ⟨7, 7092, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19045. -/
noncomputable def v19045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 28 ⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19046. -/
noncomputable def v19046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 29 ⟨7, 7092, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19047. -/
noncomputable def v19047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 30 ⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19048. -/
noncomputable def v19048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 31 ⟨7, 7092, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19049. -/
noncomputable def v19049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 32 ⟨7, 7092, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19050. -/
noncomputable def v19050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 33 ⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19051. -/
noncomputable def v19051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 34 ⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19052. -/
noncomputable def v19052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7092 group7_7092_valid 35 ⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7093. -/
noncomputable def group7Mask7093 : List PatternKey := [⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 4, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 7,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 7, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7093, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7093, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7093_valid : ∀ k ∈ group7Mask7093, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7093 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19053. -/
noncomputable def v19053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 0 ⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19054. -/
noncomputable def v19054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 1 ⟨7, 7093, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19055. -/
noncomputable def v19055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 2 ⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19056. -/
noncomputable def v19056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 3 ⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19057. -/
noncomputable def v19057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 4 ⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19058. -/
noncomputable def v19058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 5 ⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19059. -/
noncomputable def v19059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 6 ⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19060. -/
noncomputable def v19060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 7 ⟨7, 7093, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19061. -/
noncomputable def v19061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 8 ⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19062. -/
noncomputable def v19062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 9 ⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19063. -/
noncomputable def v19063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 10 ⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19064. -/
noncomputable def v19064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 11 ⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19065. -/
noncomputable def v19065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 12 ⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19066. -/
noncomputable def v19066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 13 ⟨7, 7093, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19067. -/
noncomputable def v19067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 14 ⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19068. -/
noncomputable def v19068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 15 ⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19069. -/
noncomputable def v19069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 16 ⟨7, 7093, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19070. -/
noncomputable def v19070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 17 ⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19071. -/
noncomputable def v19071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 18 ⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19072. -/
noncomputable def v19072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 19 ⟨7, 7093, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19073. -/
noncomputable def v19073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 20 ⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19074. -/
noncomputable def v19074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 21 ⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19075. -/
noncomputable def v19075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 22 ⟨7, 7093, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19076. -/
noncomputable def v19076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 23 ⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19077. -/
noncomputable def v19077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 24 ⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19078. -/
noncomputable def v19078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 25 ⟨7, 7093, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19079. -/
noncomputable def v19079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 26 ⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19080. -/
noncomputable def v19080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 27 ⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19081. -/
noncomputable def v19081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 28 ⟨7, 7093, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19082. -/
noncomputable def v19082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 29 ⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19083. -/
noncomputable def v19083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 30 ⟨7, 7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19084. -/
noncomputable def v19084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 31 ⟨7, 7093, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19085. -/
noncomputable def v19085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 32 ⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19086. -/
noncomputable def v19086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 33 ⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19087. -/
noncomputable def v19087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 34 ⟨7, 7093, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19088. -/
noncomputable def v19088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 35 ⟨7, 7093, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19089. -/
noncomputable def v19089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 36 ⟨7, 7093, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19090. -/
noncomputable def v19090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 37 ⟨7, 7093, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19091. -/
noncomputable def v19091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 38 ⟨7, 7093, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19092. -/
noncomputable def v19092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 39 ⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19093. -/
noncomputable def v19093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 40 ⟨7, 7093, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19094. -/
noncomputable def v19094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 41 ⟨7, 7093, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19095. -/
noncomputable def v19095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 42 ⟨7, 7093, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19096. -/
noncomputable def v19096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 43 ⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19097. -/
noncomputable def v19097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7093 group7_7093_valid 44 ⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7094. -/
noncomputable def group7Mask7094 : List PatternKey := [⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094,
    2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 9, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 4, 12, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 5, 7, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 7,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 7, 12, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7094, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7094, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094,
    11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7094_valid : ∀ k ∈ group7Mask7094, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7094 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19098. -/
noncomputable def v19098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 0 ⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19099. -/
noncomputable def v19099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 1 ⟨7, 7094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19100. -/
noncomputable def v19100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 2 ⟨7, 7094, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19101. -/
noncomputable def v19101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 3 ⟨7, 7094, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19102. -/
noncomputable def v19102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 4 ⟨7, 7094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19103. -/
noncomputable def v19103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 5 ⟨7, 7094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19104. -/
noncomputable def v19104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 6 ⟨7, 7094, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19105. -/
noncomputable def v19105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 7 ⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19106. -/
noncomputable def v19106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 8 ⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19107. -/
noncomputable def v19107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 9 ⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19108. -/
noncomputable def v19108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 10 ⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19109. -/
noncomputable def v19109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 11 ⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19110. -/
noncomputable def v19110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 12 ⟨7, 7094, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19111. -/
noncomputable def v19111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 13 ⟨7, 7094, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19112. -/
noncomputable def v19112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 14 ⟨7, 7094, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19113. -/
noncomputable def v19113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 15 ⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19114. -/
noncomputable def v19114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 16 ⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19115. -/
noncomputable def v19115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 17 ⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19116. -/
noncomputable def v19116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 18 ⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19117. -/
noncomputable def v19117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 19 ⟨7, 7094, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19118. -/
noncomputable def v19118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 20 ⟨7, 7094, 4, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19119. -/
noncomputable def v19119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 21 ⟨7, 7094, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19120. -/
noncomputable def v19120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 22 ⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19121. -/
noncomputable def v19121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 23 ⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19122. -/
noncomputable def v19122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 24 ⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19123. -/
noncomputable def v19123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 25 ⟨7, 7094, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19124. -/
noncomputable def v19124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 26 ⟨7, 7094, 5, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19125. -/
noncomputable def v19125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 27 ⟨7, 7094, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19126. -/
noncomputable def v19126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 28 ⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19127. -/
noncomputable def v19127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 29 ⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19128. -/
noncomputable def v19128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 30 ⟨7, 7094, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19129. -/
noncomputable def v19129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 31 ⟨7, 7094, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19130. -/
noncomputable def v19130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 32 ⟨7, 7094, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19131. -/
noncomputable def v19131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 33 ⟨7, 7094, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19132. -/
noncomputable def v19132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 34 ⟨7, 7094, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19133. -/
noncomputable def v19133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 35 ⟨7, 7094, 8, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19134. -/
noncomputable def v19134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 36 ⟨7, 7094, 8, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19135. -/
noncomputable def v19135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 37 ⟨7, 7094, 8, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19136. -/
noncomputable def v19136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 38 ⟨7, 7094, 8, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19137. -/
noncomputable def v19137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 39 ⟨7, 7094, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19138. -/
noncomputable def v19138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 40 ⟨7, 7094, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19139. -/
noncomputable def v19139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 41 ⟨7, 7094, 9, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19140. -/
noncomputable def v19140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 42 ⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19141. -/
noncomputable def v19141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 43 ⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19142. -/
noncomputable def v19142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7094 group7_7094_valid 44 ⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19143. -/
noncomputable def v19143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 0 ⟨7, 7095, 0, 0, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19144. -/
noncomputable def v19144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 1 ⟨7, 7095, 0, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19145. -/
noncomputable def v19145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 2 ⟨7, 7095, 0, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19146. -/
noncomputable def v19146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 3 ⟨7, 7095, 0, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19147. -/
noncomputable def v19147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 4 ⟨7, 7095, 0, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19148. -/
noncomputable def v19148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 5 ⟨7, 7095, 0, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19149. -/
noncomputable def v19149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 6 ⟨7, 7095, 0, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19150. -/
noncomputable def v19150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 7 ⟨7, 7095, 0, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19151. -/
noncomputable def v19151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 8 ⟨7, 7095, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19152. -/
noncomputable def v19152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 9 ⟨7, 7095, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19153. -/
noncomputable def v19153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 10 ⟨7, 7095, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19154. -/
noncomputable def v19154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 11 ⟨7, 7095, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19155. -/
noncomputable def v19155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 12 ⟨7, 7095, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19156. -/
noncomputable def v19156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 13 ⟨7, 7095, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19157. -/
noncomputable def v19157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 14 ⟨7, 7095, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19158. -/
noncomputable def v19158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 15 ⟨7, 7095, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19159. -/
noncomputable def v19159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 16 ⟨7, 7095, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19160. -/
noncomputable def v19160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 17 ⟨7, 7095, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19161. -/
noncomputable def v19161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 18 ⟨7, 7095, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19162. -/
noncomputable def v19162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 19 ⟨7, 7095, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19163. -/
noncomputable def v19163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 20 ⟨7, 7095, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19164. -/
noncomputable def v19164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 21 ⟨7, 7095, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19165. -/
noncomputable def v19165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 22 ⟨7, 7095, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19166. -/
noncomputable def v19166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 23 ⟨7, 7095, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19167. -/
noncomputable def v19167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 24 ⟨7, 7095, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19168. -/
noncomputable def v19168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 25 ⟨7, 7095, 2, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19169. -/
noncomputable def v19169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 26 ⟨7, 7095, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19170. -/
noncomputable def v19170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 27 ⟨7, 7095, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19171. -/
noncomputable def v19171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 28 ⟨7, 7095, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19172. -/
noncomputable def v19172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 29 ⟨7, 7095, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19173. -/
noncomputable def v19173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 30 ⟨7, 7095, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19174. -/
noncomputable def v19174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 31 ⟨7, 7095, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19175. -/
noncomputable def v19175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 32 ⟨7, 7095, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19176. -/
noncomputable def v19176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 33 ⟨7, 7095, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19177. -/
noncomputable def v19177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 34 ⟨7, 7095, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19178. -/
noncomputable def v19178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 35 ⟨7, 7095, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19179. -/
noncomputable def v19179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 36 ⟨7, 7095, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19180. -/
noncomputable def v19180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 37 ⟨7, 7095, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19181. -/
noncomputable def v19181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 38 ⟨7, 7095, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19182. -/
noncomputable def v19182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 39 ⟨7, 7095, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19183. -/
noncomputable def v19183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 40 ⟨7, 7095, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19184. -/
noncomputable def v19184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 41 ⟨7, 7095, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19185. -/
noncomputable def v19185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 42 ⟨7, 7095, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19186. -/
noncomputable def v19186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 43 ⟨7, 7095, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19187. -/
noncomputable def v19187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 44 ⟨7, 7095, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19188. -/
noncomputable def v19188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 45 ⟨7, 7095, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19189. -/
noncomputable def v19189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 46 ⟨7, 7095, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19190. -/
noncomputable def v19190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 47 ⟨7, 7095, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19191. -/
noncomputable def v19191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 48 ⟨7, 7095, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19192. -/
noncomputable def v19192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 49 ⟨7, 7095, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19193. -/
noncomputable def v19193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 50 ⟨7, 7095, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19194. -/
noncomputable def v19194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 51 ⟨7, 7095, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19195. -/
noncomputable def v19195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 52 ⟨7, 7095, 11, 11, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19196. -/
noncomputable def v19196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 53 ⟨7, 7095, 11, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19197. -/
noncomputable def v19197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095
    EN.Certificate.ReplayTargetKeys.Mask0007095.keys7095_valid 54 ⟨7, 7095, 12, 12, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7100. -/
noncomputable def group7Mask7100 : List PatternKey := [⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 8, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100,
    4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 5, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 5, 9, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0,
    0]⟩, ⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7100, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 9,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 11, 11, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7100_valid : ∀ k ∈ group7Mask7100, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7100 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19198. -/
noncomputable def v19198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 0 ⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19199. -/
noncomputable def v19199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 1 ⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19200. -/
noncomputable def v19200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 2 ⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19201. -/
noncomputable def v19201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 3 ⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19202. -/
noncomputable def v19202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 4 ⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19203. -/
noncomputable def v19203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 5 ⟨7, 7100, 2, 8, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19204. -/
noncomputable def v19204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 6 ⟨7, 7100, 2, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19205. -/
noncomputable def v19205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 7 ⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19206. -/
noncomputable def v19206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 8 ⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19207. -/
noncomputable def v19207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 9 ⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19208. -/
noncomputable def v19208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 10 ⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19209. -/
noncomputable def v19209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 11 ⟨7, 7100, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19210. -/
noncomputable def v19210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 12 ⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19211. -/
noncomputable def v19211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 13 ⟨7, 7100, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19212. -/
noncomputable def v19212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 14 ⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19213. -/
noncomputable def v19213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 15 ⟨7, 7100, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19214. -/
noncomputable def v19214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 16 ⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19215. -/
noncomputable def v19215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 17 ⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19216. -/
noncomputable def v19216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 18 ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19217. -/
noncomputable def v19217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 19 ⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19218. -/
noncomputable def v19218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 20 ⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19219. -/
noncomputable def v19219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 21 ⟨7, 7100, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19220. -/
noncomputable def v19220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 22 ⟨7, 7100, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19221. -/
noncomputable def v19221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 23 ⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19222. -/
noncomputable def v19222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 24 ⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19223. -/
noncomputable def v19223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 25 ⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19224. -/
noncomputable def v19224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7100 group7_7100_valid 26 ⟨7, 7100, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7101. -/
noncomputable def group7Mask7101 : List PatternKey := [⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7101, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7101, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7101_valid : ∀ k ∈ group7Mask7101, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7101 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19225. -/
noncomputable def v19225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 0 ⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19226. -/
noncomputable def v19226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 1 ⟨7, 7101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19227. -/
noncomputable def v19227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 2 ⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19228. -/
noncomputable def v19228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 3 ⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19229. -/
noncomputable def v19229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 4 ⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19230. -/
noncomputable def v19230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 5 ⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19231. -/
noncomputable def v19231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 6 ⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19232. -/
noncomputable def v19232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 7 ⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19233. -/
noncomputable def v19233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 8 ⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19234. -/
noncomputable def v19234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 9 ⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19235. -/
noncomputable def v19235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 10 ⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19236. -/
noncomputable def v19236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 11 ⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19237. -/
noncomputable def v19237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 12 ⟨7, 7101, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19238. -/
noncomputable def v19238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 13 ⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19239. -/
noncomputable def v19239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 14 ⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19240. -/
noncomputable def v19240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 15 ⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19241. -/
noncomputable def v19241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 16 ⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19242. -/
noncomputable def v19242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 17 ⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19243. -/
noncomputable def v19243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 18 ⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19244. -/
noncomputable def v19244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 19 ⟨7, 7101, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19245. -/
noncomputable def v19245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 20 ⟨7, 7101, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19246. -/
noncomputable def v19246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 21 ⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19247. -/
noncomputable def v19247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 22 ⟨7, 7101, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19248. -/
noncomputable def v19248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 23 ⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19249. -/
noncomputable def v19249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 24 ⟨7, 7101, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19250. -/
noncomputable def v19250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 25 ⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19251. -/
noncomputable def v19251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 26 ⟨7, 7101, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19252. -/
noncomputable def v19252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 27 ⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19253. -/
noncomputable def v19253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 28 ⟨7, 7101, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19254. -/
noncomputable def v19254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 29 ⟨7, 7101, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19255. -/
noncomputable def v19255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 30 ⟨7, 7101, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19256. -/
noncomputable def v19256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 31 ⟨7, 7101, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19257. -/
noncomputable def v19257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 32 ⟨7, 7101, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19258. -/
noncomputable def v19258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7101 group7_7101_valid 33 ⟨7, 7101, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 7102. -/
noncomputable def group7Mask7102 : List PatternKey := [⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 1,
    5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 1, 9, #[0, 0,
    0, 0, 0, 0, 0]⟩, ⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩, ⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨
    7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102,
    2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 11, #[
    0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 4, 4, #[0, 0, 0,
    0, 0, 0, 0]⟩, ⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩, ⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 5,
    9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 7, 7, #[0,
    0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩, ⟨7, 7102, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 7, 12, #[0, 0, 0, 0, 0, 0, 0]
    ⟩, ⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    7102, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_7102_valid : ∀ k ∈ group7Mask7102, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (7102 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 19259. -/
noncomputable def v19259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 0 ⟨7, 7102, 1, 1, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19260. -/
noncomputable def v19260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 1 ⟨7, 7102, 1, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19261. -/
noncomputable def v19261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 2 ⟨7, 7102, 1, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19262. -/
noncomputable def v19262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 3 ⟨7, 7102, 1, 5, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19263. -/
noncomputable def v19263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 4 ⟨7, 7102, 1, 7, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19264. -/
noncomputable def v19264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 5 ⟨7, 7102, 1, 9, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19265. -/
noncomputable def v19265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 6 ⟨7, 7102, 1, 11, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19266. -/
noncomputable def v19266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 7 ⟨7, 7102, 2, 2, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19267. -/
noncomputable def v19267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 8 ⟨7, 7102, 2, 3, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19268. -/
noncomputable def v19268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 9 ⟨7, 7102, 2, 4, #[0, 0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19269. -/
noncomputable def v19269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 10 ⟨7, 7102, 2, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19270. -/
noncomputable def v19270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 11 ⟨7, 7102, 2, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19271. -/
noncomputable def v19271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 12 ⟨7, 7102, 2, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19272. -/
noncomputable def v19272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 13 ⟨7, 7102, 2, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19273. -/
noncomputable def v19273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 14 ⟨7, 7102, 2, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19274. -/
noncomputable def v19274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 15 ⟨7, 7102, 2, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19275. -/
noncomputable def v19275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 16 ⟨7, 7102, 4, 4, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19276. -/
noncomputable def v19276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 17 ⟨7, 7102, 4, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19277. -/
noncomputable def v19277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 18 ⟨7, 7102, 4, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19278. -/
noncomputable def v19278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 19 ⟨7, 7102, 4, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19279. -/
noncomputable def v19279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 20 ⟨7, 7102, 4, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19280. -/
noncomputable def v19280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 21 ⟨7, 7102, 5, 5, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19281. -/
noncomputable def v19281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 22 ⟨7, 7102, 5, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19282. -/
noncomputable def v19282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 23 ⟨7, 7102, 5, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19283. -/
noncomputable def v19283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 24 ⟨7, 7102, 5, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19284. -/
noncomputable def v19284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 25 ⟨7, 7102, 7, 7, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19285. -/
noncomputable def v19285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 26 ⟨7, 7102, 7, 8, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19286. -/
noncomputable def v19286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 27 ⟨7, 7102, 7, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19287. -/
noncomputable def v19287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 28 ⟨7, 7102, 7, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19288. -/
noncomputable def v19288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 29 ⟨7, 7102, 7, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19289. -/
noncomputable def v19289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 30 ⟨7, 7102, 9, 9, #[0, 0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19290. -/
noncomputable def v19290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 31 ⟨7, 7102, 9, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19291. -/
noncomputable def v19291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 32 ⟨7, 7102, 11, 11, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 19292. -/
noncomputable def v19292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask7102 group7_7102_valid 33 ⟨7, 7102, 11, 12, #[0, 0, 0, 0, 0, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
