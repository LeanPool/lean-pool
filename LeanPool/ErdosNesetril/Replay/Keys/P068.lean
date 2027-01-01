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
/-- The canonical keys on 7 active vertices and adjacency mask 120702. -/
noncomputable def group7Mask120702 : List PatternKey := [⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120702, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120702, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120702, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120702_valid : ∀ k ∈ group7Mask120702, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120702 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41637. -/
noncomputable def v41637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 0 ⟨7, 120702, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41638. -/
noncomputable def v41638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 1 ⟨7, 120702, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41639. -/
noncomputable def v41639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 2 ⟨7, 120702, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41640. -/
noncomputable def v41640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 3 ⟨7, 120702, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41641. -/
noncomputable def v41641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 4 ⟨7, 120702, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41642. -/
noncomputable def v41642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 5 ⟨7, 120702, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41643. -/
noncomputable def v41643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 6 ⟨7, 120702, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41644. -/
noncomputable def v41644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 7 ⟨7, 120702, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41645. -/
noncomputable def v41645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 8 ⟨7, 120702, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41646. -/
noncomputable def v41646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 9 ⟨7, 120702, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41647. -/
noncomputable def v41647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 10 ⟨7, 120702, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41648. -/
noncomputable def v41648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 11 ⟨7, 120702, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41649. -/
noncomputable def v41649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 12 ⟨7, 120702, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41650. -/
noncomputable def v41650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 13 ⟨7, 120702, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41651. -/
noncomputable def v41651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 14 ⟨7, 120702, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41652. -/
noncomputable def v41652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 15 ⟨7, 120702, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41653. -/
noncomputable def v41653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 16 ⟨7, 120702, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41654. -/
noncomputable def v41654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 17 ⟨7, 120702, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41655. -/
noncomputable def v41655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 18 ⟨7, 120702, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41656. -/
noncomputable def v41656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 19 ⟨7, 120702, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41657. -/
noncomputable def v41657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 20 ⟨7, 120702, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41658. -/
noncomputable def v41658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 21 ⟨7, 120702, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41659. -/
noncomputable def v41659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 22 ⟨7, 120702, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41660. -/
noncomputable def v41660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 23 ⟨7, 120702, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41661. -/
noncomputable def v41661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 24 ⟨7, 120702, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41662. -/
noncomputable def v41662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 25 ⟨7, 120702, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41663. -/
noncomputable def v41663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 26 ⟨7, 120702, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41664. -/
noncomputable def v41664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 27 ⟨7, 120702, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41665. -/
noncomputable def v41665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 28 ⟨7, 120702, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41666. -/
noncomputable def v41666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 29 ⟨7, 120702, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41667. -/
noncomputable def v41667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 30 ⟨7, 120702, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41668. -/
noncomputable def v41668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 31 ⟨7, 120702, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41669. -/
noncomputable def v41669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 32 ⟨7, 120702, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41670. -/
noncomputable def v41670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 33 ⟨7, 120702, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41671. -/
noncomputable def v41671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 34 ⟨7, 120702, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41672. -/
noncomputable def v41672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 35 ⟨7, 120702, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41673. -/
noncomputable def v41673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 36 ⟨7, 120702, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41674. -/
noncomputable def v41674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 37 ⟨7, 120702, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41675. -/
noncomputable def v41675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 38 ⟨7, 120702, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41676. -/
noncomputable def v41676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 39 ⟨7, 120702, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41677. -/
noncomputable def v41677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 40 ⟨7, 120702, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41678. -/
noncomputable def v41678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 41 ⟨7, 120702, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41679. -/
noncomputable def v41679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 42 ⟨7, 120702, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41680. -/
noncomputable def v41680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 43 ⟨7, 120702, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41681. -/
noncomputable def v41681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 44 ⟨7, 120702, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41682. -/
noncomputable def v41682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 45 ⟨7, 120702, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41683. -/
noncomputable def v41683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 46 ⟨7, 120702, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41684. -/
noncomputable def v41684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 47 ⟨7, 120702, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41685. -/
noncomputable def v41685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 48 ⟨7, 120702, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41686. -/
noncomputable def v41686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 49 ⟨7, 120702, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41687. -/
noncomputable def v41687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 50 ⟨7, 120702, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41688. -/
noncomputable def v41688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 51 ⟨7, 120702, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41689. -/
noncomputable def v41689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 52 ⟨7, 120702, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41690. -/
noncomputable def v41690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 53 ⟨7, 120702, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41691. -/
noncomputable def v41691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 54 ⟨7, 120702, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41692. -/
noncomputable def v41692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 55 ⟨7, 120702, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41693. -/
noncomputable def v41693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 56 ⟨7, 120702, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41694. -/
noncomputable def v41694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 57 ⟨7, 120702, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41695. -/
noncomputable def v41695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 58 ⟨7, 120702, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41696. -/
noncomputable def v41696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 59 ⟨7, 120702, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41697. -/
noncomputable def v41697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 60 ⟨7, 120702, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41698. -/
noncomputable def v41698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 61 ⟨7, 120702, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41699. -/
noncomputable def v41699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 62 ⟨7, 120702, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41700. -/
noncomputable def v41700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 63 ⟨7, 120702, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41701. -/
noncomputable def v41701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 64 ⟨7, 120702, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41702. -/
noncomputable def v41702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 65 ⟨7, 120702, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41703. -/
noncomputable def v41703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 66 ⟨7, 120702, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41704. -/
noncomputable def v41704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 67 ⟨7, 120702, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41705. -/
noncomputable def v41705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 68 ⟨7, 120702, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41706. -/
noncomputable def v41706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 69 ⟨7, 120702, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41707. -/
noncomputable def v41707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 70 ⟨7, 120702, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41708. -/
noncomputable def v41708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 71 ⟨7, 120702, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41709. -/
noncomputable def v41709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 72 ⟨7, 120702, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41710. -/
noncomputable def v41710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 73 ⟨7, 120702, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41711. -/
noncomputable def v41711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 74 ⟨7, 120702, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41712. -/
noncomputable def v41712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 75 ⟨7, 120702, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41713. -/
noncomputable def v41713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 76 ⟨7, 120702, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41714. -/
noncomputable def v41714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 77 ⟨7, 120702, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41715. -/
noncomputable def v41715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 78 ⟨7, 120702, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41716. -/
noncomputable def v41716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 79 ⟨7, 120702, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41717. -/
noncomputable def v41717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 80 ⟨7, 120702, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41718. -/
noncomputable def v41718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 81 ⟨7, 120702, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41719. -/
noncomputable def v41719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 82 ⟨7, 120702, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41720. -/
noncomputable def v41720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 83 ⟨7, 120702, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41721. -/
noncomputable def v41721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 84 ⟨7, 120702, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41722. -/
noncomputable def v41722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 85 ⟨7, 120702, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41723. -/
noncomputable def v41723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 86 ⟨7, 120702, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41724. -/
noncomputable def v41724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 87 ⟨7, 120702, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41725. -/
noncomputable def v41725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 88 ⟨7, 120702, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41726. -/
noncomputable def v41726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 89 ⟨7, 120702, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41727. -/
noncomputable def v41727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120702 group7_120702_valid 90 ⟨7, 120702, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120703. -/
noncomputable def group7Mask120703 : List PatternKey := [⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120703, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120703_valid : ∀ k ∈ group7Mask120703, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120703 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41728. -/
noncomputable def v41728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 0 ⟨7, 120703, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41729. -/
noncomputable def v41729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 1 ⟨7, 120703, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41730. -/
noncomputable def v41730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 2 ⟨7, 120703, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41731. -/
noncomputable def v41731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 3 ⟨7, 120703, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41732. -/
noncomputable def v41732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 4 ⟨7, 120703, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41733. -/
noncomputable def v41733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 5 ⟨7, 120703, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41734. -/
noncomputable def v41734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 6 ⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41735. -/
noncomputable def v41735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 7 ⟨7, 120703, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41736. -/
noncomputable def v41736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 8 ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41737. -/
noncomputable def v41737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 9 ⟨7, 120703, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41738. -/
noncomputable def v41738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 10 ⟨7, 120703, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41739. -/
noncomputable def v41739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 11 ⟨7, 120703, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41740. -/
noncomputable def v41740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 12 ⟨7, 120703, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41741. -/
noncomputable def v41741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 13 ⟨7, 120703, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41742. -/
noncomputable def v41742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 14 ⟨7, 120703, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41743. -/
noncomputable def v41743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 15 ⟨7, 120703, 1, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41744. -/
noncomputable def v41744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 16 ⟨7, 120703, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41745. -/
noncomputable def v41745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 17 ⟨7, 120703, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41746. -/
noncomputable def v41746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 18 ⟨7, 120703, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41747. -/
noncomputable def v41747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 19 ⟨7, 120703, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41748. -/
noncomputable def v41748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 20 ⟨7, 120703, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41749. -/
noncomputable def v41749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 21 ⟨7, 120703, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41750. -/
noncomputable def v41750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 22 ⟨7, 120703, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41751. -/
noncomputable def v41751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 23 ⟨7, 120703, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41752. -/
noncomputable def v41752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 24 ⟨7, 120703, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41753. -/
noncomputable def v41753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 25 ⟨7, 120703, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41754. -/
noncomputable def v41754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 26 ⟨7, 120703, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41755. -/
noncomputable def v41755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 27 ⟨7, 120703, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41756. -/
noncomputable def v41756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 28 ⟨7, 120703, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41757. -/
noncomputable def v41757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 29 ⟨7, 120703, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41758. -/
noncomputable def v41758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 30 ⟨7, 120703, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41759. -/
noncomputable def v41759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 31 ⟨7, 120703, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41760. -/
noncomputable def v41760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 32 ⟨7, 120703, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41761. -/
noncomputable def v41761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 33 ⟨7, 120703, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41762. -/
noncomputable def v41762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 34 ⟨7, 120703, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41763. -/
noncomputable def v41763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 35 ⟨7, 120703, 2, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41764. -/
noncomputable def v41764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 36 ⟨7, 120703, 2, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41765. -/
noncomputable def v41765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 37 ⟨7, 120703, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41766. -/
noncomputable def v41766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 38 ⟨7, 120703, 2, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41767. -/
noncomputable def v41767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 39 ⟨7, 120703, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41768. -/
noncomputable def v41768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 40 ⟨7, 120703, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41769. -/
noncomputable def v41769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 41 ⟨7, 120703, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41770. -/
noncomputable def v41770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 42 ⟨7, 120703, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41771. -/
noncomputable def v41771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 43 ⟨7, 120703, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41772. -/
noncomputable def v41772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 44 ⟨7, 120703, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41773. -/
noncomputable def v41773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 45 ⟨7, 120703, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41774. -/
noncomputable def v41774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 46 ⟨7, 120703, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41775. -/
noncomputable def v41775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 47 ⟨7, 120703, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41776. -/
noncomputable def v41776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 48 ⟨7, 120703, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41777. -/
noncomputable def v41777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 49 ⟨7, 120703, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41778. -/
noncomputable def v41778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 50 ⟨7, 120703, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41779. -/
noncomputable def v41779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 51 ⟨7, 120703, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41780. -/
noncomputable def v41780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 52 ⟨7, 120703, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41781. -/
noncomputable def v41781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 53 ⟨7, 120703, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41782. -/
noncomputable def v41782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 54 ⟨7, 120703, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41783. -/
noncomputable def v41783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 55 ⟨7, 120703, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41784. -/
noncomputable def v41784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 56 ⟨7, 120703, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41785. -/
noncomputable def v41785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 57 ⟨7, 120703, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41786. -/
noncomputable def v41786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 58 ⟨7, 120703, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41787. -/
noncomputable def v41787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 59 ⟨7, 120703, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41788. -/
noncomputable def v41788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 60 ⟨7, 120703, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41789. -/
noncomputable def v41789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 61 ⟨7, 120703, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41790. -/
noncomputable def v41790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 62 ⟨7, 120703, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41791. -/
noncomputable def v41791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 63 ⟨7, 120703, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41792. -/
noncomputable def v41792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 64 ⟨7, 120703, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41793. -/
noncomputable def v41793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 65 ⟨7, 120703, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41794. -/
noncomputable def v41794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 66 ⟨7, 120703, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41795. -/
noncomputable def v41795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 67 ⟨7, 120703, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41796. -/
noncomputable def v41796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 68 ⟨7, 120703, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41797. -/
noncomputable def v41797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 69 ⟨7, 120703, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41798. -/
noncomputable def v41798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 70 ⟨7, 120703, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41799. -/
noncomputable def v41799 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 71 ⟨7, 120703, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41800. -/
noncomputable def v41800 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 72 ⟨7, 120703, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41801. -/
noncomputable def v41801 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 73 ⟨7, 120703, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41802. -/
noncomputable def v41802 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 74 ⟨7, 120703, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41803. -/
noncomputable def v41803 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 75 ⟨7, 120703, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41804. -/
noncomputable def v41804 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 76 ⟨7, 120703, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41805. -/
noncomputable def v41805 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 77 ⟨7, 120703, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41806. -/
noncomputable def v41806 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 78 ⟨7, 120703, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41807. -/
noncomputable def v41807 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 79 ⟨7, 120703, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41808. -/
noncomputable def v41808 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 80 ⟨7, 120703, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41809. -/
noncomputable def v41809 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 81 ⟨7, 120703, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41810. -/
noncomputable def v41810 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 82 ⟨7, 120703, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41811. -/
noncomputable def v41811 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 83 ⟨7, 120703, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41812. -/
noncomputable def v41812 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 84 ⟨7, 120703, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41813. -/
noncomputable def v41813 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 85 ⟨7, 120703, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41814. -/
noncomputable def v41814 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 86 ⟨7, 120703, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41815. -/
noncomputable def v41815 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 87 ⟨7, 120703, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41816. -/
noncomputable def v41816 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 88 ⟨7, 120703, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41817. -/
noncomputable def v41817 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 89 ⟨7, 120703, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41818. -/
noncomputable def v41818 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 90 ⟨7, 120703, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41819. -/
noncomputable def v41819 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 91 ⟨7, 120703, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41820. -/
noncomputable def v41820 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 92 ⟨7, 120703, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41821. -/
noncomputable def v41821 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 93 ⟨7, 120703, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41822. -/
noncomputable def v41822 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 94 ⟨7, 120703, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41823. -/
noncomputable def v41823 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 95 ⟨7, 120703, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41824. -/
noncomputable def v41824 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 96 ⟨7, 120703, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41825. -/
noncomputable def v41825 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 97 ⟨7, 120703, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41826. -/
noncomputable def v41826 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 98 ⟨7, 120703, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41827. -/
noncomputable def v41827 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 99 ⟨7, 120703, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41828. -/
noncomputable def v41828 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 100 ⟨7, 120703, 14, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41829. -/
noncomputable def v41829 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 101 ⟨7, 120703, 14, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41830. -/
noncomputable def v41830 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 102 ⟨7, 120703, 15, 15, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41831. -/
noncomputable def v41831 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 103 ⟨7, 120703, 15, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41832. -/
noncomputable def v41832 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120703 group7_120703_valid 104 ⟨7, 120703, 16, 16, #[0, 0, 0,
    0, 0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120830. -/
noncomputable def group7Mask120830 : List PatternKey := [⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120830_valid : ∀ k ∈ group7Mask120830, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120830 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41833. -/
noncomputable def v41833 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 0 ⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41834. -/
noncomputable def v41834 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 1 ⟨7, 120830, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41835. -/
noncomputable def v41835 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 2 ⟨7, 120830, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41836. -/
noncomputable def v41836 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 3 ⟨7, 120830, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41837. -/
noncomputable def v41837 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 4 ⟨7, 120830, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41838. -/
noncomputable def v41838 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 5 ⟨7, 120830, 1, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41839. -/
noncomputable def v41839 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 6 ⟨7, 120830, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41840. -/
noncomputable def v41840 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 7 ⟨7, 120830, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41841. -/
noncomputable def v41841 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 8 ⟨7, 120830, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41842. -/
noncomputable def v41842 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 9 ⟨7, 120830, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41843. -/
noncomputable def v41843 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 10 ⟨7, 120830, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41844. -/
noncomputable def v41844 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 11 ⟨7, 120830, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41845. -/
noncomputable def v41845 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 12 ⟨7, 120830, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41846. -/
noncomputable def v41846 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 13 ⟨7, 120830, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41847. -/
noncomputable def v41847 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 14 ⟨7, 120830, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41848. -/
noncomputable def v41848 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 15 ⟨7, 120830, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41849. -/
noncomputable def v41849 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 16 ⟨7, 120830, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41850. -/
noncomputable def v41850 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 17 ⟨7, 120830, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41851. -/
noncomputable def v41851 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 18 ⟨7, 120830, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41852. -/
noncomputable def v41852 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 19 ⟨7, 120830, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41853. -/
noncomputable def v41853 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 20 ⟨7, 120830, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41854. -/
noncomputable def v41854 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 21 ⟨7, 120830, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41855. -/
noncomputable def v41855 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 22 ⟨7, 120830, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41856. -/
noncomputable def v41856 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 23 ⟨7, 120830, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41857. -/
noncomputable def v41857 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 24 ⟨7, 120830, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41858. -/
noncomputable def v41858 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 25 ⟨7, 120830, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41859. -/
noncomputable def v41859 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 26 ⟨7, 120830, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41860. -/
noncomputable def v41860 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 27 ⟨7, 120830, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41861. -/
noncomputable def v41861 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 28 ⟨7, 120830, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41862. -/
noncomputable def v41862 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 29 ⟨7, 120830, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41863. -/
noncomputable def v41863 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 30 ⟨7, 120830, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41864. -/
noncomputable def v41864 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 31 ⟨7, 120830, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41865. -/
noncomputable def v41865 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 32 ⟨7, 120830, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41866. -/
noncomputable def v41866 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120830 group7_120830_valid 33 ⟨7, 120830, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 120831. -/
noncomputable def group7Mask120831 : List PatternKey := [⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 120831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120831, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    120831, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_120831_valid : ∀ k ∈ group7Mask120831, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (120831 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41867. -/
noncomputable def v41867 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 0 ⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41868. -/
noncomputable def v41868 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 1 ⟨7, 120831, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41869. -/
noncomputable def v41869 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 2 ⟨7, 120831, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41870. -/
noncomputable def v41870 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 3 ⟨7, 120831, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41871. -/
noncomputable def v41871 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 4 ⟨7, 120831, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41872. -/
noncomputable def v41872 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 5 ⟨7, 120831, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41873. -/
noncomputable def v41873 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 6 ⟨7, 120831, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41874. -/
noncomputable def v41874 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 7 ⟨7, 120831, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41875. -/
noncomputable def v41875 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 8 ⟨7, 120831, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41876. -/
noncomputable def v41876 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 9 ⟨7, 120831, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41877. -/
noncomputable def v41877 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 10 ⟨7, 120831, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41878. -/
noncomputable def v41878 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 11 ⟨7, 120831, 1, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41879. -/
noncomputable def v41879 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 12 ⟨7, 120831, 1, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41880. -/
noncomputable def v41880 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 13 ⟨7, 120831, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41881. -/
noncomputable def v41881 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 14 ⟨7, 120831, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41882. -/
noncomputable def v41882 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 15 ⟨7, 120831, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41883. -/
noncomputable def v41883 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 16 ⟨7, 120831, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41884. -/
noncomputable def v41884 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 17 ⟨7, 120831, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41885. -/
noncomputable def v41885 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 18 ⟨7, 120831, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41886. -/
noncomputable def v41886 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 19 ⟨7, 120831, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41887. -/
noncomputable def v41887 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 20 ⟨7, 120831, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41888. -/
noncomputable def v41888 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 21 ⟨7, 120831, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41889. -/
noncomputable def v41889 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 22 ⟨7, 120831, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41890. -/
noncomputable def v41890 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 23 ⟨7, 120831, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41891. -/
noncomputable def v41891 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 24 ⟨7, 120831, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41892. -/
noncomputable def v41892 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 25 ⟨7, 120831, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41893. -/
noncomputable def v41893 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 26 ⟨7, 120831, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41894. -/
noncomputable def v41894 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 27 ⟨7, 120831, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41895. -/
noncomputable def v41895 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 28 ⟨7, 120831, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41896. -/
noncomputable def v41896 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 29 ⟨7, 120831, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41897. -/
noncomputable def v41897 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 30 ⟨7, 120831, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41898. -/
noncomputable def v41898 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 31 ⟨7, 120831, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41899. -/
noncomputable def v41899 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 32 ⟨7, 120831, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41900. -/
noncomputable def v41900 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 33 ⟨7, 120831, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41901. -/
noncomputable def v41901 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 34 ⟨7, 120831, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41902. -/
noncomputable def v41902 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 35 ⟨7, 120831, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41903. -/
noncomputable def v41903 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 36 ⟨7, 120831, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41904. -/
noncomputable def v41904 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 37 ⟨7, 120831, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41905. -/
noncomputable def v41905 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 38 ⟨7, 120831, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41906. -/
noncomputable def v41906 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask120831 group7_120831_valid 39 ⟨7, 120831, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122616. -/
noncomputable def group7Mask122616 : List PatternKey := [⟨7, 122616, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122616, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122616, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122616, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122616_valid : ∀ k ∈ group7Mask122616, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122616 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41907. -/
noncomputable def v41907 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 0 ⟨7, 122616, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41908. -/
noncomputable def v41908 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 1 ⟨7, 122616, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41909. -/
noncomputable def v41909 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 2 ⟨7, 122616, 3, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41910. -/
noncomputable def v41910 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 3 ⟨7, 122616, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41911. -/
noncomputable def v41911 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 4 ⟨7, 122616, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41912. -/
noncomputable def v41912 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 5 ⟨7, 122616, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41913. -/
noncomputable def v41913 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 6 ⟨7, 122616, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41914. -/
noncomputable def v41914 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 7 ⟨7, 122616, 6, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41915. -/
noncomputable def v41915 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 8 ⟨7, 122616, 6, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41916. -/
noncomputable def v41916 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 9 ⟨7, 122616, 6, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41917. -/
noncomputable def v41917 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 10 ⟨7, 122616, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41918. -/
noncomputable def v41918 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 11 ⟨7, 122616, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41919. -/
noncomputable def v41919 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 12 ⟨7, 122616, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41920. -/
noncomputable def v41920 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 13 ⟨7, 122616, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41921. -/
noncomputable def v41921 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 14 ⟨7, 122616, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41922. -/
noncomputable def v41922 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 15 ⟨7, 122616, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41923. -/
noncomputable def v41923 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122616 group7_122616_valid 16 ⟨7, 122616, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122617. -/
noncomputable def group7Mask122617 : List PatternKey := [⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122617, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122617, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122617_valid : ∀ k ∈ group7Mask122617, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122617 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41924. -/
noncomputable def v41924 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 0 ⟨7, 122617, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41925. -/
noncomputable def v41925 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 1 ⟨7, 122617, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41926. -/
noncomputable def v41926 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 2 ⟨7, 122617, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41927. -/
noncomputable def v41927 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 3 ⟨7, 122617, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41928. -/
noncomputable def v41928 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 4 ⟨7, 122617, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41929. -/
noncomputable def v41929 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 5 ⟨7, 122617, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41930. -/
noncomputable def v41930 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 6 ⟨7, 122617, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41931. -/
noncomputable def v41931 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 7 ⟨7, 122617, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41932. -/
noncomputable def v41932 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 8 ⟨7, 122617, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41933. -/
noncomputable def v41933 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 9 ⟨7, 122617, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41934. -/
noncomputable def v41934 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 10 ⟨7, 122617, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41935. -/
noncomputable def v41935 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 11 ⟨7, 122617, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41936. -/
noncomputable def v41936 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 12 ⟨7, 122617, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41937. -/
noncomputable def v41937 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 13 ⟨7, 122617, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41938. -/
noncomputable def v41938 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 14 ⟨7, 122617, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41939. -/
noncomputable def v41939 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 15 ⟨7, 122617, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41940. -/
noncomputable def v41940 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 16 ⟨7, 122617, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41941. -/
noncomputable def v41941 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 17 ⟨7, 122617, 4, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41942. -/
noncomputable def v41942 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 18 ⟨7, 122617, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41943. -/
noncomputable def v41943 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 19 ⟨7, 122617, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41944. -/
noncomputable def v41944 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 20 ⟨7, 122617, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41945. -/
noncomputable def v41945 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 21 ⟨7, 122617, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41946. -/
noncomputable def v41946 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 22 ⟨7, 122617, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41947. -/
noncomputable def v41947 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 23 ⟨7, 122617, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41948. -/
noncomputable def v41948 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 24 ⟨7, 122617, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41949. -/
noncomputable def v41949 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 25 ⟨7, 122617, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41950. -/
noncomputable def v41950 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 26 ⟨7, 122617, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41951. -/
noncomputable def v41951 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 27 ⟨7, 122617, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41952. -/
noncomputable def v41952 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 28 ⟨7, 122617, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41953. -/
noncomputable def v41953 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 29 ⟨7, 122617, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41954. -/
noncomputable def v41954 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 30 ⟨7, 122617, 6, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41955. -/
noncomputable def v41955 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 31 ⟨7, 122617, 6, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41956. -/
noncomputable def v41956 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 32 ⟨7, 122617, 6, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41957. -/
noncomputable def v41957 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 33 ⟨7, 122617, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41958. -/
noncomputable def v41958 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 34 ⟨7, 122617, 6, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41959. -/
noncomputable def v41959 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 35 ⟨7, 122617, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41960. -/
noncomputable def v41960 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 36 ⟨7, 122617, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41961. -/
noncomputable def v41961 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 37 ⟨7, 122617, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41962. -/
noncomputable def v41962 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 38 ⟨7, 122617, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41963. -/
noncomputable def v41963 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 39 ⟨7, 122617, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41964. -/
noncomputable def v41964 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 40 ⟨7, 122617, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41965. -/
noncomputable def v41965 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 41 ⟨7, 122617, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41966. -/
noncomputable def v41966 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 42 ⟨7, 122617, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41967. -/
noncomputable def v41967 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 43 ⟨7, 122617, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41968. -/
noncomputable def v41968 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 44 ⟨7, 122617, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41969. -/
noncomputable def v41969 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 45 ⟨7, 122617, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41970. -/
noncomputable def v41970 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 46 ⟨7, 122617, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41971. -/
noncomputable def v41971 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 47 ⟨7, 122617, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41972. -/
noncomputable def v41972 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 48 ⟨7, 122617, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41973. -/
noncomputable def v41973 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 49 ⟨7, 122617, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41974. -/
noncomputable def v41974 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122617 group7_122617_valid 50 ⟨7, 122617, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122619. -/
noncomputable def group7Mask122619 : List PatternKey := [⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122619, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122619_valid : ∀ k ∈ group7Mask122619, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122619 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 41975. -/
noncomputable def v41975 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 0 ⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41976. -/
noncomputable def v41976 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 1 ⟨7, 122619, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41977. -/
noncomputable def v41977 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 2 ⟨7, 122619, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41978. -/
noncomputable def v41978 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 3 ⟨7, 122619, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41979. -/
noncomputable def v41979 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 4 ⟨7, 122619, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41980. -/
noncomputable def v41980 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 5 ⟨7, 122619, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41981. -/
noncomputable def v41981 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 6 ⟨7, 122619, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41982. -/
noncomputable def v41982 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 7 ⟨7, 122619, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41983. -/
noncomputable def v41983 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 8 ⟨7, 122619, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41984. -/
noncomputable def v41984 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 9 ⟨7, 122619, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41985. -/
noncomputable def v41985 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 10 ⟨7, 122619, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41986. -/
noncomputable def v41986 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 11 ⟨7, 122619, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41987. -/
noncomputable def v41987 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 12 ⟨7, 122619, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41988. -/
noncomputable def v41988 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 13 ⟨7, 122619, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41989. -/
noncomputable def v41989 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 14 ⟨7, 122619, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41990. -/
noncomputable def v41990 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 15 ⟨7, 122619, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41991. -/
noncomputable def v41991 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 16 ⟨7, 122619, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41992. -/
noncomputable def v41992 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 17 ⟨7, 122619, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41993. -/
noncomputable def v41993 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 18 ⟨7, 122619, 3, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41994. -/
noncomputable def v41994 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 19 ⟨7, 122619, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41995. -/
noncomputable def v41995 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 20 ⟨7, 122619, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41996. -/
noncomputable def v41996 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 21 ⟨7, 122619, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41997. -/
noncomputable def v41997 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 22 ⟨7, 122619, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41998. -/
noncomputable def v41998 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 23 ⟨7, 122619, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 41999. -/
noncomputable def v41999 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 24 ⟨7, 122619, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42000. -/
noncomputable def v42000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 25 ⟨7, 122619, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42001. -/
noncomputable def v42001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 26 ⟨7, 122619, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42002. -/
noncomputable def v42002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 27 ⟨7, 122619, 5, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42003. -/
noncomputable def v42003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 28 ⟨7, 122619, 5, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42004. -/
noncomputable def v42004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 29 ⟨7, 122619, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42005. -/
noncomputable def v42005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 30 ⟨7, 122619, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42006. -/
noncomputable def v42006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 31 ⟨7, 122619, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42007. -/
noncomputable def v42007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 32 ⟨7, 122619, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42008. -/
noncomputable def v42008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 33 ⟨7, 122619, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42009. -/
noncomputable def v42009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 34 ⟨7, 122619, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42010. -/
noncomputable def v42010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 35 ⟨7, 122619, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42011. -/
noncomputable def v42011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 36 ⟨7, 122619, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42012. -/
noncomputable def v42012 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 37 ⟨7, 122619, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42013. -/
noncomputable def v42013 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 38 ⟨7, 122619, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42014. -/
noncomputable def v42014 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 39 ⟨7, 122619, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42015. -/
noncomputable def v42015 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 40 ⟨7, 122619, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42016. -/
noncomputable def v42016 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 41 ⟨7, 122619, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42017. -/
noncomputable def v42017 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 42 ⟨7, 122619, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42018. -/
noncomputable def v42018 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 43 ⟨7, 122619, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42019. -/
noncomputable def v42019 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 44 ⟨7, 122619, 7, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42020. -/
noncomputable def v42020 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 45 ⟨7, 122619, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42021. -/
noncomputable def v42021 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 46 ⟨7, 122619, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42022. -/
noncomputable def v42022 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 47 ⟨7, 122619, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42023. -/
noncomputable def v42023 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 48 ⟨7, 122619, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42024. -/
noncomputable def v42024 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 49 ⟨7, 122619, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42025. -/
noncomputable def v42025 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 50 ⟨7, 122619, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42026. -/
noncomputable def v42026 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 51 ⟨7, 122619, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42027. -/
noncomputable def v42027 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 52 ⟨7, 122619, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42028. -/
noncomputable def v42028 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 53 ⟨7, 122619, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42029. -/
noncomputable def v42029 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 54 ⟨7, 122619, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42030. -/
noncomputable def v42030 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 55 ⟨7, 122619, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42031. -/
noncomputable def v42031 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122619 group7_122619_valid 56 ⟨7, 122619, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122623. -/
noncomputable def group7Mask122623 : List PatternKey := [⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122623, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122623_valid : ∀ k ∈ group7Mask122623, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122623 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42032. -/
noncomputable def v42032 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 0 ⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42033. -/
noncomputable def v42033 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 1 ⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42034. -/
noncomputable def v42034 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 2 ⟨7, 122623, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42035. -/
noncomputable def v42035 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 3 ⟨7, 122623, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42036. -/
noncomputable def v42036 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 4 ⟨7, 122623, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42037. -/
noncomputable def v42037 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 5 ⟨7, 122623, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42038. -/
noncomputable def v42038 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 6 ⟨7, 122623, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42039. -/
noncomputable def v42039 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 7 ⟨7, 122623, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42040. -/
noncomputable def v42040 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 8 ⟨7, 122623, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42041. -/
noncomputable def v42041 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 9 ⟨7, 122623, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42042. -/
noncomputable def v42042 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 10 ⟨7, 122623, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42043. -/
noncomputable def v42043 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 11 ⟨7, 122623, 3, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42044. -/
noncomputable def v42044 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 12 ⟨7, 122623, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42045. -/
noncomputable def v42045 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 13 ⟨7, 122623, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42046. -/
noncomputable def v42046 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 14 ⟨7, 122623, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42047. -/
noncomputable def v42047 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 15 ⟨7, 122623, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42048. -/
noncomputable def v42048 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 16 ⟨7, 122623, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42049. -/
noncomputable def v42049 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 17 ⟨7, 122623, 6, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42050. -/
noncomputable def v42050 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 18 ⟨7, 122623, 6, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42051. -/
noncomputable def v42051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 19 ⟨7, 122623, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42052. -/
noncomputable def v42052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 20 ⟨7, 122623, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42053. -/
noncomputable def v42053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 21 ⟨7, 122623, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42054. -/
noncomputable def v42054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 22 ⟨7, 122623, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42055. -/
noncomputable def v42055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 23 ⟨7, 122623, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42056. -/
noncomputable def v42056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 24 ⟨7, 122623, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42057. -/
noncomputable def v42057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122623 group7_122623_valid 25 ⟨7, 122623, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122681. -/
noncomputable def group7Mask122681 : List PatternKey := [⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122681, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122681, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122681_valid : ∀ k ∈ group7Mask122681, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122681 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42058. -/
noncomputable def v42058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 0 ⟨7, 122681, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42059. -/
noncomputable def v42059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 1 ⟨7, 122681, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42060. -/
noncomputable def v42060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 2 ⟨7, 122681, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42061. -/
noncomputable def v42061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 3 ⟨7, 122681, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42062. -/
noncomputable def v42062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 4 ⟨7, 122681, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42063. -/
noncomputable def v42063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 5 ⟨7, 122681, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42064. -/
noncomputable def v42064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 6 ⟨7, 122681, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42065. -/
noncomputable def v42065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 7 ⟨7, 122681, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42066. -/
noncomputable def v42066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 8 ⟨7, 122681, 3, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42067. -/
noncomputable def v42067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 9 ⟨7, 122681, 3, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42068. -/
noncomputable def v42068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 10 ⟨7, 122681, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42069. -/
noncomputable def v42069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 11 ⟨7, 122681, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42070. -/
noncomputable def v42070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 12 ⟨7, 122681, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42071. -/
noncomputable def v42071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 13 ⟨7, 122681, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42072. -/
noncomputable def v42072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 14 ⟨7, 122681, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42073. -/
noncomputable def v42073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 15 ⟨7, 122681, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42074. -/
noncomputable def v42074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 16 ⟨7, 122681, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42075. -/
noncomputable def v42075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 17 ⟨7, 122681, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42076. -/
noncomputable def v42076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 18 ⟨7, 122681, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42077. -/
noncomputable def v42077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 19 ⟨7, 122681, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42078. -/
noncomputable def v42078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 20 ⟨7, 122681, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42079. -/
noncomputable def v42079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 21 ⟨7, 122681, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42080. -/
noncomputable def v42080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 22 ⟨7, 122681, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42081. -/
noncomputable def v42081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 23 ⟨7, 122681, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42082. -/
noncomputable def v42082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 24 ⟨7, 122681, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42083. -/
noncomputable def v42083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 25 ⟨7, 122681, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42084. -/
noncomputable def v42084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 26 ⟨7, 122681, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42085. -/
noncomputable def v42085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 27 ⟨7, 122681, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42086. -/
noncomputable def v42086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 28 ⟨7, 122681, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42087. -/
noncomputable def v42087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 29 ⟨7, 122681, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42088. -/
noncomputable def v42088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122681 group7_122681_valid 30 ⟨7, 122681, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122682. -/
noncomputable def group7Mask122682 : List PatternKey := [⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122682, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122682, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122682_valid : ∀ k ∈ group7Mask122682, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122682 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42089. -/
noncomputable def v42089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 0 ⟨7, 122682, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42090. -/
noncomputable def v42090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 1 ⟨7, 122682, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42091. -/
noncomputable def v42091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 2 ⟨7, 122682, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42092. -/
noncomputable def v42092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 3 ⟨7, 122682, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42093. -/
noncomputable def v42093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 4 ⟨7, 122682, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42094. -/
noncomputable def v42094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 5 ⟨7, 122682, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42095. -/
noncomputable def v42095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 6 ⟨7, 122682, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42096. -/
noncomputable def v42096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 7 ⟨7, 122682, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42097. -/
noncomputable def v42097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 8 ⟨7, 122682, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42098. -/
noncomputable def v42098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 9 ⟨7, 122682, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42099. -/
noncomputable def v42099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 10 ⟨7, 122682, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42100. -/
noncomputable def v42100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 11 ⟨7, 122682, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42101. -/
noncomputable def v42101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 12 ⟨7, 122682, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42102. -/
noncomputable def v42102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 13 ⟨7, 122682, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42103. -/
noncomputable def v42103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 14 ⟨7, 122682, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42104. -/
noncomputable def v42104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 15 ⟨7, 122682, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42105. -/
noncomputable def v42105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 16 ⟨7, 122682, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42106. -/
noncomputable def v42106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 17 ⟨7, 122682, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42107. -/
noncomputable def v42107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 18 ⟨7, 122682, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42108. -/
noncomputable def v42108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 19 ⟨7, 122682, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42109. -/
noncomputable def v42109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 20 ⟨7, 122682, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42110. -/
noncomputable def v42110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 21 ⟨7, 122682, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42111. -/
noncomputable def v42111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 22 ⟨7, 122682, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42112. -/
noncomputable def v42112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 23 ⟨7, 122682, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42113. -/
noncomputable def v42113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 24 ⟨7, 122682, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42114. -/
noncomputable def v42114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 25 ⟨7, 122682, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42115. -/
noncomputable def v42115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 26 ⟨7, 122682, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42116. -/
noncomputable def v42116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 27 ⟨7, 122682, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42117. -/
noncomputable def v42117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 28 ⟨7, 122682, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42118. -/
noncomputable def v42118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 29 ⟨7, 122682, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42119. -/
noncomputable def v42119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 30 ⟨7, 122682, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42120. -/
noncomputable def v42120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 31 ⟨7, 122682, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42121. -/
noncomputable def v42121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 32 ⟨7, 122682, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42122. -/
noncomputable def v42122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 33 ⟨7, 122682, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42123. -/
noncomputable def v42123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 34 ⟨7, 122682, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42124. -/
noncomputable def v42124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 35 ⟨7, 122682, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42125. -/
noncomputable def v42125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 36 ⟨7, 122682, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42126. -/
noncomputable def v42126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 37 ⟨7, 122682, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42127. -/
noncomputable def v42127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 38 ⟨7, 122682, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42128. -/
noncomputable def v42128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 39 ⟨7, 122682, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42129. -/
noncomputable def v42129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 40 ⟨7, 122682, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42130. -/
noncomputable def v42130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 41 ⟨7, 122682, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42131. -/
noncomputable def v42131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122682 group7_122682_valid 42 ⟨7, 122682, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122683. -/
noncomputable def group7Mask122683 : List PatternKey := [⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122683, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122683_valid : ∀ k ∈ group7Mask122683, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122683 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42132. -/
noncomputable def v42132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 0 ⟨7, 122683, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42133. -/
noncomputable def v42133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 1 ⟨7, 122683, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42134. -/
noncomputable def v42134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 2 ⟨7, 122683, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42135. -/
noncomputable def v42135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 3 ⟨7, 122683, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42136. -/
noncomputable def v42136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 4 ⟨7, 122683, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42137. -/
noncomputable def v42137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 5 ⟨7, 122683, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42138. -/
noncomputable def v42138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 6 ⟨7, 122683, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42139. -/
noncomputable def v42139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 7 ⟨7, 122683, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42140. -/
noncomputable def v42140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 8 ⟨7, 122683, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42141. -/
noncomputable def v42141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 9 ⟨7, 122683, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42142. -/
noncomputable def v42142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 10 ⟨7, 122683, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42143. -/
noncomputable def v42143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 11 ⟨7, 122683, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42144. -/
noncomputable def v42144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 12 ⟨7, 122683, 0, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42145. -/
noncomputable def v42145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 13 ⟨7, 122683, 1, 1, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42146. -/
noncomputable def v42146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 14 ⟨7, 122683, 1, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42147. -/
noncomputable def v42147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 15 ⟨7, 122683, 1, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42148. -/
noncomputable def v42148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 16 ⟨7, 122683, 1, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42149. -/
noncomputable def v42149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 17 ⟨7, 122683, 1, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42150. -/
noncomputable def v42150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 18 ⟨7, 122683, 1, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42151. -/
noncomputable def v42151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 19 ⟨7, 122683, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42152. -/
noncomputable def v42152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 20 ⟨7, 122683, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42153. -/
noncomputable def v42153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 21 ⟨7, 122683, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42154. -/
noncomputable def v42154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 22 ⟨7, 122683, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42155. -/
noncomputable def v42155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 23 ⟨7, 122683, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42156. -/
noncomputable def v42156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 24 ⟨7, 122683, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42157. -/
noncomputable def v42157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 25 ⟨7, 122683, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42158. -/
noncomputable def v42158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 26 ⟨7, 122683, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42159. -/
noncomputable def v42159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 27 ⟨7, 122683, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42160. -/
noncomputable def v42160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 28 ⟨7, 122683, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42161. -/
noncomputable def v42161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 29 ⟨7, 122683, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42162. -/
noncomputable def v42162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 30 ⟨7, 122683, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42163. -/
noncomputable def v42163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 31 ⟨7, 122683, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42164. -/
noncomputable def v42164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 32 ⟨7, 122683, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42165. -/
noncomputable def v42165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 33 ⟨7, 122683, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42166. -/
noncomputable def v42166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 34 ⟨7, 122683, 3, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42167. -/
noncomputable def v42167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 35 ⟨7, 122683, 3, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42168. -/
noncomputable def v42168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 36 ⟨7, 122683, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42169. -/
noncomputable def v42169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 37 ⟨7, 122683, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42170. -/
noncomputable def v42170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 38 ⟨7, 122683, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42171. -/
noncomputable def v42171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 39 ⟨7, 122683, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42172. -/
noncomputable def v42172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 40 ⟨7, 122683, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42173. -/
noncomputable def v42173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 41 ⟨7, 122683, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42174. -/
noncomputable def v42174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 42 ⟨7, 122683, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42175. -/
noncomputable def v42175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 43 ⟨7, 122683, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42176. -/
noncomputable def v42176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 44 ⟨7, 122683, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42177. -/
noncomputable def v42177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 45 ⟨7, 122683, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42178. -/
noncomputable def v42178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 46 ⟨7, 122683, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42179. -/
noncomputable def v42179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 47 ⟨7, 122683, 5, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42180. -/
noncomputable def v42180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 48 ⟨7, 122683, 5, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42181. -/
noncomputable def v42181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 49 ⟨7, 122683, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42182. -/
noncomputable def v42182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 50 ⟨7, 122683, 5, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42183. -/
noncomputable def v42183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 51 ⟨7, 122683, 5, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42184. -/
noncomputable def v42184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 52 ⟨7, 122683, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42185. -/
noncomputable def v42185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 53 ⟨7, 122683, 5, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42186. -/
noncomputable def v42186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 54 ⟨7, 122683, 5, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42187. -/
noncomputable def v42187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 55 ⟨7, 122683, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42188. -/
noncomputable def v42188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 56 ⟨7, 122683, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42189. -/
noncomputable def v42189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 57 ⟨7, 122683, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42190. -/
noncomputable def v42190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 58 ⟨7, 122683, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42191. -/
noncomputable def v42191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 59 ⟨7, 122683, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42192. -/
noncomputable def v42192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 60 ⟨7, 122683, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42193. -/
noncomputable def v42193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 61 ⟨7, 122683, 8, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42194. -/
noncomputable def v42194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 62 ⟨7, 122683, 8, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42195. -/
noncomputable def v42195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 63 ⟨7, 122683, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42196. -/
noncomputable def v42196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 64 ⟨7, 122683, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42197. -/
noncomputable def v42197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 65 ⟨7, 122683, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42198. -/
noncomputable def v42198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 66 ⟨7, 122683, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42199. -/
noncomputable def v42199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 67 ⟨7, 122683, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42200. -/
noncomputable def v42200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 68 ⟨7, 122683, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42201. -/
noncomputable def v42201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 69 ⟨7, 122683, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42202. -/
noncomputable def v42202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 70 ⟨7, 122683, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42203. -/
noncomputable def v42203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 71 ⟨7, 122683, 10, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42204. -/
noncomputable def v42204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 72 ⟨7, 122683, 10, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42205. -/
noncomputable def v42205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 73 ⟨7, 122683, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42206. -/
noncomputable def v42206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 74 ⟨7, 122683, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42207. -/
noncomputable def v42207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 75 ⟨7, 122683, 10, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42208. -/
noncomputable def v42208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 76 ⟨7, 122683, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42209. -/
noncomputable def v42209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 77 ⟨7, 122683, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42210. -/
noncomputable def v42210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 78 ⟨7, 122683, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42211. -/
noncomputable def v42211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 79 ⟨7, 122683, 11, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42212. -/
noncomputable def v42212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 80 ⟨7, 122683, 11, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42213. -/
noncomputable def v42213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 81 ⟨7, 122683, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42214. -/
noncomputable def v42214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 82 ⟨7, 122683, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42215. -/
noncomputable def v42215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 83 ⟨7, 122683, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42216. -/
noncomputable def v42216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 84 ⟨7, 122683, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42217. -/
noncomputable def v42217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 85 ⟨7, 122683, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42218. -/
noncomputable def v42218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 86 ⟨7, 122683, 14, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42219. -/
noncomputable def v42219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 87 ⟨7, 122683, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42220. -/
noncomputable def v42220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 88 ⟨7, 122683, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42221. -/
noncomputable def v42221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 89 ⟨7, 122683, 15, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42222. -/
noncomputable def v42222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122683 group7_122683_valid 90 ⟨7, 122683, 16, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 122686. -/
noncomputable def group7Mask122686 : List PatternKey := [⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 122686, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    122686, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_122686_valid : ∀ k ∈ group7Mask122686, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (122686 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 42223. -/
noncomputable def v42223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 0 ⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42224. -/
noncomputable def v42224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 1 ⟨7, 122686, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42225. -/
noncomputable def v42225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 2 ⟨7, 122686, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42226. -/
noncomputable def v42226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 3 ⟨7, 122686, 1, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42227. -/
noncomputable def v42227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 4 ⟨7, 122686, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42228. -/
noncomputable def v42228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 5 ⟨7, 122686, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42229. -/
noncomputable def v42229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 6 ⟨7, 122686, 1, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42230. -/
noncomputable def v42230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 7 ⟨7, 122686, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42231. -/
noncomputable def v42231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 8 ⟨7, 122686, 1, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42232. -/
noncomputable def v42232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 9 ⟨7, 122686, 1, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42233. -/
noncomputable def v42233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 10 ⟨7, 122686, 1, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42234. -/
noncomputable def v42234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 11 ⟨7, 122686, 1, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42235. -/
noncomputable def v42235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 12 ⟨7, 122686, 1, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42236. -/
noncomputable def v42236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 13 ⟨7, 122686, 3, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42237. -/
noncomputable def v42237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 14 ⟨7, 122686, 3, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42238. -/
noncomputable def v42238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 15 ⟨7, 122686, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42239. -/
noncomputable def v42239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 16 ⟨7, 122686, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42240. -/
noncomputable def v42240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 17 ⟨7, 122686, 3, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42241. -/
noncomputable def v42241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 18 ⟨7, 122686, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42242. -/
noncomputable def v42242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 19 ⟨7, 122686, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42243. -/
noncomputable def v42243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 20 ⟨7, 122686, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42244. -/
noncomputable def v42244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 21 ⟨7, 122686, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42245. -/
noncomputable def v42245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 22 ⟨7, 122686, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42246. -/
noncomputable def v42246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 23 ⟨7, 122686, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42247. -/
noncomputable def v42247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 24 ⟨7, 122686, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42248. -/
noncomputable def v42248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 25 ⟨7, 122686, 4, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42249. -/
noncomputable def v42249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 26 ⟨7, 122686, 4, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42250. -/
noncomputable def v42250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 27 ⟨7, 122686, 4, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42251. -/
noncomputable def v42251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 28 ⟨7, 122686, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42252. -/
noncomputable def v42252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 29 ⟨7, 122686, 4, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42253. -/
noncomputable def v42253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 30 ⟨7, 122686, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42254. -/
noncomputable def v42254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 31 ⟨7, 122686, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42255. -/
noncomputable def v42255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 32 ⟨7, 122686, 8, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42256. -/
noncomputable def v42256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 33 ⟨7, 122686, 8, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42257. -/
noncomputable def v42257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 34 ⟨7, 122686, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42258. -/
noncomputable def v42258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 35 ⟨7, 122686, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42259. -/
noncomputable def v42259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 36 ⟨7, 122686, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42260. -/
noncomputable def v42260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 37 ⟨7, 122686, 9, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42261. -/
noncomputable def v42261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 38 ⟨7, 122686, 9, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42262. -/
noncomputable def v42262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 39 ⟨7, 122686, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42263. -/
noncomputable def v42263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 40 ⟨7, 122686, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42264. -/
noncomputable def v42264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 41 ⟨7, 122686, 9, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42265. -/
noncomputable def v42265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 42 ⟨7, 122686, 11, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42266. -/
noncomputable def v42266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 43 ⟨7, 122686, 11, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42267. -/
noncomputable def v42267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 44 ⟨7, 122686, 11, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42268. -/
noncomputable def v42268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 45 ⟨7, 122686, 12, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42269. -/
noncomputable def v42269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 46 ⟨7, 122686, 12, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42270. -/
noncomputable def v42270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 47 ⟨7, 122686, 12, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42271. -/
noncomputable def v42271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 48 ⟨7, 122686, 12, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42272. -/
noncomputable def v42272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 49 ⟨7, 122686, 14, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 42273. -/
noncomputable def v42273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask122686 group7_122686_valid 50 ⟨7, 122686, 14, 16, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
