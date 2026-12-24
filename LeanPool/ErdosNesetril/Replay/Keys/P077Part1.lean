/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 7 active vertices and adjacency mask 458687. -/
noncomputable def group7Mask458687 : List PatternKey := [⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 7, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458687, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_458687_valid : ∀ k ∈ group7Mask458687, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (458687 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47656. -/
noncomputable def v47656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 0 ⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47657. -/
noncomputable def v47657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 1 ⟨7, 458687, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47658. -/
noncomputable def v47658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 2 ⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47659. -/
noncomputable def v47659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 3 ⟨7, 458687, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47660. -/
noncomputable def v47660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 4 ⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47661. -/
noncomputable def v47661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 5 ⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47662. -/
noncomputable def v47662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 6 ⟨7, 458687, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47663. -/
noncomputable def v47663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 7 ⟨7, 458687, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47664. -/
noncomputable def v47664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 8 ⟨7, 458687, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47665. -/
noncomputable def v47665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 9 ⟨7, 458687, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47666. -/
noncomputable def v47666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 10 ⟨7, 458687, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47667. -/
noncomputable def v47667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 11 ⟨7, 458687, 2, 3, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47668. -/
noncomputable def v47668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 12 ⟨7, 458687, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47669. -/
noncomputable def v47669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 13 ⟨7, 458687, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47670. -/
noncomputable def v47670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 14 ⟨7, 458687, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47671. -/
noncomputable def v47671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 15 ⟨7, 458687, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47672. -/
noncomputable def v47672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 16 ⟨7, 458687, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47673. -/
noncomputable def v47673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 17 ⟨7, 458687, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47674. -/
noncomputable def v47674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 18 ⟨7, 458687, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47675. -/
noncomputable def v47675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 19 ⟨7, 458687, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47676. -/
noncomputable def v47676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 20 ⟨7, 458687, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47677. -/
noncomputable def v47677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 21 ⟨7, 458687, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47678. -/
noncomputable def v47678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 22 ⟨7, 458687, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47679. -/
noncomputable def v47679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 23 ⟨7, 458687, 4, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47680. -/
noncomputable def v47680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 24 ⟨7, 458687, 4, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47681. -/
noncomputable def v47681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 25 ⟨7, 458687, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47682. -/
noncomputable def v47682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 26 ⟨7, 458687, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47683. -/
noncomputable def v47683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 27 ⟨7, 458687, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47684. -/
noncomputable def v47684 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 28 ⟨7, 458687, 4, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47685. -/
noncomputable def v47685 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 29 ⟨7, 458687, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47686. -/
noncomputable def v47686 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 30 ⟨7, 458687, 7, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47687. -/
noncomputable def v47687 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 31 ⟨7, 458687, 7, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47688. -/
noncomputable def v47688 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 32 ⟨7, 458687, 7, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47689. -/
noncomputable def v47689 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 33 ⟨7, 458687, 7, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47690. -/
noncomputable def v47690 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 34 ⟨7, 458687, 7, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47691. -/
noncomputable def v47691 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 35 ⟨7, 458687, 7, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47692. -/
noncomputable def v47692 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 36 ⟨7, 458687, 7, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47693. -/
noncomputable def v47693 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 37 ⟨7, 458687, 7, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47694. -/
noncomputable def v47694 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 38 ⟨7, 458687, 7, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47695. -/
noncomputable def v47695 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 39 ⟨7, 458687, 7, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47696. -/
noncomputable def v47696 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 40 ⟨7, 458687, 7, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47697. -/
noncomputable def v47697 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 41 ⟨7, 458687, 9, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47698. -/
noncomputable def v47698 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 42 ⟨7, 458687, 9, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47699. -/
noncomputable def v47699 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 43 ⟨7, 458687, 9, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47700. -/
noncomputable def v47700 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 44 ⟨7, 458687, 9, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47701. -/
noncomputable def v47701 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 45 ⟨7, 458687, 9, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47702. -/
noncomputable def v47702 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 46 ⟨7, 458687, 9, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47703. -/
noncomputable def v47703 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 47 ⟨7, 458687, 9, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47704. -/
noncomputable def v47704 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 48 ⟨7, 458687, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47705. -/
noncomputable def v47705 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 49 ⟨7, 458687, 15, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47706. -/
noncomputable def v47706 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 50 ⟨7, 458687, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47707. -/
noncomputable def v47707 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458687 group7_458687_valid 51 ⟨7, 458687, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 458751. -/
noncomputable def group7Mask458751 : List PatternKey := [⟨7, 458751, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 458751, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 4, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 15, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458751, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    458751, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_458751_valid : ∀ k ∈ group7Mask458751, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (458751 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47708. -/
noncomputable def v47708 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 0 ⟨7, 458751, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47709. -/
noncomputable def v47709 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 1 ⟨7, 458751, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47710. -/
noncomputable def v47710 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 2 ⟨7, 458751, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47711. -/
noncomputable def v47711 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 3 ⟨7, 458751, 0, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47712. -/
noncomputable def v47712 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 4 ⟨7, 458751, 0, 11, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47713. -/
noncomputable def v47713 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 5 ⟨7, 458751, 0, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47714. -/
noncomputable def v47714 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 6 ⟨7, 458751, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47715. -/
noncomputable def v47715 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 7 ⟨7, 458751, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47716. -/
noncomputable def v47716 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 8 ⟨7, 458751, 2, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47717. -/
noncomputable def v47717 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 9 ⟨7, 458751, 2, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47718. -/
noncomputable def v47718 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 10 ⟨7, 458751, 2, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47719. -/
noncomputable def v47719 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 11 ⟨7, 458751, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47720. -/
noncomputable def v47720 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 12 ⟨7, 458751, 2, 7, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47721. -/
noncomputable def v47721 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 13 ⟨7, 458751, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47722. -/
noncomputable def v47722 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 14 ⟨7, 458751, 2, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47723. -/
noncomputable def v47723 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 15 ⟨7, 458751, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47724. -/
noncomputable def v47724 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 16 ⟨7, 458751, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47725. -/
noncomputable def v47725 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 17 ⟨7, 458751, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47726. -/
noncomputable def v47726 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 18 ⟨7, 458751, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47727. -/
noncomputable def v47727 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 19 ⟨7, 458751, 4, 4, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47728. -/
noncomputable def v47728 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 20 ⟨7, 458751, 4, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47729. -/
noncomputable def v47729 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 21 ⟨7, 458751, 4, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47730. -/
noncomputable def v47730 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 22 ⟨7, 458751, 4, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47731. -/
noncomputable def v47731 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 23 ⟨7, 458751, 4, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47732. -/
noncomputable def v47732 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 24 ⟨7, 458751, 4, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47733. -/
noncomputable def v47733 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 25 ⟨7, 458751, 4, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47734. -/
noncomputable def v47734 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 26 ⟨7, 458751, 15, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47735. -/
noncomputable def v47735 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 27 ⟨7, 458751, 15, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47736. -/
noncomputable def v47736 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 28 ⟨7, 458751, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47737. -/
noncomputable def v47737 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask458751 group7_458751_valid 29 ⟨7, 458751, 17, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 522111. -/
noncomputable def group7Mask522111 : List PatternKey := [⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 522111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 6, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522111, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_522111_valid : ∀ k ∈ group7Mask522111, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (522111 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47738. -/
noncomputable def v47738 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 0 ⟨7, 522111, 0, 0, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47739. -/
noncomputable def v47739 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 1 ⟨7, 522111, 0, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47740. -/
noncomputable def v47740 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 2 ⟨7, 522111, 0, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47741. -/
noncomputable def v47741 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 3 ⟨7, 522111, 0, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47742. -/
noncomputable def v47742 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 4 ⟨7, 522111, 0, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47743. -/
noncomputable def v47743 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 5 ⟨7, 522111, 0, 6, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47744. -/
noncomputable def v47744 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 6 ⟨7, 522111, 0, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47745. -/
noncomputable def v47745 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 7 ⟨7, 522111, 0, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47746. -/
noncomputable def v47746 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 8 ⟨7, 522111, 0, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47747. -/
noncomputable def v47747 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 9 ⟨7, 522111, 0, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47748. -/
noncomputable def v47748 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 10 ⟨7, 522111, 0, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47749. -/
noncomputable def v47749 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 11 ⟨7, 522111, 0, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47750. -/
noncomputable def v47750 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 12 ⟨7, 522111, 0, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47751. -/
noncomputable def v47751 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 13 ⟨7, 522111, 2, 2, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47752. -/
noncomputable def v47752 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 14 ⟨7, 522111, 2, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47753. -/
noncomputable def v47753 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 15 ⟨7, 522111, 2, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47754. -/
noncomputable def v47754 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 16 ⟨7, 522111, 2, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47755. -/
noncomputable def v47755 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 17 ⟨7, 522111, 2, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47756. -/
noncomputable def v47756 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 18 ⟨7, 522111, 2, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47757. -/
noncomputable def v47757 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 19 ⟨7, 522111, 2, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47758. -/
noncomputable def v47758 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 20 ⟨7, 522111, 2, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47759. -/
noncomputable def v47759 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 21 ⟨7, 522111, 6, 6, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47760. -/
noncomputable def v47760 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 22 ⟨7, 522111, 6, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47761. -/
noncomputable def v47761 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 23 ⟨7, 522111, 6, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47762. -/
noncomputable def v47762 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 24 ⟨7, 522111, 6, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47763. -/
noncomputable def v47763 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 25 ⟨7, 522111, 6, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47764. -/
noncomputable def v47764 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 26 ⟨7, 522111, 6, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47765. -/
noncomputable def v47765 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 27 ⟨7, 522111, 8, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47766. -/
noncomputable def v47766 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 28 ⟨7, 522111, 8, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47767. -/
noncomputable def v47767 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 29 ⟨7, 522111, 8, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47768. -/
noncomputable def v47768 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 30 ⟨7, 522111, 8, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47769. -/
noncomputable def v47769 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 31 ⟨7, 522111, 8, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47770. -/
noncomputable def v47770 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 32 ⟨7, 522111, 8, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47771. -/
noncomputable def v47771 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 33 ⟨7, 522111, 10, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47772. -/
noncomputable def v47772 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 34 ⟨7, 522111, 10, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47773. -/
noncomputable def v47773 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 35 ⟨7, 522111, 10, 15, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47774. -/
noncomputable def v47774 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 36 ⟨7, 522111, 10, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47775. -/
noncomputable def v47775 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522111 group7_522111_valid 37 ⟨7, 522111, 17, 17, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The canonical keys on 7 active vertices and adjacency mask 522238. -/
noncomputable def group7Mask522238 : List PatternKey := [⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7,
    522238, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]
theorem group7_522238_valid : ∀ k ∈ group7Mask522238, ∃ K, serialize K = k :=
  sharedTargetsOK_seven_sound (522238 : ActiveMask 5) (ReplayMin.Minimum7.minimum _
    (by decide +kernel)) _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 47776. -/
noncomputable def v47776 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 0 ⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47777. -/
noncomputable def v47777 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 1 ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47778. -/
noncomputable def v47778 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 2 ⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47779. -/
noncomputable def v47779 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 3 ⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47780. -/
noncomputable def v47780 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 4 ⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47781. -/
noncomputable def v47781 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 5 ⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47782. -/
noncomputable def v47782 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 6 ⟨7, 522238, 1, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47783. -/
noncomputable def v47783 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 7 ⟨7, 522238, 1, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47784. -/
noncomputable def v47784 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 8 ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47785. -/
noncomputable def v47785 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 9 ⟨7, 522238, 3, 4, #[0, 0, 0, 0, 0,
    0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47786. -/
noncomputable def v47786 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 10 ⟨7, 522238, 3, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47787. -/
noncomputable def v47787 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 11 ⟨7, 522238, 3, 8, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47788. -/
noncomputable def v47788 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 12 ⟨7, 522238, 3, 9, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47789. -/
noncomputable def v47789 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 13 ⟨7, 522238, 3, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47790. -/
noncomputable def v47790 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 14 ⟨7, 522238, 3, 12, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47791. -/
noncomputable def v47791 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 15 ⟨7, 522238, 3, 13, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47792. -/
noncomputable def v47792 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 16 ⟨7, 522238, 3, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47793. -/
noncomputable def v47793 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 17 ⟨7, 522238, 3, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47794. -/
noncomputable def v47794 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 18 ⟨7, 522238, 5, 5, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47795. -/
noncomputable def v47795 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 19 ⟨7, 522238, 5, 10, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47796. -/
noncomputable def v47796 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 20 ⟨7, 522238, 5, 14, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47797. -/
noncomputable def v47797 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 21 ⟨7, 522238, 5, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 47798. -/
noncomputable def v47798 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group7Mask522238 group7_522238_valid 22 ⟨7, 522238, 18, 18, #[0, 0, 0, 0,
    0, 0, 0]⟩ rfl
end EN.Certificate.SharedKeys
